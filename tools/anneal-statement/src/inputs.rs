// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Read-only input ingestion, cryptographic binding verification, raw-receipt
//! cross-checking, and `anneal-verification-statement/1` assembly.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
    process::Command,
};

use serde_json::Value;

use crate::{
    rust_spec::extract_rust_surface_specs,
    schema::{
        AssumptionsSection, ClaimSection, CorrespondenceQualifiers, DiffEntry, DiffSeverity,
        ExpandedContract, HorizonRecord, InspectSource, ModelSystemRelation, NonVacuitySection,
        ProvenanceLabel, RootManifestEntry, RustSurfaceSpec, STATEMENT_SCHEMA, ScrutinyLevel,
        SemanticsSection, SourceDigest, SpecBloatWarning, SubjectSection, TrustedBaseSection,
        VerificationStatement,
    },
    sha256::{normalize_sha256_hex, sha256_hex},
};

/// All read-only inputs consumed by the Phase-1 out-of-TCB statement renderer.
#[derive(Clone, Debug)]
pub struct RenderInputs {
    /// Path to the Receipt Schema v3 JSON document (required).
    pub receipt_path: PathBuf,
    /// Optional path to pre-validated `cargo anneal inspect --format=json`
    /// output. When omitted, `cargo-anneal anneal inspect` is executed live
    /// against `<receipt>` with `--format=json` and must exit 0. Every field
    /// read from inspect JSON is cross-checked against the raw Receipt v3 JSON.
    pub inspect_json_path: Option<PathBuf>,
    /// Optional explicit path to the `cargo-anneal` executable.
    pub cargo_anneal_bin: Option<PathBuf>,
    /// Optional retained artifacts directory passed to `inspect` via
    /// `--verify-artifacts`.
    pub artifacts_dir: Option<PathBuf>,
    /// Optional crate source root used to read receipt-bound `sources[]` `.rs`
    /// files and extract literal `#[anneal::spec(...)]` expressions.
    pub source_root: Option<PathBuf>,
    /// Optional path to `spec-surface.golden.json`.
    pub spec_closure_path: Option<PathBuf>,
    /// Optional path to `Spec.lean`.
    pub spec_lean_path: Option<PathBuf>,
    /// Optional path to `capture.json` (used for `program.mir_profile_version`
    /// on non-envelope receipts and cross-checked when both are present).
    pub capture_json_path: Option<PathBuf>,
    /// Optional path to `trusted/root-manifest.sha256` (`sidecar-unbound` in
    /// Phase 1).
    pub root_manifest_path: Option<PathBuf>,
    /// Optional path to an external semantics profile card Markdown file
    /// (`sidecar-unbound` in Phase 1).
    pub profile_card_path: Option<PathBuf>,
}

/// Read a regular non-symlink file into bytes, failing closed on symlinks or
/// non-regular files.
pub fn read_regular_bytes(path: &Path, label: &str) -> Result<Vec<u8>, String> {
    let meta = fs::symlink_metadata(path)
        .map_err(|e| format!("cannot inspect {label} `{}`: {e}", path.display()))?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(format!("{label} must be a regular file (not a symlink): {}", path.display()));
    }
    fs::read(path).map_err(|e| format!("cannot read {label} `{}`: {e}", path.display()))
}

/// Read a regular non-symlink UTF-8 file.
pub fn read_regular_string(path: &Path, label: &str) -> Result<String, String> {
    let bytes = read_regular_bytes(path, label)?;
    String::from_utf8(bytes).map_err(|e| format!("{label} is not valid UTF-8: {e}"))
}

fn read_checked_relative_file(root: &Path, rel: &str, label: &str) -> Result<Vec<u8>, String> {
    let rel_path = Path::new(rel);
    if rel_path.is_absolute() {
        return Err(format!("{label} relative_path must not be absolute: `{rel}`"));
    }
    let mut cur = root.to_path_buf();
    for comp in rel_path.components() {
        match comp {
            Component::Normal(seg) => {
                cur.push(seg);
                let meta = fs::symlink_metadata(&cur)
                    .map_err(|e| format!("cannot inspect {label} `{}`: {e}", cur.display()))?;
                if meta.file_type().is_symlink() {
                    return Err(format!("{label} path traverses a symlink: {}", cur.display()));
                }
            }
            _ => {
                return Err(format!("{label} relative_path contains disallowed segment: `{rel}`"));
            }
        }
    }
    read_regular_bytes(&cur, label)
}

fn obtain_inspect_json(inputs: &RenderInputs) -> Result<String, String> {
    if let Some(path) = &inputs.inspect_json_path {
        if inputs.artifacts_dir.is_some() {
            return Err(
                "`--artifacts-dir` cannot be combined with `--inspect-json`; run live `cargo-anneal anneal inspect` to verify artifacts"
                    .into(),
            );
        }
        return read_regular_string(path, "inspect JSON");
    }
    let bin = inputs.cargo_anneal_bin.as_deref().unwrap_or_else(|| Path::new("cargo-anneal"));
    let mut cmd = Command::new(bin);
    // Pass `--passive --unknown-fields=deny` so valid tainted receipts (and
    // receipts recording observed Anneal-unstable features) still inspect with
    // exit 0 while structural invariant violations, unrecognized receipt
    // fields, and `--verify-artifacts` mismatches still fail closed.
    cmd.arg("anneal")
        .arg("inspect")
        .arg(&inputs.receipt_path)
        .arg("--format=json")
        .arg("--passive")
        .arg("--unknown-fields=deny");
    if let Some(art) = &inputs.artifacts_dir {
        cmd.arg("--verify-artifacts").arg(art);
    }
    let output = cmd.output().map_err(|e| {
        format!(
            "failed to run `{} anneal inspect`: {e} (pass --cargo-anneal or --inspect-json)",
            bin.display()
        )
    })?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        return Err(format!(
            "`cargo-anneal anneal inspect --format=json` rejected receipt (status {:?}): {}{}",
            output.status.code(),
            stderr.trim(),
            if stdout.trim().is_empty() {
                String::new()
            } else {
                format!("\nstdout: {}", stdout.trim())
            }
        ));
    }
    String::from_utf8(output.stdout)
        .map_err(|e| format!("`cargo-anneal anneal inspect` emitted non-UTF-8 JSON: {e}"))
}

/// Run live `cargo-anneal anneal inspect --diff <base> <head> --format=json`
/// with `--passive --unknown-fields=deny` and extract its trusted Tier-A
/// assurance regressions so live `anneal-statement --diff` never reports
/// `has_regressions = false` when the trusted receipt differ flags a Tier-A
/// regression.
pub fn obtain_inspect_diff_tier_a(
    base_receipt: &Path,
    head_receipt: &Path,
    cargo_anneal_bin: Option<&Path>,
    expected_base_sha: &str,
    expected_head_sha: &str,
) -> Result<(bool, Vec<DiffEntry>), String> {
    let bin = cargo_anneal_bin.unwrap_or_else(|| Path::new("cargo-anneal"));
    let mut cmd = Command::new(bin);
    cmd.arg("anneal")
        .arg("inspect")
        .arg("--diff")
        .arg(base_receipt)
        .arg(head_receipt)
        .arg("--format=json")
        .arg("--passive")
        .arg("--unknown-fields=deny");
    let output = cmd
        .output()
        .map_err(|e| format!("failed to run `{} anneal inspect --diff`: {e}", bin.display()))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let stdout = String::from_utf8_lossy(&output.stdout);
        return Err(format!(
            "`cargo-anneal anneal inspect --diff --format=json` rejected receipts (status {:?}): {}{}",
            output.status.code(),
            stderr.trim(),
            if stdout.trim().is_empty() {
                String::new()
            } else {
                format!("\nstdout: {}", stdout.trim())
            }
        ));
    }
    let json_str = String::from_utf8(output.stdout)
        .map_err(|e| format!("`cargo-anneal anneal inspect --diff` emitted non-UTF-8 JSON: {e}"))?;
    let val: Value = serde_json::from_str(&json_str)
        .map_err(|e| format!("malformed `inspect --diff --format=json` output: {e}"))?;
    let obj = get_obj(&val, "inspect --diff output")?;

    let base_sha = req_sha256(obj, "base_receipt_sha256", "inspect --diff")?;
    let head_sha = req_sha256(obj, "head_receipt_sha256", "inspect --diff")?;
    if !base_sha.eq_ignore_ascii_case(expected_base_sha)
        || !head_sha.eq_ignore_ascii_case(expected_head_sha)
    {
        return Err(format!(
            "inspect --diff receipt SHA-256 mismatch: expected ({expected_base_sha}, {expected_head_sha}), got ({base_sha}, {head_sha})"
        ));
    }
    for key in [
        "base_invariant_violations",
        "head_invariant_violations",
        "base_unrecognized_fields",
        "head_unrecognized_fields",
    ] {
        let items = opt_str_vec(obj, key, "inspect --diff")?;
        if !items.is_empty() {
            return Err(format!("inspect --diff reported `{key}`: {}", items.join("; ")));
        }
    }
    let has_regressions = req_bool(obj, "has_regressions", "inspect --diff")?;
    let arr = obj
        .get("changes")
        .and_then(Value::as_array)
        .ok_or("inspect --diff `/changes` must be a JSON array")?;
    let mut tier_a_entries = Vec::new();
    for (idx, item) in arr.iter().enumerate() {
        let co = get_obj(item, &format!("inspect --diff /changes/{idx}"))?;
        if req_str(co, "tier", "inspect --diff change")? != "tier_a" {
            continue;
        }
        let field = req_str(co, "field", "inspect --diff change")?;
        let note = opt_str(co, "note");
        let base_v = opt_str(co, "base").filter(|s| !s.is_empty());
        let head_v = opt_str(co, "head").filter(|s| !s.is_empty());
        tier_a_entries.push(DiffEntry {
            severity: DiffSeverity::Regression,
            field: format!("inspect_diff.{field}"),
            summary: "trusted inspect --diff Tier-A regression".into(),
            target: note,
            base_value: base_v,
            head_value: head_v,
            provenance: Some(ProvenanceLabel::Receipt),
        });
    }
    if has_regressions && tier_a_entries.is_empty() {
        return Err(
            "inspect --diff reported `has_regressions = true` with zero `tier_a` change entries"
                .into(),
        );
    }
    Ok((has_regressions, tier_a_entries))
}

fn get_obj<'a>(val: &'a Value, ptr: &str) -> Result<&'a serde_json::Map<String, Value>, String> {
    val.as_object().ok_or_else(|| format!("{ptr} must be a JSON object"))
}

fn req_str<'a>(
    obj: &'a serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<&'a str, String> {
    obj.get(key).and_then(Value::as_str).ok_or_else(|| format!("{ptr}/{key} must be a string"))
}

fn req_sha256(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<String, String> {
    let raw = req_str(obj, key, ptr)?;
    normalize_sha256_hex(raw)
        .ok_or_else(|| format!("{ptr}/{key} must be a 64-character hex SHA-256 digest"))
}

fn opt_sha256(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Option<String>, String> {
    match obj.get(key) {
        None | Some(Value::Null) => Ok(None),
        Some(v) => {
            let raw = v.as_str().ok_or_else(|| format!("{ptr}/{key} must be a string"))?;
            normalize_sha256_hex(raw)
                .map(Some)
                .ok_or_else(|| format!("{ptr}/{key} must be a 64-character hex SHA-256 digest"))
        }
    }
}

fn opt_str(obj: &serde_json::Map<String, Value>, key: &str) -> Option<String> {
    obj.get(key).and_then(Value::as_str).map(str::to_owned)
}

fn req_bool(obj: &serde_json::Map<String, Value>, key: &str, ptr: &str) -> Result<bool, String> {
    obj.get(key).and_then(Value::as_bool).ok_or_else(|| format!("{ptr}/{key} must be a boolean"))
}

fn req_u64(obj: &serde_json::Map<String, Value>, key: &str, ptr: &str) -> Result<u64, String> {
    obj.get(key)
        .and_then(Value::as_u64)
        .ok_or_else(|| format!("{ptr}/{key} must be an unsigned integer"))
}

fn opt_bool_default(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    default: bool,
    ptr: &str,
) -> Result<bool, String> {
    match obj.get(key) {
        None | Some(Value::Null) => Ok(default),
        Some(v) => v.as_bool().ok_or_else(|| format!("{ptr}/{key} must be a boolean")),
    }
}

fn opt_u64_default(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    default: u64,
    ptr: &str,
) -> Result<u64, String> {
    match obj.get(key) {
        None | Some(Value::Null) => Ok(default),
        Some(v) => v.as_u64().ok_or_else(|| format!("{ptr}/{key} must be an unsigned integer")),
    }
}

fn opt_str_vec(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Vec<String>, String> {
    match obj.get(key) {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(Value::Array(arr)) => arr
            .iter()
            .enumerate()
            .map(|(i, v)| {
                v.as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| format!("{ptr}/{key}/{i} must be a string"))
            })
            .collect(),
        Some(_) => Err(format!("{ptr}/{key} must be an array of strings")),
    }
}

/// Extract skipped kernel names from raw `audit.kernelsSkipped`, which accepts
/// either strings or `{ "kernel": ..., ... }` objects matching `inspect`.
fn raw_skipped_kernels(audit: &serde_json::Map<String, Value>) -> Result<Vec<String>, String> {
    match audit.get("kernelsSkipped") {
        None | Some(Value::Null) => Ok(Vec::new()),
        Some(Value::Array(arr)) => {
            let mut out = Vec::with_capacity(arr.len());
            for (i, item) in arr.iter().enumerate() {
                if let Some(s) = item.as_str() {
                    out.push(s.to_owned());
                } else if let Some(obj) = item.as_object() {
                    let k = obj
                        .get("kernel")
                        .or_else(|| obj.get("name"))
                        .and_then(Value::as_str)
                        .ok_or_else(|| {
                        format!("raw receipt /audit/kernelsSkipped/{i} missing kernel name")
                    })?;
                    out.push(k.to_owned());
                } else {
                    return Err(format!(
                        "raw receipt /audit/kernelsSkipped/{i} must be string or object"
                    ));
                }
            }
            Ok(out)
        }
        Some(_) => Err("raw receipt /audit/kernelsSkipped must be an array".into()),
    }
}

fn check_unique_sorted_list(
    label: &str,
    mut insp: Vec<String>,
    mut raw: Vec<String>,
) -> Result<(), String> {
    let mut seen_i = BTreeSet::new();
    for item in &insp {
        if !seen_i.insert(item.as_str()) {
            return Err(format!("inspect `{label}` contains duplicate entry `{item}`"));
        }
    }
    let mut seen_r = BTreeSet::new();
    for item in &raw {
        if !seen_r.insert(item.as_str()) {
            return Err(format!("raw receipt `{label}` contains duplicate entry `{item}`"));
        }
    }
    insp.sort();
    raw.sort();
    if insp != raw {
        return Err(format!(
            "inspect/raw receipt mismatch on `{label}`: inspect={insp:?} vs raw={raw:?}"
        ));
    }
    Ok(())
}

type SpecWarningTuple = (String, Option<String>, Option<String>, Option<String>);

fn extract_spec_warnings(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Vec<SpecWarningTuple>, String> {
    let mut out = Vec::new();
    let Some(val) = obj.get(key) else {
        return Ok(out);
    };
    if val.is_null() {
        return Ok(out);
    }
    let arr = val.as_array().ok_or_else(|| format!("{ptr}/{key} must be an array"))?;
    for (i, entry) in arr.iter().enumerate() {
        let eo = get_obj(entry, &format!("{ptr}/{key}/{i}"))?;
        let code = req_str(eo, "code", &format!("{ptr}/{key}/{i}"))?.to_owned();
        let decl = opt_str(eo, "declaration");
        let msg = opt_str(eo, "message").or_else(|| opt_str(eo, "summary"));
        let body = opt_str(eo, "body");
        out.push((code, decl, msg, body));
    }
    out.sort();
    Ok(out)
}

type EnvelopeEntryTuple = (String, bool, bool, bool, bool, bool);

fn extract_envelope_entries(
    env: &serde_json::Map<String, Value>,
    ptr: &str,
) -> Result<Vec<EnvelopeEntryTuple>, String> {
    let arr = env
        .get("entries")
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{ptr}/entries must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, entry) in arr.iter().enumerate() {
        let ep = format!("{ptr}/entries/{i}");
        let eo = get_obj(entry, &ep)?;
        out.push((
            req_str(eo, "identity", &ep)?.to_owned(),
            req_bool(eo, "is_unsafe", &ep)?,
            req_bool(eo, "terminates", &ep)?,
            req_bool(eo, "no_unwind", &ep)?,
            req_bool(eo, "no_abort", &ep)?,
            req_bool(eo, "require_inhabited", &ep)?,
        ));
    }
    out.sort();
    Ok(out)
}

fn extract_law_heads(
    env: &serde_json::Map<String, Value>,
    ptr: &str,
) -> Result<Vec<(String, String)>, String> {
    let Some(val) = env.get("law_heads") else {
        return Ok(Vec::new());
    };
    if val.is_null() {
        return Ok(Vec::new());
    }
    let arr = val.as_array().ok_or_else(|| format!("{ptr}/law_heads must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let lp = format!("{ptr}/law_heads/{i}");
        let lo = get_obj(item, &lp)?;
        out.push((
            req_str(lo, "head", &lp)?.to_owned(),
            req_str(lo, "target_const", &lp)?.to_owned(),
        ));
    }
    out.sort();
    Ok(out)
}

type UserDeclTuple = (String, String, String);

fn extract_user_decls(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Option<Vec<UserDeclTuple>>, String> {
    let Some(val) = obj.get(key) else {
        return Ok(None);
    };
    if val.is_null() {
        return Ok(None);
    }
    let arr = val.as_array().ok_or_else(|| format!("{ptr}/{key} must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, item) in arr.iter().enumerate() {
        let dp = format!("{ptr}/{key}/{i}");
        let dobj = get_obj(item, &dp)?;
        out.push((
            req_str(dobj, "module", &dp)?.to_owned(),
            req_str(dobj, "name", &dp)?.to_owned(),
            req_str(dobj, "kind", &dp)?.to_owned(),
        ));
    }
    out.sort();
    Ok(Some(out))
}

fn extract_audit_sources(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    sha_key: &str,
    ptr: &str,
) -> Result<BTreeSet<(String, String, String)>, String> {
    let mut out = BTreeSet::new();
    let Some(val) = obj.get(key) else {
        return Ok(out);
    };
    if val.is_null() {
        return Ok(out);
    }
    let arr = val.as_array().ok_or_else(|| format!("{ptr}/{key} must be an array"))?;
    for (i, item) in arr.iter().enumerate() {
        let sp = format!("{ptr}/{key}/{i}");
        let so = get_obj(item, &sp)?;
        out.insert((
            req_str(so, "module", &sp)?.to_owned(),
            req_str(so, "role", &sp)?.to_owned(),
            req_sha256(so, sha_key, &sp)?,
        ));
    }
    Ok(out)
}

fn extract_tcb_shims_summary(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Vec<String>, String> {
    let Some(val) = obj.get(key) else {
        return Ok(Vec::new());
    };
    if val.is_null() {
        return Ok(Vec::new());
    }
    let arr = val.as_array().ok_or_else(|| format!("{ptr}/{key} must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, entry) in arr.iter().enumerate() {
        let ep = format!("{ptr}/{key}/{i}");
        let eo = get_obj(entry, &ep)?;
        let id = req_str(eo, "id", &ep)?;
        let kind = req_str(eo, "kind", &ep)?;
        let status = req_str(eo, "status", &ep)?;
        let sha = opt_str(eo, "sha256").unwrap_or_default();
        let commit = opt_str(eo, "commit").unwrap_or_default();
        let mut guards = opt_str_vec(eo, "guards", &ep)?;
        guards.sort();
        out.push(format!(
            "{id} (kind={kind}, status={status}, commit={commit}, sha256={sha}, guards={guards:?})"
        ));
    }
    out.sort();
    out.dedup();
    Ok(out)
}

fn extract_excluded_items_paths(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Vec<String>, String> {
    let Some(val) = obj.get(key) else {
        return Ok(Vec::new());
    };
    if val.is_null() {
        return Ok(Vec::new());
    }
    let arr = val.as_array().ok_or_else(|| format!("{ptr}/{key} must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, entry) in arr.iter().enumerate() {
        let ep = format!("{ptr}/{key}/{i}");
        let eo = get_obj(entry, &ep)?;
        out.push(req_str(eo, "path", &ep)?.to_owned());
    }
    out.sort();
    out.dedup();
    Ok(out)
}

fn extract_unstable_feature_ids(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Vec<String>, String> {
    let Some(val) = obj.get(key) else {
        return Ok(Vec::new());
    };
    if val.is_null() {
        return Ok(Vec::new());
    }
    let arr = val.as_array().ok_or_else(|| format!("{ptr}/{key} must be an array"))?;
    let mut out = Vec::with_capacity(arr.len());
    for (i, entry) in arr.iter().enumerate() {
        let ep = format!("{ptr}/{key}/{i}");
        if let Some(s) = entry.as_str() {
            out.push(s.to_owned());
        } else {
            let eo = get_obj(entry, &ep)?;
            let id = req_str(eo, "id", &ep)?;
            let src = opt_str(eo, "source").unwrap_or_default();
            if src.is_empty() {
                out.push(id.to_owned());
            } else {
                out.push(format!("{id} ({src})"));
            }
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

fn extract_horizon(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Option<HorizonRecord>, String> {
    let Some(val) = obj.get(key) else {
        return Ok(None);
    };
    if val.is_null() {
        return Ok(None);
    }
    let path = format!("{ptr}/{key}");
    let ho = get_obj(val, &path)?;
    let kind = req_str(ho, "kind", &path)?;
    match kind {
        "unbounded" => Ok(Some(HorizonRecord::Unbounded)),
        "bounded" => {
            let k = req_u64(ho, "k", &path)?;
            Ok(Some(HorizonRecord::Bounded { k }))
        }
        "unknown" => {
            let raw_kind = opt_str(ho, "raw_kind").unwrap_or_else(|| "unknown".to_owned());
            Ok(Some(HorizonRecord::Unknown { raw_kind }))
        }
        other => Ok(Some(HorizonRecord::Unknown { raw_kind: other.to_owned() })),
    }
}

fn extract_correspondence_qualifiers(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Option<CorrespondenceQualifiers>, String> {
    let Some(val) = obj.get(key) else {
        return Ok(None);
    };
    if val.is_null() {
        return Ok(None);
    }
    let path = format!("{ptr}/{key}");
    let qo = get_obj(val, &path)?;
    let choice_total = req_bool(qo, "choice_total", &path)?;
    let mut assumed_seams = opt_str_vec(qo, "assumed_seams", &path)?;
    assumed_seams.sort();
    assumed_seams.dedup();
    let scope_kind = req_str(qo, "scope_kind", &path)?.to_owned();
    Ok(Some(CorrespondenceQualifiers { choice_total, assumed_seams, scope_kind }))
}

fn extract_model_system_relation(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<Option<ModelSystemRelation>, String> {
    let Some(val) = obj.get(key) else {
        return Ok(None);
    };
    if val.is_null() {
        return Ok(None);
    }
    let path = format!("{ptr}/{key}");
    let ro = get_obj(val, &path)?;
    let kind = req_str(ro, "kind", &path)?.to_owned();
    let direction = req_str(ro, "direction", &path)?.to_owned();
    let qualifier = opt_str(ro, "qualifier");
    let anchored_at = opt_str(ro, "anchored_at");
    let mut licensed_claim_shapes = opt_str_vec(ro, "licensed_claim_shapes", &path)?;
    licensed_claim_shapes.sort();
    licensed_claim_shapes.dedup();
    let mut unmodeled_downstream = opt_str_vec(ro, "unmodeled_downstream", &path)?;
    unmodeled_downstream.sort();
    unmodeled_downstream.dedup();
    Ok(Some(ModelSystemRelation {
        kind,
        direction,
        qualifier,
        anchored_at,
        licensed_claim_shapes,
        unmodeled_downstream,
    }))
}

/// Cross-validate every statement-relevant field of `inspect.receipt` against
/// the parsed raw Receipt v3 JSON so a stale or hand-crafted `--inspect-json`
/// cannot smuggle forged fields under a `[receipt]` label.
fn cross_check_inspect_against_raw(
    raw_val: &Value,
    rec: &serde_json::Map<String, Value>,
) -> Result<(), String> {
    let raw = get_obj(raw_val, "raw receipt")?;
    if raw.get("schema_version").and_then(Value::as_u64) != Some(3) {
        return Err("raw receipt schema_version must be 3".into());
    }
    let raw_status = req_str(raw, "status", "raw receipt")?;
    let insp_status = req_str(rec, "status", "inspect /receipt")?;
    if raw_status != insp_status {
        return Err(format!(
            "inspect/raw receipt mismatch on `status`: inspect=`{insp_status}` vs raw=`{raw_status}`"
        ));
    }

    let raw_cfg = get_obj(
        raw.get("configuration").ok_or("raw receipt missing `/configuration`")?,
        "raw receipt /configuration",
    )?;
    let raw_crate = req_str(raw_cfg, "crate_name", "raw receipt /configuration")?;
    let insp_crate = req_str(rec, "crate_name", "inspect /receipt")?;
    if raw_crate != insp_crate {
        return Err(format!(
            "inspect/raw receipt mismatch on `crate_name`: inspect=`{insp_crate}` vs raw=`{raw_crate}`"
        ));
    }
    let raw_panic = req_str(raw_cfg, "panic", "raw receipt /configuration")?;
    let insp_panic = req_str(rec, "panic", "inspect /receipt")?;
    if raw_panic != insp_panic {
        return Err(format!(
            "inspect/raw receipt mismatch on `panic`: inspect=`{insp_panic}` vs raw=`{raw_panic}`"
        ));
    }
    let raw_mir_preserve_ub =
        opt_bool_default(raw_cfg, "mir_preserve_ub", true, "raw receipt /configuration")?;
    let insp_mir_preserve_ub = opt_bool_default(rec, "mir_preserve_ub", true, "inspect /receipt")?;
    if raw_mir_preserve_ub != insp_mir_preserve_ub {
        return Err(format!(
            "inspect/raw receipt mismatch on `mir_preserve_ub`: inspect={insp_mir_preserve_ub} vs raw={raw_mir_preserve_ub}"
        ));
    }
    let raw_opt_level = opt_u64_default(raw_cfg, "opt_level", 0, "raw receipt /configuration")?;
    let insp_opt_level = opt_u64_default(rec, "opt_level", 0, "inspect /receipt")?;
    if raw_opt_level != insp_opt_level {
        return Err(format!(
            "inspect/raw receipt mismatch on `opt_level`: inspect={insp_opt_level} vs raw={raw_opt_level}"
        ));
    }
    let raw_debug_assertions =
        opt_bool_default(raw_cfg, "debug_assertions", false, "raw receipt /configuration")?;
    let insp_debug_assertions =
        opt_bool_default(rec, "debug_assertions", false, "inspect /receipt")?;
    if raw_debug_assertions != insp_debug_assertions {
        return Err(format!(
            "inspect/raw receipt mismatch on `debug_assertions`: inspect={insp_debug_assertions} vs raw={raw_debug_assertions}"
        ));
    }
    let raw_overflow_checks =
        opt_bool_default(raw_cfg, "overflow_checks", false, "raw receipt /configuration")?;
    let insp_overflow_checks = opt_bool_default(rec, "overflow_checks", false, "inspect /receipt")?;
    if raw_overflow_checks != insp_overflow_checks {
        return Err(format!(
            "inspect/raw receipt mismatch on `overflow_checks`: inspect={insp_overflow_checks} vs raw={raw_overflow_checks}"
        ));
    }
    if opt_str(raw, "assurance_stage") != opt_str(rec, "assurance_stage") {
        return Err("inspect/raw receipt mismatch on `assurance_stage`".into());
    }
    let raw_horizon = extract_horizon(raw, "horizon", "raw receipt")?;
    let insp_horizon = extract_horizon(rec, "horizon", "inspect /receipt")?;
    if raw_horizon != insp_horizon {
        return Err("inspect/raw receipt mismatch on `horizon`".into());
    }
    let raw_unhashed = match raw.get("toolchain_identity") {
        None | Some(Value::Null) => Vec::new(),
        Some(v) => {
            let tc = get_obj(v, "raw receipt /toolchain_identity")?;
            opt_str_vec(tc, "unhashed", "raw receipt /toolchain_identity")?
        }
    };
    let mut raw_stubs = opt_str_vec(raw_cfg, "assumed_stubs", "raw receipt /configuration")?;
    raw_stubs.sort();
    raw_stubs.dedup();
    let mut insp_stubs = opt_str_vec(rec, "assumed_stubs", "inspect /receipt")?;
    insp_stubs.sort();
    insp_stubs.dedup();
    if raw_stubs != insp_stubs {
        return Err(format!(
            "inspect/raw receipt mismatch on `assumed_stubs`: inspect={insp_stubs:?} vs raw={raw_stubs:?}"
        ));
    }

    let raw_scope =
        get_obj(raw.get("scope").ok_or("raw receipt missing `/scope`")?, "raw receipt /scope")?;
    let raw_scope_kind = req_str(raw_scope, "kind", "raw receipt /scope")?;
    let insp_scope_kind = req_str(rec, "scope_kind", "inspect /receipt")?;
    if raw_scope_kind != insp_scope_kind {
        return Err(format!(
            "inspect/raw receipt mismatch on `scope_kind`: inspect=`{insp_scope_kind}` vs raw=`{raw_scope_kind}`"
        ));
    }

    for key in [
        "capture_sha256",
        "request_sha256",
        "specification_manifest_sha256",
        "capture_binary_sha256",
        "model_manifest_sha256",
    ] {
        let r = req_sha256(raw, key, "raw receipt")?;
        let i = req_sha256(rec, key, "inspect /receipt")?;
        if r != i {
            return Err(format!(
                "inspect/raw receipt mismatch on `{key}`: inspect=`{i}` vs raw=`{r}`"
            ));
        }
    }
    if opt_sha256(raw, "spec_closure_sha256", "raw receipt")?
        != opt_sha256(rec, "spec_closure_sha256", "inspect /receipt")?
    {
        return Err("inspect/raw receipt mismatch on `spec_closure_sha256`".into());
    }

    let check_set = |label: &str, a: Vec<String>, b: Vec<String>| -> Result<(), String> {
        let sa: BTreeSet<String> = a.into_iter().collect();
        let sb: BTreeSet<String> = b.into_iter().collect();
        if sa != sb {
            return Err(format!(
                "inspect/raw receipt mismatch on `{label}`: inspect={sa:?} vs raw={sb:?}"
            ));
        }
        Ok(())
    };

    check_set("unhashed", opt_str_vec(rec, "unhashed", "inspect /receipt")?, raw_unhashed)?;
    check_set(
        "taint_reasons",
        opt_str_vec(rec, "taint_reasons", "inspect /receipt")?,
        opt_str_vec(raw, "taint_reasons", "raw receipt")?,
    )?;
    check_set(
        "assumptions",
        opt_str_vec(rec, "assumptions", "inspect /receipt")?,
        opt_str_vec(raw, "assumptions", "raw receipt")?,
    )?;
    check_set(
        "deferred",
        opt_str_vec(rec, "deferred", "inspect /receipt")?,
        opt_str_vec(raw, "deferred", "raw receipt")?,
    )?;

    // Top-level `spec_warnings`.
    let raw_spec_warnings = extract_spec_warnings(raw, "spec_warnings", "raw receipt")?;
    let insp_spec_warnings = extract_spec_warnings(rec, "spec_warnings", "inspect /receipt")?;
    if raw_spec_warnings != insp_spec_warnings {
        return Err("inspect/raw receipt mismatch on `spec_warnings`".into());
    }

    // Selected items.
    let extract_selected =
        |obj: &serde_json::Map<String, Value>, ptr: &str| -> Result<Vec<String>, String> {
            let arr = obj
                .get("selected")
                .and_then(Value::as_array)
                .ok_or_else(|| format!("{ptr}/selected must be an array"))?;
            let mut out = Vec::with_capacity(arr.len());
            for (i, e) in arr.iter().enumerate() {
                let eo = get_obj(e, &format!("{ptr}/selected/{i}"))?;
                out.push(req_str(eo, "path", &format!("{ptr}/selected/{i}"))?.to_owned());
            }
            out.sort();
            out.dedup();
            Ok(out)
        };
    let raw_sel = extract_selected(raw, "raw receipt")?;
    let insp_sel = extract_selected(rec, "inspect /receipt")?;
    if raw_sel != insp_sel {
        return Err(format!(
            "inspect/raw receipt mismatch on `selected`: inspect={insp_sel:?} vs raw={raw_sel:?}"
        ));
    }

    // Source digests.
    let extract_sources = |obj: &serde_json::Map<String, Value>,
                           ptr: &str|
     -> Result<BTreeSet<(String, String)>, String> {
        let arr = obj
            .get("sources")
            .and_then(Value::as_array)
            .ok_or_else(|| format!("{ptr}/sources must be an array"))?;
        let mut out = BTreeSet::new();
        for (i, e) in arr.iter().enumerate() {
            let eo = get_obj(e, &format!("{ptr}/sources/{i}"))?;
            out.insert((
                req_str(eo, "relative_path", &format!("{ptr}/sources/{i}"))?.to_owned(),
                req_sha256(eo, "sha256", &format!("{ptr}/sources/{i}"))?,
            ));
        }
        Ok(out)
    };
    let raw_src = extract_sources(raw, "raw receipt")?;
    let insp_src = extract_sources(rec, "inspect /receipt")?;
    if raw_src != insp_src {
        return Err("inspect/raw receipt mismatch on `sources`".into());
    }

    // Audit object.
    let raw_audit =
        get_obj(raw.get("audit").ok_or("raw receipt missing `/audit`")?, "raw receipt /audit")?;
    for (insp_key, raw_key) in [
        ("theorem", "theorem"),
        ("canonical_root", "canonicalRoot"),
        ("specification", "specification"),
    ] {
        let i = req_str(rec, insp_key, "inspect /receipt")?;
        let r = req_str(raw_audit, raw_key, "raw receipt /audit")?;
        if i != r {
            return Err(format!(
                "inspect/raw receipt mismatch on `{insp_key}`: inspect=`{i}` vs raw=`{r}`"
            ));
        }
    }
    if req_bool(rec, "replay", "inspect /receipt")?
        != req_bool(raw_audit, "replay", "raw receipt /audit")?
    {
        return Err("inspect/raw receipt mismatch on `replay`".into());
    }
    if req_bool(rec, "exact_type", "inspect /receipt")?
        != req_bool(raw_audit, "exactType", "raw receipt /audit")?
    {
        return Err("inspect/raw receipt mismatch on `exact_type`".into());
    }
    if req_u64(rec, "replayed_declarations", "inspect /receipt")?
        != req_u64(raw_audit, "replayedDeclarations", "raw receipt /audit")?
    {
        return Err("inspect/raw receipt mismatch on `replayed_declarations`".into());
    }
    if opt_str(rec, "audit_mode") != opt_str(raw_audit, "auditMode") {
        return Err("inspect/raw receipt mismatch on `audit_mode`".into());
    }
    if raw_audit.get("specWarnings").is_some_and(|v| !v.is_null()) {
        let audit_sw = extract_spec_warnings(raw_audit, "specWarnings", "raw receipt /audit")?;
        if audit_sw != raw_spec_warnings {
            return Err(
                "raw receipt `audit.specWarnings` differs from top-level `spec_warnings`".into()
            );
        }
    }
    check_set(
        "axioms",
        opt_str_vec(rec, "axioms", "inspect /receipt")?,
        opt_str_vec(raw_audit, "axioms", "raw receipt /audit")?,
    )?;
    let raw_sorry = opt_str_vec(raw_audit, "sorryDeclarations", "raw receipt /audit")?;
    if raw.get("sorry_declarations").is_some_and(|v| !v.is_null()) {
        check_set(
            "top_sorry_declarations",
            opt_str_vec(raw, "sorry_declarations", "raw receipt")?,
            raw_sorry.clone(),
        )?;
    }
    check_set(
        "sorry_declarations",
        opt_str_vec(rec, "sorry_declarations", "inspect /receipt")?,
        raw_sorry,
    )?;
    check_unique_sorted_list(
        "kernels_passed",
        opt_str_vec(rec, "kernels_passed", "inspect /receipt")?,
        opt_str_vec(raw_audit, "kernelsPassed", "raw receipt /audit")?,
    )?;
    check_unique_sorted_list(
        "kernels_skipped",
        opt_str_vec(rec, "kernels_skipped", "inspect /receipt")?,
        raw_skipped_kernels(raw_audit)?,
    )?;
    if rec.get("paranoid_quorum").and_then(Value::as_bool)
        != raw_audit.get("paranoidQuorum").and_then(Value::as_bool)
    {
        return Err("inspect/raw receipt mismatch on `paranoid_quorum`".into());
    }

    // `audit.sources` (raw uses camelCase `sourceSha256`, inspect uses
    // snake_case `source_sha256`).
    let raw_audit_sources =
        extract_audit_sources(raw_audit, "sources", "sourceSha256", "raw receipt /audit")?;
    let insp_audit_sources =
        extract_audit_sources(rec, "audit_sources", "source_sha256", "inspect /receipt")?;
    if raw_audit_sources != insp_audit_sources {
        return Err("inspect/raw receipt mismatch on `audit_sources`".into());
    }

    // `audit.specificationUserDecls`.
    let raw_user_decls =
        extract_user_decls(raw_audit, "specificationUserDecls", "raw receipt /audit")?;
    let insp_user_decls = extract_user_decls(rec, "specification_user_decls", "inspect /receipt")?;
    if raw_user_decls != insp_user_decls {
        return Err("inspect/raw receipt mismatch on `specification_user_decls`".into());
    }

    // Correspondence provenance (all rendered fields + canonical SHA-256).
    let raw_corr = get_obj(
        raw.get("correspondence_provenance")
            .ok_or("raw receipt missing `/correspondence_provenance`")?,
        "raw receipt /correspondence_provenance",
    )?;
    let raw_corr_app = raw_corr.get("applicable").and_then(Value::as_bool).unwrap_or(true);
    let insp_corr_app = req_bool(rec, "correspondence_applicable", "inspect /receipt")?;
    if raw_corr_app != insp_corr_app {
        return Err(format!(
            "inspect/raw receipt mismatch on `correspondence_applicable`: inspect={insp_corr_app} vs raw={raw_corr_app}"
        ));
    }
    let expected_reason = if raw_corr_app { None } else { opt_str(raw_corr, "reason") };
    if opt_str(rec, "correspondence_inapplicable_reason") != expected_reason {
        return Err("inspect/raw receipt mismatch on `correspondence_inapplicable_reason`".into());
    }
    let expected_claim_kind = if raw_corr_app { opt_str(raw_corr, "claim_kind") } else { None };
    if opt_str(rec, "correspondence_claim_kind") != expected_claim_kind {
        return Err("inspect/raw receipt mismatch on `correspondence_claim_kind`".into());
    }
    let expected_repo = if raw_corr_app { opt_str(raw_corr, "upstream_repository") } else { None };
    if opt_str(rec, "upstream_repository") != expected_repo {
        return Err("inspect/raw receipt mismatch on `upstream_repository`".into());
    }
    let expected_commit = if raw_corr_app { opt_str(raw_corr, "upstream_commit") } else { None };
    if opt_str(rec, "upstream_commit") != expected_commit {
        return Err("inspect/raw receipt mismatch on `upstream_commit`".into());
    }
    let raw_corr_bytes = serde_json::to_vec(raw_corr)
        .map_err(|e| format!("failed to canonicalize raw correspondence_provenance: {e}"))?;
    let expected_corr_sha = sha256_hex(&raw_corr_bytes);
    let insp_corr_sha = req_str(rec, "correspondence_provenance_sha256", "inspect /receipt")?;
    if !expected_corr_sha.eq_ignore_ascii_case(insp_corr_sha) {
        return Err(format!(
            "inspect/raw receipt mismatch on `correspondence_provenance_sha256`: inspect=`{insp_corr_sha}` vs raw=`{expected_corr_sha}`"
        ));
    }

    // Containment, experimental mode, shims, scope exclusions, unstable
    // features, permitted axioms, and model-system relation.
    let raw_sandbox = raw.get("elaboration_sandbox").and_then(Value::as_str).unwrap_or("none");
    let insp_sandbox = rec.get("elaboration_sandbox").and_then(Value::as_str).unwrap_or("none");
    if raw_sandbox != insp_sandbox {
        return Err(format!(
            "inspect/raw receipt mismatch on `elaboration_sandbox`: inspect=`{insp_sandbox}` vs raw=`{raw_sandbox}`"
        ));
    }
    let raw_exp = raw.get("experimental").and_then(Value::as_bool).unwrap_or(false);
    let insp_exp = rec.get("experimental").and_then(Value::as_bool).unwrap_or(false);
    if raw_exp != insp_exp {
        return Err(format!(
            "inspect/raw receipt mismatch on `experimental`: inspect={insp_exp} vs raw={raw_exp}"
        ));
    }
    check_set(
        "candidate_features",
        opt_str_vec(rec, "candidate_features", "inspect /receipt")?,
        opt_str_vec(raw, "candidate_features", "raw receipt")?,
    )?;
    check_set(
        "observed_anneal_unstable_features",
        extract_unstable_feature_ids(rec, "observed_anneal_unstable_features", "inspect /receipt")?,
        extract_unstable_feature_ids(raw, "observed_anneal_unstable_features", "raw receipt")?,
    )?;
    check_set(
        "permitted_axioms",
        opt_str_vec(rec, "permitted_axioms", "inspect /receipt")?,
        opt_str_vec(raw, "permitted_axioms", "raw receipt")?,
    )?;
    check_set(
        "correspondence_permitted_axioms",
        opt_str_vec(rec, "correspondence_permitted_axioms", "inspect /receipt")?,
        if raw_corr_app {
            opt_str_vec(raw_corr, "permitted_axioms", "raw /correspondence_provenance")?
        } else {
            Vec::new()
        },
    )?;
    check_set(
        "tcb_shims",
        extract_tcb_shims_summary(rec, "tcb_shims", "inspect /receipt")?,
        extract_tcb_shims_summary(raw, "tcb_shims", "raw receipt")?,
    )?;
    check_set(
        "correspondence_tcb_shims",
        extract_tcb_shims_summary(rec, "correspondence_tcb_shims", "inspect /receipt")?,
        if raw_corr_app {
            extract_tcb_shims_summary(raw_corr, "tcb_shims", "raw /correspondence_provenance")?
        } else {
            Vec::new()
        },
    )?;
    check_set(
        "correspondence_taint_reasons",
        opt_str_vec(rec, "correspondence_taint_reasons", "inspect /receipt")?,
        if raw_corr_app {
            opt_str_vec(raw_corr, "taint_reasons", "raw /correspondence_provenance")?
        } else {
            Vec::new()
        },
    )?;
    check_set(
        "scope_excluded_traits",
        opt_str_vec(rec, "scope_excluded_traits", "inspect /receipt")?,
        opt_str_vec(raw_scope, "excluded_traits", "raw receipt /scope")?,
    )?;
    check_set(
        "excluded_items",
        extract_excluded_items_paths(rec, "excluded_items", "inspect /receipt")?,
        extract_excluded_items_paths(raw, "excluded_items", "raw receipt")?,
    )?;
    let raw_rel = extract_model_system_relation(raw, "model_system_relation", "raw receipt")?;
    let insp_rel = extract_model_system_relation(rec, "model_system_relation", "inspect /receipt")?;
    if raw_rel != insp_rel {
        return Err("inspect/raw receipt mismatch on `model_system_relation`".into());
    }
    let raw_corr_rel = if raw_corr_app {
        extract_model_system_relation(
            raw_corr,
            "model_system_relation",
            "raw /correspondence_provenance",
        )?
    } else {
        None
    };
    let insp_corr_rel = extract_model_system_relation(
        rec,
        "correspondence_model_system_relation",
        "inspect /receipt",
    )?;
    if raw_corr_rel != insp_corr_rel {
        return Err("inspect/raw receipt mismatch on `correspondence_model_system_relation`".into());
    }
    let raw_quals = if raw_corr_app {
        extract_correspondence_qualifiers(raw_corr, "qualifiers", "raw /correspondence_provenance")?
    } else {
        None
    };
    let insp_quals =
        extract_correspondence_qualifiers(rec, "correspondence_qualifiers", "inspect /receipt")?;
    if raw_quals != insp_quals {
        return Err("inspect/raw receipt mismatch on `correspondence_qualifiers`".into());
    }

    // Specification envelope presence & full entry/field parity.
    let raw_env = raw_audit.get("specificationEnvelope").filter(|v| !v.is_null());
    let insp_env = rec.get("specification_envelope").filter(|v| !v.is_null());
    match (raw_env, insp_env) {
        (None, None) => {}
        (Some(re), Some(ie)) => {
            let ro = get_obj(re, "raw receipt /audit/specificationEnvelope")?;
            let io = get_obj(ie, "inspect /receipt/specification_envelope")?;
            for k in ["stubs", "refutations", "claim_shapes", "gaps"] {
                check_set(
                    &format!("specification_envelope.{k}"),
                    opt_str_vec(io, k, "inspect specification_envelope")?,
                    opt_str_vec(ro, k, "raw specificationEnvelope")?,
                )?;
            }
            let raw_entries =
                extract_envelope_entries(ro, "raw receipt /audit/specificationEnvelope")?;
            let insp_entries =
                extract_envelope_entries(io, "inspect /receipt/specification_envelope")?;
            if raw_entries != insp_entries {
                return Err(
                    "inspect/raw receipt mismatch on `specification_envelope.entries`".into()
                );
            }
            let raw_laws = extract_law_heads(ro, "raw receipt /audit/specificationEnvelope")?;
            let insp_laws = extract_law_heads(io, "inspect /receipt/specification_envelope")?;
            if raw_laws != insp_laws {
                return Err(
                    "inspect/raw receipt mismatch on `specification_envelope.law_heads`".into()
                );
            }
            if req_bool(io, "has_step_bounds", "inspect specification_envelope")?
                != req_bool(ro, "has_step_bounds", "raw specificationEnvelope")?
            {
                return Err(
                    "inspect/raw receipt mismatch on `specification_envelope.has_step_bounds`"
                        .into(),
                );
            }
        }
        _ => {
            return Err("inspect/raw receipt mismatch on `specification_envelope` presence".into());
        }
    }

    Ok(())
}

/// Parse `audit.mirProfileVersion` from the validated raw Receipt v3 JSON,
/// mirroring `tools/anneal-spec/obligations/src/receipt.rs`.
fn parse_raw_receipt_mir_profile_version(raw: &Value) -> Result<Option<u64>, String> {
    let root = get_obj(raw, "raw receipt")?;
    if root.get("schema_version").and_then(Value::as_u64) != Some(3) {
        return Err("raw receipt schema_version must be 3".into());
    }
    let audit = match root.get("audit") {
        Some(v) => get_obj(v, "raw receipt /audit")?,
        None => return Err("raw receipt missing `/audit` object".into()),
    };
    match audit.get("mirProfileVersion") {
        None | Some(Value::Null) => Ok(None),
        Some(v) => match v.as_u64() {
            Some(1) => Ok(Some(1)),
            Some(2) => Ok(Some(2)),
            _ => Err("raw receipt `audit.mirProfileVersion` must be 1 or 2".into()),
        },
    }
}

/// Parse `program.mir_profile_version` (or top-level `mir_profile_version`)
/// from a `capture.json` document.
fn parse_capture_mir_profile_version(raw: &Value) -> Result<u64, String> {
    let prog = raw.get("program").unwrap_or(raw);
    let obj = get_obj(prog, "capture.json /program")?;
    match obj.get("mir_profile_version").and_then(Value::as_u64) {
        Some(1) => Ok(1),
        Some(2) => Ok(2),
        other => Err(format!(
            "capture.json `program.mir_profile_version` must be 1 or 2 (found {other:?})"
        )),
    }
}

/// Parse `trusted/root-manifest.sha256` (`<64-hex>  <path>` lines).
pub fn parse_root_manifest(text: &str) -> Result<Vec<RootManifestEntry>, String> {
    let mut entries = Vec::new();
    for (idx, line) in text.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let mut parts = trimmed.split_whitespace();
        let sha =
            parts.next().ok_or_else(|| format!("root-manifest line {} missing digest", idx + 1))?;
        let path =
            parts.next().ok_or_else(|| format!("root-manifest line {} missing path", idx + 1))?;
        if parts.next().is_some() {
            return Err(format!("root-manifest line {} has trailing tokens", idx + 1));
        }
        let Some(norm_sha) = normalize_sha256_hex(sha) else {
            return Err(format!("root-manifest line {} has invalid SHA-256 `{sha}`", idx + 1));
        };
        entries.push(RootManifestEntry { path: path.to_owned(), sha256: norm_sha });
    }
    if entries.is_empty() {
        return Err("root-manifest.sha256 contains zero hash entries".into());
    }
    Ok(entries)
}

/// Extract the self-declared canonical content SHA-256 from an external
/// semantics profile card Markdown file (accepting either a Markdown table row
/// containing `Canonical Content Hash` with a backtick-quoted 64-hex digest, or
/// a `Canonical-Content-SHA256:` header comment).
pub fn parse_profile_card_sha256(text: &str) -> Result<String, String> {
    // Prefer the canonical table row for `Canonical Content Hash`.
    for line in text.lines() {
        if line.contains("Canonical Content Hash") {
            for seg in line.split('`') {
                if let Some(norm) = normalize_sha256_hex(seg.trim()) {
                    return Ok(norm);
                }
            }
        }
    }
    // Fall back to the header comment `Canonical-Content-SHA256:`.
    let mut saw_marker = false;
    for line in text.lines() {
        if let Some(rest) = line.split("Canonical-Content-SHA256:").nth(1) {
            saw_marker = true;
            let cand = rest.trim().trim_end_matches("-->").trim();
            if let Some(norm) = normalize_sha256_hex(cand) {
                return Ok(norm);
            }
        } else if saw_marker {
            let cand = line.trim().trim_end_matches("-->").trim();
            if let Some(norm) = normalize_sha256_hex(cand) {
                return Ok(norm);
            }
            saw_marker = false;
        }
    }
    Err("could not extract 64-hex Canonical Content Hash from profile card".into())
}

/// Strip Lean `--` line comments and nested `/- ... -/` block comments while
/// preserving string and character literals.
fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let n = bytes.len();
    let mut out = String::with_capacity(n);
    let mut i = 0usize;
    let mut depth = 0usize;
    let mut in_str = false;
    while i < n {
        let b = bytes[i];
        let nxt = if i + 1 < n { bytes[i + 1] } else { 0 };
        if depth > 0 {
            if b == b'/' && nxt == b'-' {
                depth += 1;
                i += 2;
            } else if b == b'-' && nxt == b'/' {
                depth -= 1;
                i += 2;
            } else {
                if b == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if in_str {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            if b == b'\\' && i + 1 < n {
                let esc = src[i + 1..].chars().next().unwrap();
                out.push(esc);
                i += 1 + esc.len_utf8();
            } else {
                if b == b'"' {
                    in_str = false;
                }
                i += ch.len_utf8();
            }
            continue;
        }
        let prev_is_ident = out
            .chars()
            .next_back()
            .is_some_and(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'');
        if !prev_is_ident && b == b'\'' && i + 2 < n {
            if bytes[i + 1] == b'\\' {
                if i + 3 < n && bytes[i + 3] == b'\'' {
                    out.push_str(&src[i..i + 4]);
                    i += 4;
                    continue;
                } else if matches!(bytes[i + 2], b'x' | b'u') {
                    let limit = n.min(i + 12);
                    if let Some(rel_end) = bytes[i + 3..limit].iter().position(|&c| c == b'\'')
                        && !bytes[i + 3..i + 3 + rel_end].contains(&b'\n')
                    {
                        let end = i + 3 + rel_end + 1;
                        out.push_str(&src[i..end]);
                        i = end;
                        continue;
                    }
                }
            } else if bytes[i + 1] != b'\'' && bytes[i + 1] != b'\n' {
                let ch = src[i + 1..].chars().next().unwrap();
                let end = i + 1 + ch.len_utf8();
                if end < n && bytes[end] == b'\'' {
                    out.push_str(&src[i..=end]);
                    i = end + 1;
                    continue;
                }
            }
        }
        if b == b'"' {
            in_str = true;
            out.push('"');
            i += 1;
        } else if b == b'/' && nxt == b'-' {
            depth = 1;
            i += 2;
        } else if b == b'-' && nxt == b'-' {
            while i < n && bytes[i] != b'\n' {
                i += 1;
            }
        } else {
            let ch = src[i..].chars().next().unwrap();
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Extract a Lean dotted identifier, preserving `«...»` guillemet-escaped
/// segments so namespaces like `namespace «Hints»` or `Pkg.«Hints»` are parsed
/// intact.
fn take_lean_ident(s: &str) -> String {
    let mut out = String::new();
    let mut chars = s.trim_start().chars().peekable();
    while let Some(&c) = chars.peek() {
        if c == '«' {
            out.push(chars.next().unwrap());
            for inner in chars.by_ref() {
                if inner == '\n' {
                    break;
                }
                out.push(inner);
                if inner == '»' {
                    break;
                }
            }
        } else if c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '\'' {
            out.push(chars.next().unwrap());
        } else {
            break;
        }
    }
    out
}

/// Split a Lean dotted identifier into segments on `.` outside `«...»`
/// guillemet escapes.
fn split_lean_ident_segments(ident: &str) -> Vec<String> {
    let mut segs = Vec::new();
    let mut cur = String::new();
    let mut in_guillemet = false;
    for c in ident.chars() {
        match c {
            '«' => {
                in_guillemet = true;
                cur.push(c);
            }
            '»' => {
                in_guillemet = false;
                cur.push(c);
            }
            '.' if !in_guillemet => {
                if !cur.is_empty() {
                    segs.push(std::mem::take(&mut cur));
                }
            }
            _ => cur.push(c),
        }
    }
    if !cur.is_empty() {
        segs.push(cur);
    }
    segs
}

/// Normalize a Lean identifier segment by stripping optional outer `«...»`
/// guillemets.
fn unescape_lean_seg(seg: &str) -> &str {
    let trimmed = seg.trim();
    trimmed.strip_prefix('«').and_then(|s| s.strip_suffix('»')).unwrap_or(trimmed)
}

/// Extract declared Lean item names (`def`, `abbrev`, `theorem`, `lemma`,
/// `structure`, `inductive`, `class`, `instance`, `axiom`, `opaque`) from
/// comment-stripped `Spec.lean`, tracking `namespace`/`section`/`end` blocks
/// so emitted names are fully qualified and match `specification_user_decls`.
fn extract_lean_decl_names(spec_lean: &str) -> Vec<String> {
    let stripped = strip_lean_comments(spec_lean);
    let mut names = BTreeSet::new();
    // Each scope entry is `(is_namespace, name_segments)`.
    let mut scopes: Vec<(bool, Vec<String>)> = Vec::new();

    for line in stripped.lines() {
        let mut rest = line.trim();
        // Strip leading `@[...]` attribute blocks on the same line.
        while let Some(after_at) = rest.strip_prefix("@[") {
            let Some(close) = after_at.find(']') else {
                rest = "";
                break;
            };
            rest = after_at[close + 1..].trim_start();
        }
        // Strip any sequence of Lean declaration/section modifiers before
        // checking `namespace`/`section`/`mutual`/`end` so forms like
        // `noncomputable section` and `public section` push a scope matching
        // their closing `end`.
        loop {
            let next = [
                "private ",
                "public ",
                "protected ",
                "noncomputable ",
                "partial ",
                "unsafe ",
                "scoped ",
                "local ",
            ]
            .iter()
            .find_map(|m| rest.strip_prefix(m));
            if let Some(n) = next {
                rest = n.trim_start();
            } else {
                break;
            }
        }
        if let Some(after_ns) = rest.strip_prefix("namespace ") {
            let ns = take_lean_ident(after_ns);
            if !ns.is_empty() {
                scopes.push((true, split_lean_ident_segments(&ns)));
            }
            continue;
        }
        if rest == "section" || rest.starts_with("section ") {
            let sec = rest.strip_prefix("section").map(take_lean_ident).unwrap_or_default();
            let segs = if sec.is_empty() { Vec::new() } else { split_lean_ident_segments(&sec) };
            scopes.push((false, segs));
            continue;
        }
        if rest == "mutual" || rest.starts_with("mutual ") {
            scopes.push((false, Vec::new()));
            continue;
        }
        if rest == "end" || rest.starts_with("end ") {
            let target = rest.strip_prefix("end").map(take_lean_ident).unwrap_or_default();
            if target.is_empty() {
                scopes.pop();
            } else {
                let target_segs = split_lean_ident_segments(&target);
                if let Some(pos) = scopes.iter().rposition(|(_, segs)| {
                    segs.len() >= target_segs.len()
                        && !target_segs.is_empty()
                        && segs[segs.len() - target_segs.len()..]
                            .iter()
                            .zip(target_segs.iter())
                            .all(|(a, b)| unescape_lean_seg(a) == unescape_lean_seg(b))
                }) {
                    let is_ns = scopes[pos].0;
                    let keep = scopes[pos].1.len().saturating_sub(target_segs.len());
                    let rem = scopes[pos].1[..keep].to_vec();
                    scopes.truncate(pos);
                    if !rem.is_empty() {
                        scopes.push((is_ns, rem));
                    }
                }
            }
            continue;
        }
        let after_kw = [
            "def ",
            "abbrev ",
            "theorem ",
            "lemma ",
            "structure ",
            "inductive ",
            "class ",
            "instance ",
            "axiom ",
            "opaque ",
        ]
        .iter()
        .find_map(|kw| rest.strip_prefix(kw));
        if let Some(after) = after_kw {
            let ident = take_lean_ident(after);
            if !ident.is_empty() {
                if let Some(rooted) = ident.strip_prefix("_root_.") {
                    if !rooted.is_empty() {
                        names.insert(rooted.to_owned());
                    }
                } else {
                    let ns_segs: Vec<&str> = scopes
                        .iter()
                        .filter(|(is_ns, _)| *is_ns)
                        .flat_map(|(_, segs)| segs.iter().map(String::as_str))
                        .collect();
                    if ns_segs.is_empty() {
                        names.insert(ident);
                    } else {
                        names.insert(format!("{}.{ident}", ns_segs.join(".")));
                    }
                }
            }
        }
    }
    names.into_iter().collect()
}

/// POSIX single-quote shell escaping with control characters stripped.
fn shell_quote(raw: &str) -> String {
    let clean: String = raw.chars().filter(|c| !c.is_control()).collect();
    if !clean.is_empty()
        && clean
            .bytes()
            .all(|b| matches!(b, b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'/' | b'.' | b'_' | b'-' | b':'))
    {
        clean
    } else {
        format!("'{}'", clean.replace('\'', "'\\''"))
    }
}

/// Return `true` iff `name` belongs to an internal proof-hint module or
/// namespace (`Hints`, `Hints.*`, `*.Hints`, `*.Hints.*`, including Lean
/// guillemet-escaped `«Hints»` segments), which is internal proof scaffolding
/// and must never be listed as a verified API guarantee or runtime check.
pub(crate) fn is_internal_proof_hint_decl(name: &str) -> bool {
    split_lean_ident_segments(name).into_iter().any(|seg| unescape_lean_seg(&seg) == "Hints")
}

/// Strips matched balanced outer parentheses around `s` (never stripping
/// unbalanced pairs such as `(a) && (b)`).
fn strip_balanced_outer_parens(mut s: &str) -> &str {
    loop {
        let trimmed = s.trim();
        let Some(inner) = trimmed.strip_prefix('(').and_then(|t| t.strip_suffix(')')) else {
            return trimmed;
        };
        let mut depth = 0usize;
        let mut balanced = true;
        for ch in inner.chars() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    if depth == 0 {
                        balanced = false;
                        break;
                    }
                    depth -= 1;
                }
                _ => {}
            }
        }
        if balanced && depth == 0 {
            s = inner;
        } else {
            return trimmed;
        }
    }
}

/// Return `true` iff `raw` is a trivially true proposition (`True`, `true`,
/// `()`, or a top-level constant-`True` Lean lambda `fun <binders> => True`).
/// Never treats `match ... | _ => True` or implications ending in `=> True` as
/// trivial.
fn is_trivially_true_clause(raw: &str) -> bool {
    let norm: String = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut cur = strip_balanced_outer_parens(&norm);
    loop {
        if cur.is_empty() || matches!(cur, "True" | "true" | "()") {
            return true;
        }
        let Some(after_fun) = cur.strip_prefix("fun ") else {
            return false;
        };
        let Some((binders, body)) = after_fun.split_once("=>") else {
            return false;
        };
        if binders.contains("match")
            || binders.contains('|')
            || binders.contains('∧')
            || binders.contains('∨')
            || binders.contains('→')
            || binders.contains('=')
        {
            return false;
        }
        cur = strip_balanced_outer_parens(body);
    }
}

/// Return `true` iff a `non_normative_context.expanded_contracts[]` clause
/// (`post_return`, `behavior_pre`, or `safety_pre`) carries a non-trivial
/// predicate (not empty, `True`, or a constant-`True` lambda).
pub(crate) fn is_nontrivial_post_return(raw: &str) -> bool {
    !is_trivially_true_clause(raw)
}

fn has_qualifying_shim(
    obj: &serde_json::Map<String, Value>,
    key: &str,
    ptr: &str,
) -> Result<bool, String> {
    let Some(val) = obj.get(key) else {
        return Ok(false);
    };
    if val.is_null() {
        return Ok(false);
    }
    let arr = val.as_array().ok_or_else(|| format!("{ptr}/{key} must be an array"))?;
    for (i, entry) in arr.iter().enumerate() {
        let ep = format!("{ptr}/{key}/{i}");
        let eo = get_obj(entry, &ep)?;
        if req_str(eo, "kind", &ep)? != "capture_driver" {
            return Ok(true);
        }
    }
    Ok(false)
}

fn strip_leading_generic_params(s: &str) -> &str {
    let s = s.trim_start();
    if !s.starts_with('<') {
        return s;
    }
    let mut depth = 0usize;
    for (i, ch) in s.char_indices() {
        match ch {
            '<' => depth += 1,
            '>' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return s[i + 1..].trim_start();
                }
            }
            _ => {}
        }
    }
    s
}

/// Normalize a Rust type expression for exact structural comparison across
/// `receipt.selected` paths and scanned `impl` headers: removes whitespace,
/// elides explicit lifetimes (`'a`), strips `where ...` clauses, and keeps
/// leaf identifiers of qualified type paths while preserving punctuation
/// (`&`, `mut`, `[...]`, `*const`, `*mut`, `<...>`, `(...)`).
fn normalize_rust_type(raw: &str) -> String {
    let no_where = raw.split(" where ").next().unwrap_or(raw).trim();
    let bytes = no_where.as_bytes();
    let n = bytes.len();
    let mut tokens: Vec<String> = Vec::new();
    let mut i = 0usize;
    while i < n {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'\'' {
            // Skip lifetime token `'ident` or `'_`.
            i += 1;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            continue;
        }
        if b == b':' && i + 1 < n && bytes[i + 1] == b':' {
            tokens.push("::".into());
            i += 2;
            continue;
        }
        if b.is_ascii_alphabetic() || b == b'_' {
            let start = i;
            while i < n && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push(no_where[start..i].to_owned());
            continue;
        }
        let ch = no_where[i..].chars().next().unwrap();
        tokens.push(ch.to_string());
        i += ch.len_utf8();
    }
    // Collapse module path prefixes (`a :: b :: Type` -> `Type`).
    let mut collapsed: Vec<String> = Vec::new();
    let mut j = 0usize;
    while j < tokens.len() {
        if j + 1 < tokens.len() && tokens[j + 1] == "::" {
            j += 2;
            continue;
        }
        collapsed.push(tokens[j].clone());
        j += 1;
    }
    collapsed.join(" ")
}

/// Extract the leaf identifier of a Rust trait or type head (ignoring generic
/// arguments and leading path segments).
fn rust_path_leaf_ident(raw: &str) -> &str {
    let no_where = raw.split(" where ").next().unwrap_or(raw).trim();
    let head = no_where.split('<').next().unwrap_or(no_where).trim();
    let seg = head.rsplit("::").next().unwrap_or(head).trim();
    let end =
        seg.bytes().position(|b| !(b.is_ascii_alphanumeric() || b == b'_')).unwrap_or(seg.len());
    &seg[..end]
}

/// Parse `<SelfTy as Path::Trait>::method` into `(self_ty, trait_leaf)` using
/// balanced `<...>` depth so generic self/trait types parse accurately.
fn parse_trait_impl_selected_path(selected_path: &str) -> Option<(&str, &str)> {
    let rest = selected_path.strip_prefix('<')?;
    let mut depth = 1usize;
    let mut as_pos: Option<usize> = None;
    let mut close_pos: Option<usize> = None;
    let bytes = rest.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => depth += 1,
            b'>' => {
                depth -= 1;
                if depth == 0 {
                    close_pos = Some(i);
                    break;
                }
            }
            b' ' if depth == 1 && as_pos.is_none() && rest[i..].starts_with(" as ") => {
                as_pos = Some(i);
                i += 4;
                continue;
            }
            _ => {}
        }
        i += 1;
    }
    let as_idx = as_pos?;
    let close_idx = close_pos?;
    let self_ty = rest[..as_idx].trim();
    let trait_path = rest[as_idx + 4..close_idx].trim();
    let trait_leaf = rust_path_leaf_ident(trait_path);
    if self_ty.is_empty() || trait_leaf.is_empty() {
        return None;
    }
    Some((self_ty, trait_leaf))
}

/// Split a scanned `impl ... Trait for SelfTy` header into
/// `(trait_leaf, self_ty)` on the top-level `" for "` separator outside
/// `<...>`.
fn parse_scanned_trait_impl(inner_scope: &str) -> Option<(&str, &str)> {
    let rest = inner_scope
        .strip_prefix("unsafe ")
        .unwrap_or(inner_scope)
        .strip_prefix("impl")
        .filter(|r| r.is_empty() || r.starts_with([' ', '<']))?;
    let after_gen = strip_leading_generic_params(rest);
    let mut depth = 0usize;
    let bytes = after_gen.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        match bytes[i] {
            b'<' => depth += 1,
            b'>' => depth = depth.saturating_sub(1),
            b' ' if depth == 0 && after_gen[i..].starts_with(" for ") => {
                let trait_part = after_gen[..i].trim();
                let raw_self = after_gen[i + 5..].trim();
                let self_part = raw_self.split(" where ").next().unwrap_or(raw_self).trim();
                let trait_leaf = rust_path_leaf_ident(trait_part);
                if !trait_leaf.is_empty() && !self_part.is_empty() {
                    return Some((trait_leaf, self_part));
                }
                return None;
            }
            _ => {}
        }
        i += 1;
    }
    None
}

/// Derive a Rust module path from a package-relative `.rs` source path:
/// `src/lib.rs`, `src/main.rs`, `lib.rs`, and `main.rs` map to the crate root
/// (`[]`), while `src/foo.rs`, `src/foo/mod.rs`, and `foo.rs` map to `["foo"]`.
fn file_module_segments(source_path: &str) -> Vec<&str> {
    let stripped = source_path.strip_prefix("src/").unwrap_or(source_path);
    let no_ext = stripped.strip_suffix(".rs").unwrap_or(stripped);
    let mut segs: Vec<&str> = no_ext.split('/').filter(|s| !s.is_empty()).collect();
    if matches!(segs.last().copied(), Some("lib" | "main" | "mod")) {
        segs.pop();
    }
    segs
}

/// Match a Rust-surface spec against a `receipt.selected` path using exact
/// whole-token matching on function name, crate/source-file module path, trait
/// leaf, normalized self type, and module / inherent-impl scope so same-named
/// functions in different files/impls or prefix-colliding types/traits (`Foo`
/// vs `FooBar`, `Tr` vs `TrExt`) never match.
fn rust_spec_matches_selected(crate_name: &str, selected_path: &str, sp: &RustSurfaceSpec) -> bool {
    let fn_matches =
        selected_path == sp.item_name || selected_path.ends_with(&format!("::{}", sp.item_name));
    if !fn_matches {
        return false;
    }
    if selected_path.starts_with('<') {
        let Some((sel_self_ty, sel_trait_leaf)) = parse_trait_impl_selected_path(selected_path)
        else {
            return false;
        };
        let Some(ctx) = sp.context.as_deref() else {
            return false;
        };
        let inner = ctx.rsplit(" :: ").next().unwrap_or(ctx).trim();
        let Some((ctx_trait_leaf, ctx_self_ty)) = parse_scanned_trait_impl(inner) else {
            return false;
        };
        return ctx_trait_leaf == sel_trait_leaf
            && normalize_rust_type(ctx_self_ty) == normalize_rust_type(sel_self_ty);
    }
    // Non-trait path like `crate::mod_a::Foo::f` or `a::new` or `f`: build the
    // expected module/inherent-type segments from `source_path` + scanned
    // `mod`/`impl` context and require the selected path's parent segments to
    // match, allowing at most one leading crate prefix equal to `crate` or
    // `crate_name` (with `-` normalized to `_`).
    let mut expected_segs: Vec<&str> = file_module_segments(&sp.source_path);
    if let Some(ctx) = sp.context.as_deref() {
        for scope in ctx.split(" :: ").map(str::trim).filter(|s| !s.is_empty()) {
            if let Some(mod_name) = scope.strip_prefix("mod ") {
                let m = mod_name.trim();
                if !m.is_empty() {
                    expected_segs.push(m);
                }
            } else if parse_scanned_trait_impl(scope).is_some() {
                return false;
            } else if let Some(rest) = scope
                .strip_prefix("unsafe ")
                .unwrap_or(scope)
                .strip_prefix("impl")
                .filter(|r| r.is_empty() || r.starts_with([' ', '<']))
            {
                let after_gen = strip_leading_generic_params(rest);
                let ty = rust_path_leaf_ident(after_gen);
                if ty.is_empty() {
                    return false;
                }
                expected_segs.push(ty);
            } else {
                return false;
            }
        }
    }
    let prefix = selected_path.strip_suffix(&format!("::{}", sp.item_name)).unwrap_or("");
    let parent_segs: Vec<&str> =
        if prefix.is_empty() { Vec::new() } else { prefix.split("::").collect() };
    let crate_ident = crate_name.replace('-', "_");
    let leading_is_crate = parent_segs.first().copied().is_some_and(|first| {
        first == "crate" || first == crate_name || first == crate_ident.as_str()
    });
    if expected_segs.is_empty() {
        // Crate-root item (`src/lib.rs` / `src/main.rs`, no nested mod/impl):
        // allow bare `f`, `crate::f`, or `<crate_name>::f`, never `submod::f`.
        return parent_segs.is_empty() || (parent_segs.len() == 1 && leading_is_crate);
    }
    parent_segs == expected_segs
        || (leading_is_crate
            && parent_segs.len() == expected_segs.len() + 1
            && parent_segs[1..] == expected_segs[..])
}

/// Assemble a complete, provenance-labeled `anneal-verification-statement/1`
/// from the four Phase-1 read-only inputs.
pub fn build_statement(inputs: &RenderInputs) -> Result<VerificationStatement, String> {
    let raw_receipt_bytes = read_regular_bytes(&inputs.receipt_path, "receipt")?;
    let actual_receipt_sha256 = sha256_hex(&raw_receipt_bytes);
    let raw_receipt_str = String::from_utf8(raw_receipt_bytes)
        .map_err(|e| format!("receipt is not valid UTF-8: {e}"))?;
    let raw_receipt_val: Value = serde_json::from_str(&raw_receipt_str)
        .map_err(|e| format!("malformed raw receipt JSON: {e}"))?;

    let inspect_str = obtain_inspect_json(inputs)?;
    let inspect_val: Value = serde_json::from_str(&inspect_str)
        .map_err(|e| format!("malformed `inspect --format=json` output: {e}"))?;
    let inspect_root = get_obj(&inspect_val, "inspect output")?;

    let inspect_receipt_sha = req_sha256(inspect_root, "receipt_sha256", "inspect")?;
    if inspect_receipt_sha != actual_receipt_sha256 {
        return Err(format!(
            "inspect receipt_sha256 ({inspect_receipt_sha}) does not match raw receipt file SHA-256 ({actual_receipt_sha256})"
        ));
    }

    let inv_violations = opt_str_vec(inspect_root, "invariant_violations", "inspect")?;
    if !inv_violations.is_empty() {
        return Err(format!("receipt has invariant violations: {}", inv_violations.join("; ")));
    }
    let pol_violations = opt_str_vec(inspect_root, "policy_violations", "inspect")?;
    if !pol_violations.is_empty() {
        return Err(format!("receipt failed inspect policy checks: {}", pol_violations.join("; ")));
    }
    let unrecognized_fields = opt_str_vec(inspect_root, "unrecognized_fields", "inspect")?;
    if !unrecognized_fields.is_empty() {
        return Err(format!(
            "receipt contains unrecognized field(s): {}",
            unrecognized_fields.join(", ")
        ));
    }
    if inputs.artifacts_dir.is_some() {
        let art = inspect_root
            .get("artifact_verification")
            .and_then(Value::as_object)
            .ok_or("inspect JSON missing `artifact_verification` after `--verify-artifacts`")?;
        let exact = req_bool(art, "exact_match", "inspect /artifact_verification")?;
        let failures = opt_str_vec(art, "failures", "inspect /artifact_verification")?;
        if !exact || !failures.is_empty() {
            return Err(format!(
                "artifact verification failed (exact_match={exact}): {}",
                failures.join("; ")
            ));
        }
    }

    let receipt_obj = inspect_root.get("receipt").ok_or("inspect JSON missing `receipt`")?;
    let rec = get_obj(receipt_obj, "inspect /receipt")?;
    if req_str(rec, "kind", "inspect /receipt")? != "success" {
        return Err(format!(
            "cannot render verification statement from non-success receipt (kind={})",
            req_str(rec, "kind", "inspect /receipt")?
        ));
    }

    // Cross-validate inspect JSON against raw receipt JSON so `--inspect-json`
    // cannot forge `[receipt]` fields even when `receipt_sha256` matches.
    cross_check_inspect_against_raw(&raw_receipt_val, rec)?;

    let mut prov: BTreeMap<String, ProvenanceLabel> = BTreeMap::new();

    // Subject (all from validated `inspect` output -> `receipt`).
    let crate_name = req_str(rec, "crate_name", "receipt")?.to_owned();
    let scope_kind = req_str(rec, "scope_kind", "receipt")?.to_owned();
    let capture_sha256 = req_sha256(rec, "capture_sha256", "receipt")?;
    let request_sha256 = req_sha256(rec, "request_sha256", "receipt")?;
    let specification_manifest_sha256 =
        req_sha256(rec, "specification_manifest_sha256", "receipt")?;
    let spec_closure_sha256 = opt_sha256(rec, "spec_closure_sha256", "receipt")?;

    let mut items = Vec::new();
    if let Some(arr) = rec.get("selected").and_then(Value::as_array) {
        for (i, entry) in arr.iter().enumerate() {
            let e = get_obj(entry, &format!("receipt /selected/{i}"))?;
            items.push(req_str(e, "path", &format!("receipt /selected/{i}"))?.to_owned());
        }
    }
    items.sort();
    items.dedup();

    let mut source_digests = Vec::new();
    if let Some(arr) = rec.get("sources").and_then(Value::as_array) {
        for (i, entry) in arr.iter().enumerate() {
            let e = get_obj(entry, &format!("receipt /sources/{i}"))?;
            source_digests.push(SourceDigest {
                relative_path: req_str(e, "relative_path", &format!("receipt /sources/{i}"))?
                    .to_owned(),
                sha256: req_sha256(e, "sha256", &format!("receipt /sources/{i}"))?,
            });
        }
    }
    source_digests.sort_by(|a, b| a.relative_path.cmp(&b.relative_path));

    prov.insert("subject.crate_name".into(), ProvenanceLabel::Receipt);
    prov.insert("subject.scope_kind".into(), ProvenanceLabel::Receipt);
    prov.insert("subject.items".into(), ProvenanceLabel::Receipt);
    prov.insert("subject.source_digests".into(), ProvenanceLabel::Receipt);
    prov.insert("subject.receipt_sha256".into(), ProvenanceLabel::Receipt);
    prov.insert("subject.capture_sha256".into(), ProvenanceLabel::Receipt);
    prov.insert("subject.request_sha256".into(), ProvenanceLabel::Receipt);
    prov.insert("subject.specification_manifest_sha256".into(), ProvenanceLabel::Receipt);
    if spec_closure_sha256.is_some() {
        prov.insert("subject.spec_closure_sha256".into(), ProvenanceLabel::Receipt);
    }

    // Core receipt claim & assumption metadata.
    let theorem = req_str(rec, "theorem", "receipt")?.to_owned();
    let canonical_root = req_str(rec, "canonical_root", "receipt")?.to_owned();
    let specification = req_str(rec, "specification", "receipt")?.to_owned();
    let mut assumed_stubs = opt_str_vec(rec, "assumed_stubs", "receipt")?;
    assumed_stubs.sort();
    assumed_stubs.dedup();
    let mut axioms = opt_str_vec(rec, "axioms", "receipt")?;
    axioms.sort();
    axioms.dedup();
    let taint_reasons = opt_str_vec(rec, "taint_reasons", "receipt")?;
    let tainted = !taint_reasons.is_empty();
    let receipt_assumptions = opt_str_vec(rec, "assumptions", "receipt")?;
    let mut deferred = opt_str_vec(rec, "deferred", "receipt")?;
    deferred.sort();
    deferred.dedup();

    let mut spec_warnings = Vec::new();
    if let Some(arr) = rec.get("spec_warnings").and_then(Value::as_array) {
        for (i, entry) in arr.iter().enumerate() {
            let e = get_obj(entry, &format!("receipt /spec_warnings/{i}"))?;
            let code = req_str(e, "code", &format!("receipt /spec_warnings/{i}"))?;
            let decl = opt_str(e, "declaration").filter(|s| !s.is_empty());
            let detail = opt_str(e, "message").or_else(|| opt_str(e, "summary"));
            let formatted = match (decl, detail) {
                (Some(d), Some(msg)) => format!("{code} @ {d}: {msg}"),
                (Some(d), None) => format!("{code} @ {d}"),
                (None, Some(msg)) => format!("{code}: {msg}"),
                (None, None) => code.to_owned(),
            };
            spec_warnings.push(formatted);
        }
    }
    spec_warnings.sort();

    let mut permitted_axioms = opt_str_vec(rec, "permitted_axioms", "receipt")?;
    permitted_axioms.extend(opt_str_vec(rec, "correspondence_permitted_axioms", "receipt")?);
    permitted_axioms.sort();
    permitted_axioms.dedup();
    let mut tcb_shims_set: BTreeSet<String> =
        extract_tcb_shims_summary(rec, "tcb_shims", "receipt")?.into_iter().collect();
    for s in extract_tcb_shims_summary(rec, "correspondence_tcb_shims", "receipt")? {
        tcb_shims_set.insert(s);
    }
    let tcb_shims: Vec<String> = tcb_shims_set.into_iter().collect();
    let excluded_items = extract_excluded_items_paths(rec, "excluded_items", "receipt")?;
    let mut scope_excluded_traits = opt_str_vec(rec, "scope_excluded_traits", "receipt")?;
    scope_excluded_traits.sort();
    scope_excluded_traits.dedup();
    let mut candidate_features = opt_str_vec(rec, "candidate_features", "receipt")?;
    candidate_features.sort();
    candidate_features.dedup();
    let observed_anneal_unstable_features =
        extract_unstable_feature_ids(rec, "observed_anneal_unstable_features", "receipt")?;
    let experimental = rec.get("experimental").and_then(Value::as_bool).unwrap_or(false);
    // Mirrors `SuccessReceipt::stability_channel` in `cargo anneal inspect`:
    // `candidate_features` count as cartridge-sourced unstable features even
    // when a receipt predates their mirror in
    // `observed_anneal_unstable_features`, and `experimental: true` alone
    // marks a dependency on candidate-tier semantics.
    let unstable_channel = experimental
        || !candidate_features.is_empty()
        || !observed_anneal_unstable_features.is_empty();
    if let Some(sc) = opt_str(inspect_root, "stability_channel") {
        let expected_sc = if unstable_channel { "unstable" } else { "stable" };
        if sc != expected_sc {
            return Err(format!(
                "inspect `stability_channel` ({sc}) disagrees with the receipt's `experimental`, `candidate_features`, and observed_anneal_unstable_features (expected `{expected_sc}`)"
            ));
        }
    }
    let has_tcb_qualifying_shim = has_qualifying_shim(rec, "tcb_shims", "receipt")?
        || has_qualifying_shim(rec, "correspondence_tcb_shims", "receipt")?;
    let mut correspondence_taint_reasons =
        opt_str_vec(rec, "correspondence_taint_reasons", "receipt")?;
    correspondence_taint_reasons.sort();
    correspondence_taint_reasons.dedup();
    let elaboration_sandbox =
        opt_str(rec, "elaboration_sandbox").unwrap_or_else(|| "none".to_owned());
    let assurance_stage = opt_str(rec, "assurance_stage");
    let horizon = extract_horizon(rec, "horizon", "receipt")?;
    let mir_preserve_ub = opt_bool_default(rec, "mir_preserve_ub", true, "receipt")?;
    let opt_level = opt_u64_default(rec, "opt_level", 0, "receipt")?;
    let debug_assertions = opt_bool_default(rec, "debug_assertions", false, "receipt")?;
    let overflow_checks = opt_bool_default(rec, "overflow_checks", false, "receipt")?;
    let mut sorry_declarations = opt_str_vec(rec, "sorry_declarations", "receipt")?;
    sorry_declarations.sort();
    sorry_declarations.dedup();
    let mut unhashed = opt_str_vec(rec, "unhashed", "receipt")?;
    unhashed.sort();
    unhashed.dedup();
    let model_system_relation =
        extract_model_system_relation(rec, "model_system_relation", "receipt")?;
    let correspondence_model_system_relation =
        extract_model_system_relation(rec, "correspondence_model_system_relation", "receipt")?;
    let correspondence_qualifiers =
        extract_correspondence_qualifiers(rec, "correspondence_qualifiers", "receipt")?;

    let mut external_contracts: BTreeSet<String> = BTreeSet::new();
    let mut disclosed_gaps: BTreeSet<String> = receipt_assumptions.iter().cloned().collect();
    let mut claim_shapes: BTreeSet<String> = BTreeSet::new();
    let mut waived_inhabitation_items: BTreeSet<String> = BTreeSet::new();
    let mut refutations_set: BTreeSet<String> = BTreeSet::new();
    let mut envelope_entries: Vec<(String, bool, bool, bool)> = Vec::new();
    let mut envelope_present = false;

    if let Some(env_val) = rec.get("specification_envelope").filter(|v| !v.is_null()) {
        envelope_present = true;
        let env = get_obj(env_val, "receipt /specification_envelope")?;
        for s in opt_str_vec(env, "stubs", "specification_envelope")? {
            external_contracts.insert(s);
        }
        for g in opt_str_vec(env, "gaps", "specification_envelope")? {
            disclosed_gaps.insert(g);
        }
        for c in opt_str_vec(env, "claim_shapes", "specification_envelope")? {
            claim_shapes.insert(c);
        }
        for r in opt_str_vec(env, "refutations", "specification_envelope")? {
            refutations_set.insert(r);
        }
        if let Some(entries) = env.get("entries").and_then(Value::as_array) {
            for (i, entry) in entries.iter().enumerate() {
                let e = get_obj(entry, &format!("specification_envelope /entries/{i}"))?;
                let id = req_str(e, "identity", "specification_envelope entry")?;
                if e.get("require_inhabited").and_then(Value::as_bool) == Some(false) {
                    waived_inhabitation_items.insert(id.to_owned());
                }
                let terminates = e.get("terminates").and_then(Value::as_bool).unwrap_or(false);
                let no_unwind = e.get("no_unwind").and_then(Value::as_bool).unwrap_or(false);
                let no_abort = e.get("no_abort").and_then(Value::as_bool).unwrap_or(false);
                envelope_entries.push((id.to_owned(), terminates, no_unwind, no_abort));
            }
        }
    }

    prov.insert("tainted".into(), ProvenanceLabel::Receipt);
    prov.insert("claim.theorem".into(), ProvenanceLabel::Receipt);
    prov.insert("claim.canonical_root".into(), ProvenanceLabel::Receipt);
    prov.insert("claim.specification".into(), ProvenanceLabel::Receipt);
    prov.insert("claim.claim_shapes".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.assumed_stubs".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.external_contracts".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.disclosed_gaps".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.axioms".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.permitted_axioms".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.tcb_shims".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.excluded_items".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.scope_excluded_traits".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.candidate_features".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.observed_anneal_unstable_features".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.correspondence_taint_reasons".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.taint_reasons".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.deferred".into(), ProvenanceLabel::Receipt);
    prov.insert("assumptions.spec_warnings".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.elaboration_sandbox".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.experimental".into(), ProvenanceLabel::Receipt);
    if assurance_stage.is_some() {
        prov.insert("trusted_base.assurance_stage".into(), ProvenanceLabel::Receipt);
    }
    if horizon.is_some() {
        prov.insert("claim.horizon".into(), ProvenanceLabel::Receipt);
    }
    prov.insert("trusted_base.mir_preserve_ub".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.opt_level".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.debug_assertions".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.overflow_checks".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.sorry_declarations".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.unhashed".into(), ProvenanceLabel::Receipt);
    if model_system_relation.is_some() {
        prov.insert("semantics.model_system_relation".into(), ProvenanceLabel::Receipt);
    }
    if correspondence_model_system_relation.is_some() {
        prov.insert(
            "semantics.correspondence_model_system_relation".into(),
            ProvenanceLabel::Receipt,
        );
    }
    if correspondence_qualifiers.is_some() {
        prov.insert("semantics.correspondence_qualifiers".into(), ProvenanceLabel::Receipt);
    }

    // Input 2a: Receipt-bound `sources[]` `.rs` files -> literal Rust specs.
    let mut rust_surface_specs: Vec<RustSurfaceSpec> = Vec::new();
    let mut spec_bloat_warnings: Vec<SpecBloatWarning> = Vec::new();
    if let Some(src_root) = &inputs.source_root {
        for sd in &source_digests {
            if !sd.relative_path.ends_with(".rs") {
                continue;
            }
            let bytes = read_checked_relative_file(src_root, &sd.relative_path, "source file")?;
            let actual = sha256_hex(&bytes);
            if actual != sd.sha256 {
                return Err(format!(
                    "source file `{}` SHA-256 mismatch: expected receipt digest {}, got {}",
                    sd.relative_path, sd.sha256, actual
                ));
            }
            let text = String::from_utf8(bytes)
                .map_err(|e| format!("source file `{}` is not UTF-8: {e}", sd.relative_path))?;
            let extracted =
                extract_rust_surface_specs(&sd.relative_path, &text, ProvenanceLabel::SidecarBound);
            for sp in extracted {
                if sp.spec_longer_than_code {
                    spec_bloat_warnings.push(SpecBloatWarning {
                        source_path: sp.source_path.clone(),
                        item_name: sp.item_name.clone(),
                        context: sp.context.clone(),
                        ordinal: sp.ordinal,
                        spec_lines: sp.spec_lines,
                        rust_code_lines: sp.rust_code_lines,
                    });
                }
                rust_surface_specs.push(sp);
            }
        }
        prov.insert("claim.rust_surface_specs".into(), ProvenanceLabel::SidecarBound);
        prov.insert("claim.spec_bloat_warnings".into(), ProvenanceLabel::SidecarBound);
    }

    // Input 2b: `spec-surface.golden.json` (bound via `spec_closure_sha256` on
    // envelope receipts; unbound otherwise).
    let mut expanded_contracts: Vec<ExpandedContract> = Vec::new();
    let mut lean_names_set: BTreeSet<String> = BTreeSet::new();
    let mut hint_lean_names_set: BTreeSet<String> = BTreeSet::new();
    let mut receipt_primary_lean_names: BTreeSet<String> = BTreeSet::new();
    let mut spec_lean_expected_sha: Option<String> = None;
    let mut spec_closure_prov: Option<ProvenanceLabel> = None;

    if let Some(user_decls) = rec.get("specification_user_decls").and_then(Value::as_array) {
        for d in user_decls {
            let hint_mod =
                d.get("module").and_then(Value::as_str).is_some_and(is_internal_proof_hint_decl);
            if let Some(n) = d.get("name").and_then(Value::as_str) {
                lean_names_set.insert(n.to_owned());
                if hint_mod || is_internal_proof_hint_decl(n) {
                    hint_lean_names_set.insert(n.to_owned());
                } else {
                    receipt_primary_lean_names.insert(n.to_owned());
                }
            }
        }
    }

    // Normative per-identity table from receipt-verified
    // `specification_envelope.entries`, taking strict authority over unchecked
    // `non_normative_context.expanded_contracts` for `is_unsafe`, effects, and
    // verification membership.
    #[derive(Clone, Copy)]
    struct NormativeEntrySummary {
        is_unsafe: Option<bool>,
        terminates: bool,
        no_unwind: bool,
        no_abort: bool,
        require_inhabited: bool,
    }
    // Fail-closed duplicate-entry merger: `Some(true)` wins, `Some(false)`
    // requires both entries to agree, and unknown (`None`) never upgrades to
    // safe `Some(false)`.
    let merge_is_unsafe = |a: Option<bool>, b: Option<bool>| match (a, b) {
        (Some(true), _) | (_, Some(true)) => Some(true),
        (Some(false), Some(false)) => Some(false),
        _ => None,
    };
    let panic_mode = opt_str(rec, "panic").unwrap_or_default();
    let mut normative_entries_by_id: BTreeMap<String, NormativeEntrySummary> = BTreeMap::new();
    let mut normative_has_step_bounds = false;
    if let Some(spec_env) = rec.get("specification_envelope").and_then(Value::as_object) {
        normative_has_step_bounds =
            spec_env.get("has_step_bounds").and_then(Value::as_bool).unwrap_or(false);
        if let Some(entries) = spec_env.get("entries").and_then(Value::as_array) {
            for entry in entries {
                if let Some(eo) = entry.as_object()
                    && let Some(id) = eo.get("identity").and_then(Value::as_str)
                {
                    let parsed = NormativeEntrySummary {
                        is_unsafe: eo.get("is_unsafe").and_then(Value::as_bool),
                        terminates: eo.get("terminates").and_then(Value::as_bool).unwrap_or(false),
                        no_unwind: eo.get("no_unwind").and_then(Value::as_bool).unwrap_or(false),
                        no_abort: eo.get("no_abort").and_then(Value::as_bool).unwrap_or(false),
                        require_inhabited: eo
                            .get("require_inhabited")
                            .and_then(Value::as_bool)
                            .unwrap_or(true),
                    };
                    normative_entries_by_id
                        .entry(id.to_owned())
                        .and_modify(|prev| {
                            prev.is_unsafe = merge_is_unsafe(prev.is_unsafe, parsed.is_unsafe);
                            prev.terminates &= parsed.terminates;
                            prev.no_unwind &= parsed.no_unwind;
                            prev.no_abort &= parsed.no_abort;
                            prev.require_inhabited &= parsed.require_inhabited;
                        })
                        .or_insert(parsed);
                }
            }
        }
    }

    if let Some(sc_path) = &inputs.spec_closure_path {
        let sc_bytes = read_regular_bytes(sc_path, "spec-surface.golden.json")?;
        let sc_sha = sha256_hex(&sc_bytes);
        let label = match &spec_closure_sha256 {
            Some(expected) => {
                if &sc_sha != expected {
                    return Err(format!(
                        "spec-surface.golden.json SHA-256 mismatch: expected receipt spec_closure_sha256 {expected}, got {sc_sha}"
                    ));
                }
                ProvenanceLabel::SidecarBound
            }
            None => ProvenanceLabel::SidecarUnbound,
        };
        spec_closure_prov = Some(label);
        let sc_val: Value = serde_json::from_slice(&sc_bytes)
            .map_err(|e| format!("malformed spec-surface.golden.json: {e}"))?;
        let sc_obj = get_obj(&sc_val, "spec-surface.golden.json")?;

        if let Some(rsm) = sc_obj.get("root_spec_module").and_then(Value::as_object)
            && label == ProvenanceLabel::SidecarBound
        {
            spec_lean_expected_sha = opt_str(rsm, "sha256").and_then(|s| normalize_sha256_hex(&s));
        }
        if let Some(decls) = sc_obj.get("user_declarations").and_then(Value::as_array) {
            for d in decls {
                let hint_mod = label == ProvenanceLabel::SidecarBound
                    && d.get("module")
                        .and_then(Value::as_str)
                        .is_some_and(is_internal_proof_hint_decl);
                if let Some(n) = d.get("name").and_then(Value::as_str) {
                    lean_names_set.insert(n.to_owned());
                    // Never allow a sidecar (bound or unbound) to reclassify a
                    // receipt-recorded primary specification declaration into
                    // `hint_lean_names`, and only trust sidecar `module`
                    // metadata when the sidecar is cryptographically bound.
                    if !receipt_primary_lean_names.contains(n)
                        && (hint_mod || is_internal_proof_hint_decl(n))
                    {
                        hint_lean_names_set.insert(n.to_owned());
                    }
                }
            }
        }
        // Only cryptographically bound `spec-surface.golden.json` may
        // contribute normative envelope summaries (and when the receipt already
        // supplies `specification_envelope`, bound sidecar entries can only
        // tighten/enrich receipt-present identities, never introduce new ones).
        if label == ProvenanceLabel::SidecarBound
            && let Some(env_sum) = sc_obj.get("envelope_summary").and_then(Value::as_object)
        {
            if !envelope_present {
                normative_has_step_bounds =
                    env_sum.get("has_step_bounds").and_then(Value::as_bool).unwrap_or(false);
            }
            if let Some(entries) = env_sum.get("entries").and_then(Value::as_array) {
                for entry in entries {
                    if let Some(eo) = entry.as_object()
                        && let Some(id) = eo.get("identity").and_then(Value::as_str)
                    {
                        let parsed = NormativeEntrySummary {
                            is_unsafe: eo.get("is_unsafe").and_then(Value::as_bool),
                            terminates: eo
                                .get("terminates")
                                .and_then(Value::as_bool)
                                .unwrap_or(false),
                            no_unwind: eo
                                .get("no_unwind")
                                .and_then(Value::as_bool)
                                .unwrap_or(false),
                            no_abort: eo.get("no_abort").and_then(Value::as_bool).unwrap_or(false),
                            require_inhabited: eo
                                .get("require_inhabited")
                                .and_then(Value::as_bool)
                                .unwrap_or(true),
                        };
                        if let Some(prev) = normative_entries_by_id.get_mut(id) {
                            // Preserve a receipt-verified `Some(false)` when a
                            // bound sidecar entry omits `is_unsafe`, while
                            // duplicate sidecar entries (`!envelope_present`)
                            // merge fail-closed via `merge_is_unsafe`.
                            prev.is_unsafe = if envelope_present {
                                match (prev.is_unsafe, parsed.is_unsafe) {
                                    (Some(true), _) | (_, Some(true)) => Some(true),
                                    (Some(false), Some(false) | None) => Some(false),
                                    _ => None,
                                }
                            } else {
                                merge_is_unsafe(prev.is_unsafe, parsed.is_unsafe)
                            };
                            prev.terminates &= parsed.terminates;
                            prev.no_unwind &= parsed.no_unwind;
                            prev.no_abort &= parsed.no_abort;
                            prev.require_inhabited &= parsed.require_inhabited;
                        } else if !envelope_present {
                            normative_entries_by_id.insert(id.to_owned(), parsed);
                        }
                    }
                }
            }
        }
        if let Some(nnc) = sc_obj.get("non_normative_context").and_then(Value::as_object)
            && let Some(contracts) = nnc.get("expanded_contracts").and_then(Value::as_array)
        {
            for (i, c) in contracts.iter().enumerate() {
                let co = get_obj(c, &format!("spec-surface expanded_contracts/{i}"))?;
                let eff = co.get("effects").and_then(Value::as_object);
                let identity = req_str(co, "identity", "expanded_contracts")?.to_owned();
                let non_norm_u = co.get("is_unsafe").and_then(Value::as_bool);
                let non_norm_term =
                    eff.and_then(|m| m.get("terminates")).and_then(Value::as_bool).unwrap_or(false);
                let non_norm_no_unwind =
                    eff.and_then(|m| m.get("no_unwind")).and_then(Value::as_bool).unwrap_or(false);
                let non_norm_no_abort =
                    eff.and_then(|m| m.get("no_abort")).and_then(Value::as_bool).unwrap_or(false);
                let non_norm_req_inhab =
                    co.get("require_inhabited").and_then(Value::as_bool).unwrap_or(true);
                let (
                    normative_verified,
                    is_unsafe,
                    terminates,
                    no_unwind,
                    no_abort,
                    require_inhabited,
                ) = if label == ProvenanceLabel::SidecarBound
                    && let Some(ne) = normative_entries_by_id.get(&identity)
                {
                    // Unchecked `non_norm_u` may only tighten toward `unsafe`
                    // (`Some(true)`), never upgrade normative `None` to safe
                    // `Some(false)`.
                    let resolved_unsafe = match (ne.is_unsafe, non_norm_u) {
                        (Some(true), _) | (_, Some(true)) => Some(true),
                        (Some(false), _) => Some(false),
                        (None, _) => None,
                    };
                    let resolved_no_abort = ne.no_abort && non_norm_no_abort;
                    // Under `--panic abort`, literal termination also requires
                    // `no_abort` (matching `claim.kinds` below) because aborts
                    // are terminal in MIR semantics even when runtime hooks may
                    // diverge.
                    let resolved_terminates = ne.terminates
                        && non_norm_term
                        && (panic_mode != "abort" || resolved_no_abort);
                    (
                        Some(true),
                        resolved_unsafe,
                        resolved_terminates,
                        ne.no_unwind && non_norm_no_unwind,
                        resolved_no_abort,
                        ne.require_inhabited && non_norm_req_inhab,
                    )
                } else {
                    // Identity absent from the normative specification envelope
                    // (or unbound sidecar): never assert safety or verified
                    // effect/step-bound guarantees from unchecked metadata.
                    (
                        Some(false),
                        if non_norm_u == Some(true) { Some(true) } else { None },
                        false,
                        false,
                        false,
                        non_norm_req_inhab,
                    )
                };
                let max_steps = if normative_verified == Some(true)
                    && normative_has_step_bounds
                    && terminates
                {
                    opt_str(co, "max_steps")
                } else {
                    None
                };
                expanded_contracts.push(ExpandedContract {
                    identity,
                    normative_verified,
                    is_unsafe,
                    signature: opt_str(co, "signature"),
                    safety_pre: opt_str(co, "safety_pre"),
                    behavior_pre: opt_str(co, "behavior_pre"),
                    post_return: opt_str(co, "post_return"),
                    max_steps,
                    terminates,
                    no_unwind,
                    no_abort,
                    require_inhabited,
                });
            }
        }
        prov.insert("claim.expanded_contracts".into(), label);
    }

    // Input 2c: `Spec.lean` (bound if SHA-256 matches bound
    // `spec-surface.golden.json` `root_spec_module.sha256` or an
    // `audit_sources` specification entry; otherwise `sidecar-unbound`).
    let mut lean_names_prov = if !lean_names_set.is_empty() {
        spec_closure_prov.unwrap_or(ProvenanceLabel::Receipt)
    } else {
        ProvenanceLabel::Receipt
    };
    if let Some(sl_path) = &inputs.spec_lean_path {
        let sl_bytes = read_regular_bytes(sl_path, "Spec.lean")?;
        let sl_sha = sha256_hex(&sl_bytes);
        let matches_audit_source =
            rec.get("audit_sources").and_then(Value::as_array).is_some_and(|arr| {
                arr.iter().any(|entry| {
                    entry.get("role").and_then(Value::as_str) == Some("specification")
                        && entry
                            .get("source_sha256")
                            .and_then(Value::as_str)
                            .is_some_and(|s| s.eq_ignore_ascii_case(&sl_sha))
                })
            });
        let matches_closure =
            spec_lean_expected_sha.as_deref().is_some_and(|s| s.eq_ignore_ascii_case(&sl_sha));
        let sl_prov = if matches_closure || matches_audit_source {
            ProvenanceLabel::SidecarBound
        } else {
            ProvenanceLabel::SidecarUnbound
        };
        let sl_text = String::from_utf8(sl_bytes)
            .map_err(|e| format!("Spec.lean is not valid UTF-8: {e}"))?;
        for n in extract_lean_decl_names(&sl_text) {
            if is_internal_proof_hint_decl(&n) {
                hint_lean_names_set.insert(n.clone());
            }
            lean_names_set.insert(n);
        }
        if sl_prov == ProvenanceLabel::SidecarUnbound {
            lean_names_prov = ProvenanceLabel::SidecarUnbound;
        } else if lean_names_prov != ProvenanceLabel::SidecarUnbound {
            lean_names_prov = sl_prov;
        }
    }
    prov.insert("claim.lean_names".into(), lean_names_prov);

    // Input 1b & Input 3: `mir_profile_version` strictly from raw receipt
    // (`audit.mirProfileVersion`) and/or receipt-bound `capture.json`
    // (`program.mir_profile_version`). Never silently infer from
    // `canonical_root` under a `[receipt]` label.
    let raw_profile = parse_raw_receipt_mir_profile_version(&raw_receipt_val)?;
    let capture_profile = if let Some(cap_path) = &inputs.capture_json_path {
        let cap_bytes = read_regular_bytes(cap_path, "capture.json")?;
        let cap_sha = sha256_hex(&cap_bytes);
        if cap_sha != capture_sha256 {
            return Err(format!(
                "capture.json SHA-256 mismatch: expected receipt capture_sha256 {capture_sha256}, got {cap_sha}"
            ));
        }
        let cap_val: Value = serde_json::from_slice(&cap_bytes)
            .map_err(|e| format!("malformed capture.json: {e}"))?;
        Some(parse_capture_mir_profile_version(&cap_val)?)
    } else {
        None
    };

    if let (Some(r), Some(c)) = (raw_profile, capture_profile)
        && r != c
    {
        return Err(format!(
            "disagreement between raw receipt audit.mirProfileVersion ({r}) and capture.json program.mir_profile_version ({c})"
        ));
    }

    let (mir_profile_version, profile_prov) = match (raw_profile, capture_profile) {
        (Some(v), _) => (Some(v), ProvenanceLabel::ReceiptRaw),
        (None, Some(v)) => (Some(v), ProvenanceLabel::SidecarBound),
        (None, None) => (None, ProvenanceLabel::Receipt),
    };
    let profile_id = match mir_profile_version {
        Some(1) => "mir-profile-v1".to_owned(),
        Some(2) => "mir-profile-v2".to_owned(),
        _ => "mir-profile-unknown".to_owned(),
    };
    prov.insert("semantics.mir_profile_version".into(), profile_prov);
    prov.insert("semantics.profile_id".into(), profile_prov);

    let correspondence_applicable = req_bool(rec, "correspondence_applicable", "receipt")?;
    let correspondence_claim_kind = opt_str(rec, "correspondence_claim_kind");
    let correspondence_inapplicable_reason = opt_str(rec, "correspondence_inapplicable_reason");
    let correspondence_provenance_sha256 =
        req_sha256(rec, "correspondence_provenance_sha256", "receipt")?;
    let upstream_repository = opt_str(rec, "upstream_repository");
    let upstream_commit = opt_str(rec, "upstream_commit");

    prov.insert("semantics.correspondence_applicable".into(), ProvenanceLabel::Receipt);
    if correspondence_claim_kind.is_some() {
        prov.insert("semantics.correspondence_claim_kind".into(), ProvenanceLabel::Receipt);
    }
    if correspondence_inapplicable_reason.is_some() {
        prov.insert(
            "semantics.correspondence_inapplicable_reason".into(),
            ProvenanceLabel::Receipt,
        );
    }
    if upstream_repository.is_some() {
        prov.insert("semantics.upstream_repository".into(), ProvenanceLabel::Receipt);
    }
    if upstream_commit.is_some() {
        prov.insert("semantics.upstream_commit".into(), ProvenanceLabel::Receipt);
    }
    prov.insert("semantics.correspondence_provenance_sha256".into(), ProvenanceLabel::Receipt);

    // Mirror trusted `cargo anneal inspect` assurance qualification tags plus
    // stability channel and experimental mode so normative claim kinds and
    // top-of-page warnings never overstate assurance relative to `inspect`.
    let has_prov_qual = correspondence_qualifiers.as_ref().is_some_and(|q| {
        !q.choice_total || !q.assumed_seams.is_empty() || q.scope_kind == "partial_gate"
    }) || !correspondence_taint_reasons.is_empty();
    let has_excluded_traits = !scope_excluded_traits.is_empty();
    let mut qualification_tags: Vec<String> = Vec::new();
    if let Some(h) = horizon.as_ref()
        && h.is_restricted()
    {
        qualification_tags.push(format!("horizon={}", h.format_summary()));
    }
    if has_tcb_qualifying_shim {
        qualification_tags.push("tcb_shims=non_empty".into());
    }
    if has_prov_qual {
        qualification_tags.push("provenance=qualified".into());
    }
    if !correspondence_applicable {
        qualification_tags.push("correspondence=inapplicable".into());
    }
    if has_excluded_traits {
        qualification_tags.push("scope=excluded_traits".into());
    }
    if unstable_channel {
        qualification_tags.push("stability_channel=unstable".into());
    }
    if experimental {
        qualification_tags.push("experimental".into());
    }
    if !qualification_tags.is_empty() {
        prov.insert("claim.qualification_tags".into(), ProvenanceLabel::Receipt);
    }

    // Derive claim kinds universally (or explicitly qualified for partial
    // coverage, bounded/unknown verification horizon, `sorryAx` dependence,
    // taint, and trusted `inspect` assurance qualifications) strictly from
    // verified receipt metadata. Functional claims inferred from non-normative
    // `expanded_contracts` or heuristic Rust surface attributes are explicitly
    // qualified as `(non-normative)` with `sidecar-unbound` provenance so they
    // are never mistaken for receipt-checked proofs.
    let sorry_dependent = !sorry_declarations.is_empty()
        || axioms.iter().any(|a| a == "sorryAx")
        || taint_reasons.iter().any(|t| t == "sorry_in_proof");
    let qualify_kind = |base: &str, is_partial: bool| -> String {
        let mut quals: Vec<String> = Vec::new();
        if is_partial {
            quals.push("partial".into());
        }
        match horizon.as_ref() {
            Some(HorizonRecord::Bounded { k }) => quals.push(format!("bounded k={k}")),
            Some(HorizonRecord::Unknown { raw_kind }) => {
                quals.push(format!("horizon unknown:{raw_kind}"))
            }
            None | Some(HorizonRecord::Unbounded) => {}
        }
        if sorry_dependent {
            quals.push("sorry-dependent".into());
        } else if tainted {
            quals.push("tainted".into());
        }
        if !correspondence_applicable {
            quals.push("correspondence inapplicable".into());
        }
        if has_tcb_qualifying_shim {
            quals.push("tcb shims".into());
        }
        if has_prov_qual {
            quals.push("provenance qualified".into());
        }
        if has_excluded_traits {
            quals.push("excluded traits".into());
        }
        if unstable_channel {
            quals.push("unstable channel".into());
        }
        if experimental {
            quals.push("experimental".into());
        }
        if quals.is_empty() { base.to_owned() } else { format!("{base} ({})", quals.join(", ")) }
    };
    let mut claim_kinds: Vec<String> = vec![qualify_kind("UB-freedom", false)];
    let mut claim_kinds_prov = ProvenanceLabel::Receipt;
    if envelope_present && !envelope_entries.is_empty() {
        let panic_free_count = envelope_entries
            .iter()
            .filter(|(_, _, no_unwind, no_abort)| match panic_mode.as_str() {
                "abort" => *no_abort,
                _ => *no_unwind && *no_abort,
            })
            .count();
        if panic_free_count == envelope_entries.len() {
            claim_kinds.push(qualify_kind("panic-freedom", false));
        } else if panic_free_count > 0 {
            claim_kinds.push(qualify_kind("panic-freedom", true));
        }
        // Under `--panic abort`, literal termination also requires `no_abort`
        // because aborts are terminal in MIR semantics even when runtime hooks
        // may diverge.
        let term_count = envelope_entries
            .iter()
            .filter(|(_, terminates, _, no_abort)| match panic_mode.as_str() {
                "abort" => *terminates && *no_abort,
                _ => *terminates,
            })
            .count();
        if term_count == envelope_entries.len() {
            claim_kinds.push(qualify_kind("termination", false));
        } else if term_count > 0 {
            claim_kinds.push(qualify_kind("termination", true));
        }
    } else if !envelope_present && panic_mode == "unwind" && mir_profile_version == Some(1) {
        claim_kinds.push(qualify_kind("panic-freedom", false));
        if profile_prov != ProvenanceLabel::Receipt {
            claim_kinds_prov = profile_prov;
        }
    }

    let mut non_normative_kinds: Vec<String> = Vec::new();
    let has_bound_contracts =
        spec_closure_prov == Some(ProvenanceLabel::SidecarBound) && !expanded_contracts.is_empty();
    if envelope_present && !envelope_entries.is_empty() && has_bound_contracts {
        let post_ids: BTreeSet<&str> = expanded_contracts
            .iter()
            .filter(|c| c.post_return.as_deref().is_some_and(is_nontrivial_post_return))
            .map(|c| c.identity.as_str())
            .collect();
        let covered =
            envelope_entries.iter().filter(|(id, _, _, _)| post_ids.contains(id.as_str())).count();
        if covered == envelope_entries.len() {
            non_normative_kinds.push("functional (non-normative)".to_owned());
        } else if covered > 0 {
            non_normative_kinds.push("functional (partial, non-normative)".to_owned());
        }
    } else if !items.is_empty() && !rust_surface_specs.is_empty() {
        let selected_with_ensures = items
            .iter()
            .filter(|sel| {
                rust_surface_specs.iter().any(|sp| {
                    rust_spec_matches_selected(&crate_name, sel, sp)
                        && sp.attributes.iter().any(|a| a.contains("ensures("))
                })
            })
            .count();
        if selected_with_ensures == items.len() {
            non_normative_kinds.push("functional (non-normative)".to_owned());
        } else if selected_with_ensures > 0 {
            non_normative_kinds.push("functional (partial, non-normative)".to_owned());
        }
    }
    prov.insert("claim.kinds".into(), claim_kinds_prov);
    prov.insert("claim.envelope_present".into(), ProvenanceLabel::Receipt);
    if !non_normative_kinds.is_empty() {
        prov.insert("claim.non_normative_kinds".into(), ProvenanceLabel::SidecarUnbound);
    }

    // Optional external semantics profile card sidecar (`sidecar-unbound`).
    // `profile_card_sha256` records the actual SHA-256 of the supplied file
    // bytes so edits that fail to update the card's self-declared hash still
    // alter the statement and show up in `--diff`; the self-declared canonical
    // content hash is stored separately in `profile_card_declared_hash`.
    let (profile_card_sha256, profile_card_declared_hash) = if let Some(pc_path) =
        &inputs.profile_card_path
    {
        let pc_bytes = read_regular_bytes(pc_path, "profile card")?;
        let file_sha = sha256_hex(&pc_bytes);
        let pc_text = String::from_utf8(pc_bytes)
            .map_err(|e| format!("profile card is not valid UTF-8: {e}"))?;
        let declared_sha = parse_profile_card_sha256(&pc_text)?;
        prov.insert("semantics.profile_card_sha256".into(), ProvenanceLabel::SidecarUnbound);
        prov.insert("semantics.profile_card_declared_hash".into(), ProvenanceLabel::SidecarUnbound);
        (Some(file_sha), Some(declared_sha))
    } else {
        (None, None)
    };

    // Input 4: `trusted/root-manifest.sha256` (ALWAYS `sidecar-unbound` in
    // Phase 1).
    let (root_manifest_sha256, root_manifest_entries) = if let Some(rm_path) =
        &inputs.root_manifest_path
    {
        let rm_bytes = read_regular_bytes(rm_path, "trusted/root-manifest.sha256")?;
        let rm_sha = sha256_hex(&rm_bytes);
        let rm_text = String::from_utf8(rm_bytes)
            .map_err(|e| format!("trusted/root-manifest.sha256 is not UTF-8: {e}"))?;
        let entries = parse_root_manifest(&rm_text)?;
        prov.insert("trusted_base.root_manifest_sha256".into(), ProvenanceLabel::SidecarUnbound);
        prov.insert("trusted_base.root_manifest_entries".into(), ProvenanceLabel::SidecarUnbound);
        (Some(rm_sha), entries)
    } else {
        (None, Vec::new())
    };

    let mut kernels_passed = opt_str_vec(rec, "kernels_passed", "receipt")?;
    kernels_passed.sort();
    kernels_passed.dedup();
    let mut kernels_skipped = opt_str_vec(rec, "kernels_skipped", "receipt")?;
    kernels_skipped.sort();
    kernels_skipped.dedup();
    let paranoid_quorum = rec.get("paranoid_quorum").and_then(Value::as_bool);
    let audit_mode = opt_str(rec, "audit_mode");
    let replay = req_bool(rec, "replay", "receipt")?;
    let exact_type = req_bool(rec, "exact_type", "receipt")?;
    let replayed_declarations = req_u64(rec, "replayed_declarations", "receipt")?;
    let capture_binary_sha256 = req_sha256(rec, "capture_binary_sha256", "receipt")?;
    let model_manifest_sha256 = req_sha256(rec, "model_manifest_sha256", "receipt")?;

    prov.insert("trusted_base.kernels_passed".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.kernels_skipped".into(), ProvenanceLabel::Receipt);
    if paranoid_quorum.is_some() {
        prov.insert("trusted_base.paranoid_quorum".into(), ProvenanceLabel::Receipt);
    }
    if audit_mode.is_some() {
        prov.insert("trusted_base.audit_mode".into(), ProvenanceLabel::Receipt);
    }
    prov.insert("trusted_base.replay".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.exact_type".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.replayed_declarations".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.capture_binary_sha256".into(), ProvenanceLabel::Receipt);
    prov.insert("trusted_base.model_manifest_sha256".into(), ProvenanceLabel::Receipt);

    // Conservative scrutiny derivation strictly from validated receipt fields:
    // - Proofs depending on `sorryAx` / `sorry_declarations` / `sorry_in_proof`
    //   receive `SorryDependent` (strictly below `KernelChecked`).
    // - Other tainted receipts are capped at `KernelChecked`.
    // - `MultiKernelQuorum` requires `audit_mode == Some("ndjson_comparator")`,
    //   `paranoid_quorum != Some(false)`, and >=2 unique non-empty trimmed
    //   passing kernels (matching trusted `cargo-anneal` policy).
    // - When multi-kernel audit metadata (`kernelsPassed`, `kernelsSkipped`,
    //   `auditMode`, or `paranoidQuorum`) is present on raw `/audit`, replay
    //   count is the number of unique trimmed non-empty `kernels_passed`
    //   entries; otherwise it is 1 iff `replay` is true (matching trusted
    //   `evaluate_policy`). Assign `KernelReplayed` only when count >= 1.
    let raw_audit_obj = raw_receipt_val.get("audit").and_then(Value::as_object);
    let has_multi_kernel_meta = raw_audit_obj.is_some_and(|a| {
        a.get("kernelsPassed").is_some_and(|v| !v.is_null())
            || a.get("kernelsSkipped").is_some_and(|v| !v.is_null())
            || a.get("auditMode").is_some_and(|v| !v.is_null())
            || a.get("paranoidQuorum").is_some_and(|v| !v.is_null())
    });
    let unique_passed_kernels = kernels_passed
        .iter()
        .map(|k| k.trim())
        .filter(|k| !k.is_empty())
        .collect::<BTreeSet<_>>()
        .len();
    let effective_replay_kernels = if has_multi_kernel_meta {
        unique_passed_kernels
    } else if replay {
        1
    } else {
        0
    };
    let multi_kernel_quorum = audit_mode.as_deref() == Some("ndjson_comparator")
        && paranoid_quorum != Some(false)
        && unique_passed_kernels >= 2;
    let scrutiny = if sorry_dependent {
        ScrutinyLevel::SorryDependent
    } else if tainted {
        ScrutinyLevel::KernelChecked
    } else if multi_kernel_quorum {
        ScrutinyLevel::MultiKernelQuorum
    } else if effective_replay_kernels >= 1 {
        ScrutinyLevel::KernelReplayed
    } else {
        ScrutinyLevel::KernelChecked
    };
    prov.insert("scrutiny".into(), ProvenanceLabel::Receipt);

    // Honest non-vacuity summary: report `clean` only when envelope
    // inhabitation evidence is present; report `no-warnings` when only
    // `spec_warnings` ran with zero warnings, and `not-reported` when absent
    // on the raw receipt.
    let raw_has_spec_warnings =
        raw_receipt_val.as_object().is_some_and(|o| o.contains_key("spec_warnings"));
    let non_vacuity_status = if !refutations_set.is_empty() {
        "refutations-present"
    } else if !spec_warnings.is_empty() || !waived_inhabitation_items.is_empty() {
        "warnings-present"
    } else if envelope_present {
        "clean"
    } else if raw_has_spec_warnings {
        "no-warnings"
    } else {
        "not-reported"
    };
    prov.insert("non_vacuity".into(), ProvenanceLabel::Receipt);
    prov.insert("non_vacuity.status".into(), ProvenanceLabel::Receipt);
    prov.insert("non_vacuity.spec_warning_count".into(), ProvenanceLabel::Receipt);
    prov.insert("non_vacuity.waived_inhabitation_items".into(), ProvenanceLabel::Receipt);
    prov.insert("non_vacuity.refutations".into(), ProvenanceLabel::Receipt);

    // Shell-quoted, complete reproduce command preserving the caller's exact
    // paths (excluded from `statement_sha256` so digests stay portable across
    // hosts).
    let q_path = |p: &Path| shell_quote(&p.to_string_lossy());
    let rec_arg = q_path(&inputs.receipt_path);
    let mut repro =
        format!("cargo anneal inspect {rec_arg} --format=json --passive --unknown-fields=deny");
    if let Some(art) = &inputs.artifacts_dir {
        repro.push_str(&format!(" --verify-artifacts {}", q_path(art)));
    }
    repro.push_str(&format!(" && anneal-statement --receipt {rec_arg}"));
    if let Some(p) = &inputs.inspect_json_path {
        repro.push_str(&format!(" --inspect-json {}", q_path(p)));
    }
    if let Some(p) = &inputs.artifacts_dir {
        repro.push_str(&format!(" --artifacts-dir {}", q_path(p)));
    }
    if let Some(p) = &inputs.source_root {
        repro.push_str(&format!(" --source-root {}", q_path(p)));
    }
    if let Some(p) = &inputs.spec_closure_path {
        repro.push_str(&format!(" --spec-closure {}", q_path(p)));
    }
    if let Some(p) = &inputs.spec_lean_path {
        repro.push_str(&format!(" --spec-lean {}", q_path(p)));
    }
    if let Some(p) = &inputs.capture_json_path {
        repro.push_str(&format!(" --capture-json {}", q_path(p)));
    }
    if let Some(p) = &inputs.root_manifest_path {
        repro.push_str(&format!(" --root-manifest {}", q_path(p)));
    }
    if let Some(p) = &inputs.profile_card_path {
        repro.push_str(&format!(" --profile-card {}", q_path(p)));
    }

    let inspect_source = if inputs.inspect_json_path.is_some() {
        InspectSource::Supplied
    } else {
        InspectSource::Live
    };

    // When `--inspect-json` was supplied instead of running live
    // `cargo-anneal`, downgrade `receipt` and `receipt-raw` entries in
    // `field_provenance` to `receipt-supplied` so JSON consumers reading
    // `field_provenance` alone never mistake supplied inputs for
    // live-verified receipts.
    if inspect_source == InspectSource::Supplied {
        for label in prov.values_mut() {
            if matches!(*label, ProvenanceLabel::Receipt | ProvenanceLabel::ReceiptRaw) {
                *label = ProvenanceLabel::ReceiptSupplied;
            }
        }
    }

    let mut stmt = VerificationStatement {
        schema: STATEMENT_SCHEMA.to_owned(),
        statement_sha256: String::new(),
        inspect_source,
        tainted,
        subject: SubjectSection {
            crate_name,
            scope_kind,
            items,
            source_digests,
            receipt_sha256: actual_receipt_sha256,
            capture_sha256,
            request_sha256,
            specification_manifest_sha256,
            spec_closure_sha256,
        },
        claim: ClaimSection {
            kinds: claim_kinds,
            non_normative_kinds,
            qualification_tags,
            horizon,
            envelope_present,
            theorem,
            canonical_root,
            specification,
            claim_shapes: claim_shapes.into_iter().collect(),
            rust_surface_specs,
            spec_bloat_warnings,
            expanded_contracts,
            lean_names: lean_names_set.into_iter().collect(),
            hint_lean_names: hint_lean_names_set.into_iter().collect(),
        },
        assumptions: AssumptionsSection {
            assumed_stubs,
            external_contracts: external_contracts.into_iter().collect(),
            disclosed_gaps: disclosed_gaps.into_iter().collect(),
            axioms,
            permitted_axioms,
            tcb_shims,
            excluded_items,
            scope_excluded_traits,
            candidate_features,
            observed_anneal_unstable_features,
            correspondence_taint_reasons,
            taint_reasons,
            deferred,
            spec_warnings,
        },
        semantics: SemanticsSection {
            mir_profile_version,
            profile_id,
            profile_card_sha256,
            profile_card_declared_hash,
            correspondence_applicable,
            correspondence_claim_kind,
            correspondence_inapplicable_reason,
            correspondence_qualifiers,
            correspondence_provenance_sha256,
            model_system_relation,
            correspondence_model_system_relation,
            upstream_repository,
            upstream_commit,
        },
        trusted_base: TrustedBaseSection {
            root_manifest_sha256,
            root_manifest_entries,
            elaboration_sandbox,
            experimental,
            assurance_stage,
            mir_preserve_ub,
            opt_level,
            debug_assertions,
            overflow_checks,
            sorry_declarations,
            unhashed,
            kernels_passed,
            kernels_skipped,
            paranoid_quorum,
            audit_mode,
            replay,
            exact_type,
            replayed_declarations,
            capture_binary_sha256,
            model_manifest_sha256,
        },
        scrutiny,
        non_vacuity: NonVacuitySection {
            status: non_vacuity_status.to_owned(),
            spec_warning_count: 0,
            waived_inhabitation_items: waived_inhabitation_items.into_iter().collect(),
            refutations: refutations_set.into_iter().collect(),
        },
        reproduce: repro,
        field_provenance: prov,
    };
    stmt.non_vacuity.spec_warning_count = stmt.assumptions.spec_warnings.len();
    stmt.statement_sha256 = stmt.compute_content_sha256()?;
    Ok(stmt)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_lean_decls_with_attributes_modifiers_and_ignores_comments() {
        let src = r#"
/-
def CommentedOut : Prop := True
theorem AlsoCommented : True := trivial
-/
-- def LineCommented : Nat := 0
@[simp] private noncomputable def helperDef : Nat := 1
protected theorem mainThm : True := trivial
@[inline] lemma auxLemma : True := trivial
structure SpecCfg where
  x : Nat
inductive Mode where
  | a
instance instMode : Inhabited Mode := ⟨.a⟩
abbrev MyAlias := Nat
"#;
        let names = extract_lean_decl_names(src);
        for expected in
            ["MyAlias", "Mode", "SpecCfg", "auxLemma", "helperDef", "instMode", "mainThm"]
        {
            assert!(names.iter().any(|n| n == expected), "missing `{expected}` in {names:?}");
        }
        assert!(!names.iter().any(|n| n.contains("Commented")), "leaked comment: {names:?}");
    }

    #[test]
    fn extracts_qualified_names_across_namespaces_and_sections() {
        let src = r#"
namespace Spec.Inner
section Helpers
def helper : Prop := True
end Helpers
def mainSpec : Prop := True
def _root_.TopLevel : Prop := True
end Inner
def outerSpec : Prop := True
end Spec
def rootSpec : Prop := True
"#;
        let names = extract_lean_decl_names(src);
        assert_eq!(
            names,
            vec![
                "Spec.Inner.helper",
                "Spec.Inner.mainSpec",
                "Spec.outerSpec",
                "TopLevel",
                "rootSpec"
            ]
        );

        // `noncomputable section`, `public section`, and `mutual` blocks must
        // push anonymous non-namespace scopes so their closing `end` does not
        // pop the enclosing `namespace Spec`.
        let modified_src = r#"
namespace Spec
noncomputable section
def a : Prop := True
end
public section
def b : Prop := True
end
mutual
def c : Prop := True
def d : Prop := True
end
def e : Prop := True
end Spec
"#;
        assert_eq!(
            extract_lean_decl_names(modified_src),
            vec!["Spec.a", "Spec.b", "Spec.c", "Spec.d", "Spec.e"]
        );
    }

    #[test]
    fn strip_lean_comments_handles_char_literals_containing_quote() {
        let src = r#"
def quoteChar : Char := '"'
def escapedQuote : Char := '\"'
-- def CommentedOut : Prop := True
def RealAfterChar : Prop := True
"#;
        let names = extract_lean_decl_names(src);
        assert!(names.iter().any(|n| n == "quoteChar"), "missing quoteChar: {names:?}");
        assert!(names.iter().any(|n| n == "escapedQuote"), "missing escapedQuote: {names:?}");
        assert!(names.iter().any(|n| n == "RealAfterChar"), "missing RealAfterChar: {names:?}");
        assert!(
            !names.iter().any(|n| n == "CommentedOut"),
            "commented decl leaked after char literal: {names:?}"
        );
    }

    #[test]
    fn rust_spec_matches_selected_enforces_exact_tokens_and_self_type() {
        let mk = |item: &str, ctx: Option<&str>| RustSurfaceSpec {
            source_path: "src/lib.rs".into(),
            item_name: item.into(),
            context: ctx.map(str::to_owned),
            ordinal: 0,
            attributes: vec!["#[anneal::spec(ensures(true))]".into()],
            spec_lines: 1,
            rust_code_lines: 3,
            spec_longer_than_code: false,
            provenance: ProvenanceLabel::SidecarBound,
        };
        assert!(rust_spec_matches_selected(
            "zerocopy",
            "<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
            &mk("split_at_unchecked", Some("impl SplitByteSlice for &[u8]"))
        ));
        // Different self type must NOT match.
        assert!(!rust_spec_matches_selected(
            "mycrate",
            "<u16 as Tr>::m",
            &mk("m", Some("impl Tr for u8"))
        ));
        // Prefix-colliding trait name must NOT match.
        assert!(!rust_spec_matches_selected(
            "mycrate",
            "<u8 as Tr>::m",
            &mk("m", Some("impl TrExt for u8"))
        ));
        // Prefix-colliding inherent impl / mod name must NOT match.
        assert!(!rust_spec_matches_selected(
            "mycrate",
            "crate::Foo::m",
            &mk("m", Some("impl FooBar"))
        ));
        assert!(!rust_spec_matches_selected(
            "mycrate",
            "crate::Foo::m",
            &mk("m", Some("mod FooBar"))
        ));
        assert!(rust_spec_matches_selected("mycrate", "crate::Foo::m", &mk("m", Some("impl Foo"))));
        assert!(rust_spec_matches_selected("mycrate", "crate::foo::m", &mk("m", Some("mod foo"))));
        // Crate-root item in `src/lib.rs` must NOT match `submod::m`, and MUST
        // match `m`, `crate::m`, and normalized `<crate_ident>::m`.
        assert!(rust_spec_matches_selected("my-crate", "m", &mk("m", None)));
        assert!(rust_spec_matches_selected("my-crate", "crate::m", &mk("m", None)));
        assert!(rust_spec_matches_selected("my-crate", "my_crate::m", &mk("m", None)));
        assert!(!rust_spec_matches_selected("my-crate", "submod::m", &mk("m", None)));
        // Top-level function in `src/foo.rs` must NOT match `bar::foo::m` (a
        // different parent module, not the crate name), `b::new`, or
        // `mycrate::b::new`, and MUST match `foo::m`, `crate::foo::m`, and
        // `mycrate::foo::m`.
        let mut from_foo = mk("m", None);
        from_foo.source_path = "src/foo.rs".into();
        assert!(rust_spec_matches_selected("mycrate", "foo::m", &from_foo));
        assert!(rust_spec_matches_selected("mycrate", "crate::foo::m", &from_foo));
        assert!(rust_spec_matches_selected("mycrate", "mycrate::foo::m", &from_foo));
        assert!(!rust_spec_matches_selected("mycrate", "bar::foo::m", &from_foo));
        assert!(!rust_spec_matches_selected("mycrate", "bar::m", &from_foo));
        assert!(!rust_spec_matches_selected("mycrate", "mycrate::bar::m", &from_foo));
        assert!(!rust_spec_matches_selected("mycrate", "m", &from_foo));
    }

    #[test]
    fn rejects_trivial_post_return_strings() {
        assert!(!is_nontrivial_post_return(""));
        assert!(!is_nontrivial_post_return("True"));
        assert!(!is_nontrivial_post_return("(True)"));
        assert!(!is_nontrivial_post_return("fun _ _ _ => True"));
        assert!(is_nontrivial_post_return("ret.0.len() == mid"));
    }
}
