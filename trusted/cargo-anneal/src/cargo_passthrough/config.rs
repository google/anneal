// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fail-closed `anneal.toml` manifest parser and verification unit resolver.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};

use serde::Deserialize;

use super::{
    joiner::{BuildScriptPolicy, JoinedTarget, validate_joined_target},
    normalize_crate_name,
};
use crate::{
    core::{Failure, is_clean_relative_path, is_lean_ident, sha256_bytes},
    sys_util::SafeFs,
};

const MAX_MANIFEST_BYTES: u64 = 4 * 1024 * 1024;
const MAX_REQUEST_BYTES: u64 = 16 * 1024 * 1024;

/// Parsed top-level `anneal.toml` verification manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AnnealManifest {
    pub schema_version: u32,
    pub capture_profile: CaptureProfileConfig,
    pub build_scripts: BuildScriptPolicy,
    pub units: Vec<UnitConfig>,
}

/// Optional pinned capture-profile alignment checks from `[capture_profile]`.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CaptureProfileConfig {
    pub rustc_channel: Option<String>,
    pub overflow_checks: Option<bool>,
    pub panic: Option<String>,
}

/// One verification unit declared under `[[unit]]` or `[unit.<name>]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitConfig {
    pub name: String,
    pub crate_name: String,
    pub target_kind: Option<String>,
    pub request: Option<PathBuf>,
    pub spec_decl: Option<String>,
    pub theorem: Option<String>,
    pub spec_files: BTreeMap<String, PathBuf>,
    pub proof_files: BTreeMap<String, PathBuf>,
    pub spec_closure: Option<PathBuf>,
    pub roots: Vec<String>,
    pub instantiate: Vec<serde_json::Value>,
    pub exclude_trait: Vec<String>,
    pub allow_unstable_features: Vec<String>,
    pub record_env_keys: Vec<String>,
}

/// Resolved request payload ready for `verify` + cache-key hashing.
#[derive(Debug, Clone)]
pub struct ResolvedUnit {
    pub name: String,
    pub base_dir: PathBuf,
    pub request_json: serde_json::Value,
    pub allow_unstable_features: Vec<String>,
    pub joined: JoinedTarget,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum TomlVal {
    Str(String),
    Bool(bool),
    Int(i64),
    Array(Vec<TomlVal>),
}

type TomlTable = BTreeMap<String, TomlVal>;

/// Parse an `anneal.toml` string with fail-closed key and schema checks.
pub fn parse_anneal_toml(text: &str) -> Result<AnnealManifest, Failure> {
    let mut root = TomlTable::new();
    let mut capture_profile = TomlTable::new();
    let mut build_scripts = TomlTable::new();
    let mut units_list: Vec<TomlTable> = Vec::new();
    let mut named_units: BTreeMap<String, TomlTable> = BTreeMap::new();

    #[derive(Clone, PartialEq, Eq)]
    enum Section {
        Root,
        CaptureProfile,
        BuildScripts,
        UnitArray(usize),
        NamedUnit(String),
    }

    let mut cur = Section::Root;
    let lines: Vec<&str> = text.lines().collect();
    let mut idx = 0usize;
    while idx < lines.len() {
        let stripped = strip_toml_comment(lines[idx]).trim();
        idx += 1;
        if stripped.is_empty() {
            continue;
        }
        if stripped.starts_with("[[") && stripped.ends_with("]]") {
            let sec = stripped[2..stripped.len() - 2].trim();
            if sec != "unit" {
                return Err(Failure::operational(
                    "config",
                    format!("unsupported array table `[[{sec}]]` in `anneal.toml`"),
                ));
            }
            units_list.push(TomlTable::new());
            cur = Section::UnitArray(units_list.len() - 1);
            continue;
        }
        if stripped.starts_with('[') && stripped.ends_with(']') {
            let sec = stripped[1..stripped.len() - 1].trim();
            cur = match sec {
                "capture_profile" => Section::CaptureProfile,
                "build_scripts" => Section::BuildScripts,
                _ => {
                    if let Some(unit_name) = sec.strip_prefix("unit.")
                        && !unit_name.is_empty()
                        && !unit_name.contains('.')
                    {
                        let clean = unit_name.trim_matches('"').trim_matches('\'').to_owned();
                        if named_units.contains_key(&clean) {
                            return Err(Failure::operational(
                                "config",
                                format!("duplicate `[unit.{clean}]` section in `anneal.toml`"),
                            ));
                        }
                        named_units.insert(clean.clone(), TomlTable::new());
                        Section::NamedUnit(clean)
                    } else {
                        return Err(Failure::operational(
                            "config",
                            format!("unsupported section `[{sec}]` in `anneal.toml`"),
                        ));
                    }
                }
            };
            continue;
        }

        let Some((raw_k, raw_v_start)) = stripped.split_once('=') else {
            return Err(Failure::operational(
                "config",
                format!("malformed `anneal.toml` line: `{stripped}`"),
            ));
        };
        let key = raw_k.trim();
        if key.is_empty() {
            return Err(Failure::operational("config", "empty key in `anneal.toml`"));
        }

        let mut combined = raw_v_start.trim().to_owned();
        while needs_array_continuation(&combined) && idx < lines.len() {
            let next_part = strip_toml_comment(lines[idx]).trim();
            idx += 1;
            if !next_part.is_empty() {
                combined.push(' ');
                combined.push_str(next_part);
            }
        }
        let val = parse_toml_val(combined.trim())?;
        let tbl = match &cur {
            Section::Root => &mut root,
            Section::CaptureProfile => &mut capture_profile,
            Section::BuildScripts => &mut build_scripts,
            Section::UnitArray(i) => &mut units_list[*i],
            Section::NamedUnit(name) => {
                named_units.get_mut(name).expect("inserted when entering section")
            }
        };
        if tbl.insert(key.to_owned(), val).is_some() {
            return Err(Failure::operational(
                "config",
                format!("duplicate key `{key}` in `anneal.toml`"),
            ));
        }
    }

    reject_unknown_keys(&root, &["schema_version"], "root")?;
    let schema_version = match root.get("schema_version") {
        Some(TomlVal::Int(1)) => 1,
        Some(other) => {
            return Err(Failure::operational(
                "config",
                format!("unsupported `schema_version`: {other:?}; expected `1`"),
            ));
        }
        None => {
            return Err(Failure::operational(
                "config",
                "`anneal.toml` must declare `schema_version = 1`",
            ));
        }
    };

    reject_unknown_keys(
        &capture_profile,
        &["rustc_channel", "overflow_checks", "panic"],
        "[capture_profile]",
    )?;
    let profile = CaptureProfileConfig {
        rustc_channel: opt_str(&capture_profile, "rustc_channel", "[capture_profile]")?,
        overflow_checks: opt_bool(&capture_profile, "overflow_checks", "[capture_profile]")?,
        panic: opt_str(&capture_profile, "panic", "[capture_profile]")?,
    };
    if let Some(p) = profile.panic.as_deref()
        && !matches!(p, "unwind" | "abort")
    {
        return Err(Failure::operational(
            "config",
            format!("invalid `[capture_profile]` panic `{p}`; expected `unwind` or `abort`"),
        ));
    }

    reject_unknown_keys(&build_scripts, &["policy"], "[build_scripts]")?;
    let bs_policy = match opt_str(&build_scripts, "policy", "[build_scripts]")?.as_deref() {
        None | Some("deny") => BuildScriptPolicy::Deny,
        Some("allow") => BuildScriptPolicy::AllowSafeMetadata,
        Some(other) => {
            return Err(Failure::operational(
                "config",
                format!("invalid `[build_scripts]` policy `{other}`; expected `deny` or `allow`"),
            ));
        }
    };

    let mut units = Vec::with_capacity(units_list.len() + named_units.len());
    let mut seen_names = BTreeSet::new();
    for (idx, tbl) in units_list.into_iter().enumerate() {
        let u = parse_unit_table(None, idx, &tbl)?;
        if !seen_names.insert(u.name.clone()) {
            return Err(Failure::operational("config", format!("duplicate unit `{}`", u.name)));
        }
        units.push(u);
    }
    for (name, tbl) in named_units {
        let u = parse_unit_table(Some(name), units.len(), &tbl)?;
        if !seen_names.insert(u.name.clone()) {
            return Err(Failure::operational("config", format!("duplicate unit `{}`", u.name)));
        }
        units.push(u);
    }
    if units.is_empty() {
        return Err(Failure::operational(
            "config",
            "`anneal.toml` must define at least one `[[unit]]` or `[unit.<name>]`",
        ));
    }

    Ok(AnnealManifest { schema_version, capture_profile: profile, build_scripts: bs_policy, units })
}

fn parse_unit_table(
    section_name: Option<String>,
    index: usize,
    tbl: &TomlTable,
) -> Result<UnitConfig, Failure> {
    reject_unknown_keys(
        tbl,
        &[
            "name",
            "crate_name",
            "target_kind",
            "request",
            "spec_decl",
            "theorem",
            "spec_files",
            "proof_files",
            "spec_closure",
            "roots",
            "instantiate",
            "exclude_trait",
            "allow_unstable_features",
            "record_env_keys",
        ],
        "unit",
    )?;
    let explicit_name = opt_str(tbl, "name", "unit")?;
    let name = match (section_name, explicit_name) {
        (Some(sec), Some(exp)) if sec != exp => {
            return Err(Failure::operational(
                "config",
                format!("unit `[unit.{sec}]` conflicts with `name = \"{exp}\"`"),
            ));
        }
        (Some(sec), _) => sec,
        (None, Some(exp)) => exp,
        (None, None) => format!("unit_{index}"),
    };
    let crate_name = opt_str(tbl, "crate_name", &name)?.ok_or_else(|| {
        Failure::operational("config", format!("unit `{name}` missing crate_name"))
    })?;
    if crate_name.is_empty() {
        return Err(Failure::operational(
            "config",
            format!("unit `{name}` has empty `crate_name`"),
        ));
    }
    let request = opt_clean_rel_path(tbl, "request", &name)?;
    let spec_closure = opt_clean_rel_path(tbl, "spec_closure", &name)?;
    let spec_files = parse_mod_file_list(tbl, "spec_files", &name)?;
    let proof_files = parse_mod_file_list(tbl, "proof_files", &name)?;
    if request.is_none() && (spec_files.is_empty() || proof_files.is_empty()) {
        return Err(Failure::operational(
            "config",
            format!("unit `{name}` requires `request` or both `spec_files` and `proof_files`"),
        ));
    }
    let instantiate = opt_str_list(tbl, "instantiate", &name)?
        .into_iter()
        .map(|raw| {
            serde_json::from_str(&raw).map_err(|e| {
                Failure::operational(
                    "config",
                    format!("unit `{name}` invalid `instantiate` JSON `{raw}`: {e}"),
                )
            })
        })
        .collect::<Result<Vec<_>, _>>()?;

    Ok(UnitConfig {
        name: name.clone(),
        crate_name,
        target_kind: opt_str(tbl, "target_kind", &name)?,
        request,
        spec_decl: opt_str(tbl, "spec_decl", &name)?,
        theorem: opt_str(tbl, "theorem", &name)?,
        spec_files,
        proof_files,
        spec_closure,
        roots: opt_str_list(tbl, "roots", &name)?,
        instantiate,
        exclude_trait: opt_str_list(tbl, "exclude_trait", &name)?,
        allow_unstable_features: opt_str_list(tbl, "allow_unstable_features", &name)?,
        record_env_keys: opt_str_list(tbl, "record_env_keys", &name)?,
    })
}

/// Discover and parse `anneal.toml` if configured or next to `Cargo.toml`.
pub fn load_anneal_manifest(
    explicit_path: Option<&Path>,
    manifest_dir: &Path,
) -> Result<Option<(PathBuf, AnnealManifest, String)>, Failure> {
    let path = match explicit_path {
        Some(p) => p.to_path_buf(),
        None => {
            let candidate = manifest_dir.join("anneal.toml");
            if fs::symlink_metadata(&candidate).is_err() {
                return Ok(None);
            }
            candidate
        }
    };
    let text = SafeFs::read_regular_string_capped(&path, MAX_MANIFEST_BYTES, "config")?;
    let sha = sha256_bytes(text.as_bytes());
    let manifest = parse_anneal_toml(&text)?;
    let canon = fs::canonicalize(&path).unwrap_or(path);
    Ok(Some((canon, manifest, sha)))
}

/// Resolve verified units from joined Cargo targets and manifest or overrides.
pub fn resolve_verification_units(
    joined_targets: &[JoinedTarget],
    manifest_info: Option<&(PathBuf, AnnealManifest, String)>,
    explicit_request: Option<&Path>,
    explicit_proof_dir: Option<&Path>,
    cli_allow_build_script: bool,
    rustc_channel_observed: Option<&str>,
) -> Result<Vec<ResolvedUnit>, Failure> {
    let policy = match (cli_allow_build_script, manifest_info) {
        (true, _) => BuildScriptPolicy::AllowSafeMetadata,
        (false, Some((_, m, _))) => m.build_scripts,
        (false, None) => BuildScriptPolicy::Deny,
    };
    if let Some((_, m, _)) = manifest_info {
        check_capture_profile(&m.capture_profile, joined_targets, rustc_channel_observed)?;
    }

    for target in joined_targets {
        validate_joined_target(target, policy)
            .map_err(|e| Failure::operational("cargo", e.to_string()))?;
    }

    if let Some((manifest_path, manifest, _)) = manifest_info {
        let base_dir = manifest_path.parent().unwrap_or_else(|| Path::new("."));
        let mut resolved = Vec::with_capacity(manifest.units.len());
        for unit in &manifest.units {
            let target = match_unit_target(unit, joined_targets)?;
            let res = if let Some(req_rel) = &unit.request {
                build_unit_from_request(
                    &unit.name,
                    &base_dir.join(req_rel),
                    target,
                    unit.allow_unstable_features.clone(),
                )?
            } else {
                build_inline_unit(base_dir, unit, target)?
            };
            resolved.push(res);
        }
        return Ok(resolved);
    }

    let primary = pick_primary_target(joined_targets)?;
    if let Some(req_path) = explicit_request {
        let unit = build_unit_from_request("default", req_path, primary, Vec::new())?;
        return Ok(vec![unit]);
    }
    if let Some(proof_dir) = explicit_proof_dir {
        let unit = build_unit_from_proof_dir("default", proof_dir, primary)?;
        return Ok(vec![unit]);
    }

    Err(Failure::operational(
        "config",
        "no `anneal.toml` found; create `anneal.toml` or pass `--request` or `--proof-dir`",
    ))
}

fn check_capture_profile(
    profile: &CaptureProfileConfig,
    targets: &[JoinedTarget],
    observed_rustc: Option<&str>,
) -> Result<(), Failure> {
    if let Some(expected_chan) = profile.rustc_channel.as_deref() {
        let observed = observed_rustc.unwrap_or("<unknown>");
        if !observed.contains(expected_chan) {
            return Err(Failure::operational(
                "config",
                format!(
                    "`[capture_profile]` requires rustc `{expected_chan}`, observed `{observed}`"
                ),
            ));
        }
    }
    for t in targets {
        if t.invocation.is_test {
            continue;
        }
        if let Some(expected_ovf) = profile.overflow_checks {
            let actual = t.invocation.overflow_checks.unwrap_or(t.artifact.profile.overflow_checks);
            if actual != expected_ovf {
                return Err(Failure::operational(
                    "config",
                    format!(
                        "`[capture_profile]` requires `overflow_checks = {expected_ovf}`, \
                         Cargo built `{}` with `{actual}`",
                        t.artifact.target.name
                    ),
                ));
            }
        }
        if let Some(expected_panic) = profile.panic.as_deref() {
            let actual = t.invocation.panic.as_deref().unwrap_or("unwind");
            if actual != expected_panic {
                return Err(Failure::operational(
                    "config",
                    format!(
                        "`[capture_profile]` requires `panic = \"{expected_panic}\"`, \
                         Cargo built `{}` with `{actual}`",
                        t.artifact.target.name
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn match_unit_target<'a>(
    unit: &UnitConfig,
    targets: &'a [JoinedTarget],
) -> Result<&'a JoinedTarget, Failure> {
    let want = normalize_crate_name(&unit.crate_name);
    let matches: Vec<&JoinedTarget> = targets
        .iter()
        .filter(|t| {
            if t.invocation.crate_name != want {
                return false;
            }
            match unit.target_kind.as_deref() {
                Some(kind) => t.artifact.target.kind.iter().any(|k| k == kind),
                None => !t.invocation.is_test,
            }
        })
        .collect();
    match matches.len() {
        1 => Ok(matches[0]),
        0 => Err(Failure::operational(
            "config",
            format!(
                "unit `{}` targets crate `{}` which was not built in this Cargo invocation",
                unit.name, unit.crate_name
            ),
        )),
        n => Err(Failure::operational(
            "config",
            format!(
                "unit `{}` matched {n} artifacts for `{}`; set `target_kind` explicitly",
                unit.name, unit.crate_name
            ),
        )),
    }
}

fn pick_primary_target(targets: &[JoinedTarget]) -> Result<&JoinedTarget, Failure> {
    let non_test: Vec<&JoinedTarget> = targets
        .iter()
        .filter(|t| {
            !t.invocation.is_test && t.artifact.target.kind.iter().any(|k| k == "lib" || k == "bin")
        })
        .collect();
    match non_test.len() {
        1 => Ok(non_test[0]),
        0 => Err(Failure::operational(
            "cargo",
            "Cargo build produced no verifiable `lib` or `bin` target",
        )),
        n => Err(Failure::operational(
            "cargo",
            format!(
                "Cargo build produced {n} verifiable targets; declare units in `anneal.toml` or filter with `-p`"
            ),
        )),
    }
}

#[derive(Deserialize)]
struct RawRequestOverlay {
    schema_version: u32,
    scope: serde_json::Value,
    proof: serde_json::Value,
}

fn build_unit_from_request(
    unit_name: &str,
    request_path: &Path,
    joined: &JoinedTarget,
    allow_unstable_features: Vec<String>,
) -> Result<ResolvedUnit, Failure> {
    let canon_req = fs::canonicalize(request_path).map_err(|e| {
        Failure::operational("config", format!("cannot resolve {}: {e}", request_path.display()))
    })?;
    let raw_str = SafeFs::read_regular_string_capped(&canon_req, MAX_REQUEST_BYTES, "config")?;
    let overlay: RawRequestOverlay = serde_json::from_str(&raw_str).map_err(|e| {
        Failure::operational("config", format!("invalid {}: {e}", canon_req.display()))
    })?;
    if overlay.schema_version != 1 {
        return Err(Failure::operational(
            "config",
            format!(
                "unsupported schema_version {} in {}",
                overlay.schema_version,
                canon_req.display()
            ),
        ));
    }
    let req_dir = canon_req.parent().unwrap_or_else(|| Path::new(".")).to_path_buf();
    let compilation = build_compilation_from_joined(joined)?;
    let request_json = serde_json::json!({
        "schema_version": 1,
        "compilation": compilation,
        "scope": overlay.scope,
        "proof": overlay.proof,
    });
    Ok(ResolvedUnit {
        name: unit_name.to_owned(),
        base_dir: req_dir,
        request_json,
        allow_unstable_features,
        joined: joined.clone(),
    })
}

fn build_inline_unit(
    base_dir: &Path,
    unit: &UnitConfig,
    joined: &JoinedTarget,
) -> Result<ResolvedUnit, Failure> {
    let compilation = build_compilation_from_joined(joined)?;
    let mut sources = Vec::new();
    for (module, path) in &unit.spec_files {
        sources
            .push(serde_json::json!({ "module": module, "path": path, "role": "specification" }));
    }
    for (module, path) in &unit.proof_files {
        sources.push(serde_json::json!({ "module": module, "path": path, "role": "proof" }));
    }
    let scope = if unit.roots.is_empty() && unit.instantiate.is_empty() {
        serde_json::json!({
            "kind": "crate",
            "excluded_traits": unit.exclude_trait,
        })
    } else {
        serde_json::json!({
            "kind": "selected_unit",
            "roots": unit.roots,
            "instantiations": unit.instantiate,
        })
    };
    let mut proof = serde_json::json!({
        "source_root": ".",
        "specification": unit.spec_decl.as_deref().unwrap_or("Spec.specs"),
        "theorem": unit.theorem.as_deref().unwrap_or("Proof.verify"),
        "sources": sources,
    });
    if let Some(sc) = &unit.spec_closure {
        proof["spec_closure"] = serde_json::json!(sc);
    }
    let request_json = serde_json::json!({
        "schema_version": 1,
        "compilation": compilation,
        "scope": scope,
        "proof": proof,
    });
    Ok(ResolvedUnit {
        name: unit.name.clone(),
        base_dir: base_dir.to_path_buf(),
        request_json,
        allow_unstable_features: unit.allow_unstable_features.clone(),
        joined: joined.clone(),
    })
}

fn build_unit_from_proof_dir(
    unit_name: &str,
    proof_dir: &Path,
    joined: &JoinedTarget,
) -> Result<ResolvedUnit, Failure> {
    let canon_proof = fs::canonicalize(proof_dir).map_err(|e| {
        Failure::operational("proof", format!("cannot resolve {}: {e}", proof_dir.display()))
    })?;
    let mut sources = Vec::new();
    for entry in walkdir::WalkDir::new(&canon_proof)
        .follow_links(false)
        .into_iter()
        .filter_entry(|e| e.depth() == 0 || !e.file_name().to_string_lossy().starts_with('.'))
    {
        let entry = entry.map_err(|e| Failure::operational("proof", e.to_string()))?;
        if entry.file_type().is_symlink() {
            return Err(Failure::operational(
                "proof",
                format!("symlink inside proof dir is disallowed: {}", entry.path().display()),
            ));
        }
        if entry.file_type().is_file() && entry.path().extension().is_some_and(|e| e == "lean") {
            let rel = entry.path().strip_prefix(&canon_proof).unwrap();
            let module =
                rel.with_extension("").to_string_lossy().replace(std::path::MAIN_SEPARATOR, ".");
            let role = if module == "Spec" { "specification" } else { "proof" };
            sources.push(serde_json::json!({ "module": module, "path": rel, "role": role }));
        }
    }
    sources.sort_by(|a, b| a["module"].as_str().cmp(&b["module"].as_str()));
    let compilation = build_compilation_from_joined(joined)?;
    let request_json = serde_json::json!({
        "schema_version": 1,
        "compilation": compilation,
        "scope": { "kind": "crate", "excluded_traits": [] },
        "proof": {
            "source_root": ".",
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": sources,
        }
    });
    Ok(ResolvedUnit {
        name: unit_name.to_owned(),
        base_dir: canon_proof,
        request_json,
        allow_unstable_features: Vec::new(),
        joined: joined.clone(),
    })
}

fn build_compilation_from_joined(joined: &JoinedTarget) -> Result<serde_json::Value, Failure> {
    let manifest_dir =
        joined.artifact.manifest_path.parent().ok_or_else(|| {
            Failure::operational("cargo", "missing Cargo manifest parent directory")
        })?;
    let source_root = fs::canonicalize(manifest_dir).map_err(|e| {
        Failure::operational("cargo", format!("cannot resolve {}: {e}", manifest_dir.display()))
    })?;
    let src_abs = fs::canonicalize(&joined.artifact.target.src_path)
        .unwrap_or_else(|_| joined.artifact.target.src_path.clone());
    let crate_root = src_abs
        .strip_prefix(&source_root)
        .map_err(|_| Failure::operational("cargo", "crate entrypoint escapes package source root"))?
        .to_path_buf();

    let source_files = collect_clean_rust_sources(&source_root, &crate_root)?;
    let inv = &joined.invocation;
    let crate_type = if inv.crate_types.iter().any(|t| t == "bin") { "bin" } else { "lib" };
    let edition = inv.edition.as_deref().unwrap_or(&joined.artifact.target.edition);
    let target = inv.target.as_deref().unwrap_or("x86_64-unknown-linux-gnu");
    let panic = inv.panic.as_deref().unwrap_or("unwind");
    let overflow_checks = inv.overflow_checks.unwrap_or(joined.artifact.profile.overflow_checks);

    let mut cfg: BTreeSet<String> = inv.cfgs.iter().cloned().collect();
    if let Some(bs) = &joined.build_script {
        cfg.extend(bs.cfgs.iter().cloned());
    }
    let mut env = inv.cargo_env.clone();
    if let Some(bs) = &joined.build_script {
        for (k, v) in &bs.env {
            env.insert(k.clone(), v.clone());
        }
    }
    for (k, v) in &inv.env_set {
        env.insert(k.clone(), v.clone());
    }

    Ok(serde_json::json!({
        "source_root": source_root,
        "crate_root": crate_root,
        "crate_name": inv.crate_name,
        "crate_type": crate_type,
        "panic": panic,
        "overflow_checks": overflow_checks,
        "edition": edition,
        "target": target,
        "cfg": cfg.into_iter().collect::<Vec<_>>(),
        "env": env,
        "source_files": source_files,
    }))
}

fn collect_clean_rust_sources(
    source_root: &Path,
    crate_root: &Path,
) -> Result<Vec<PathBuf>, Failure> {
    let mut files = Vec::new();
    for entry in
        walkdir::WalkDir::new(source_root).follow_links(false).into_iter().filter_entry(|e| {
            if e.depth() == 0 {
                return true;
            }
            let name = e.file_name().to_string_lossy();
            if name.starts_with('.') || name == "target" || name == "vendor" {
                return false;
            }
            if e.depth() == 1
                && !e.file_type().is_file()
                && matches!(name.as_ref(), "tests" | "benches" | "examples" | "proofs")
                && !crate_root.starts_with(name.as_ref())
            {
                return false;
            }
            if e.depth() >= 1 && e.file_type().is_dir() && e.path().join("Cargo.toml").exists() {
                return false;
            }
            true
        })
    {
        let entry = entry.map_err(|e| Failure::operational("cargo", e.to_string()))?;
        if entry.file_type().is_symlink() && entry.path().extension().is_some_and(|e| e == "rs") {
            return Err(Failure::operational(
                "inputs",
                format!("symlinked Rust source is unsupported: {}", entry.path().display()),
            ));
        }
        if entry.file_type().is_file() && entry.path().extension().is_some_and(|e| e == "rs") {
            let rel = entry.path().strip_prefix(source_root).unwrap().to_path_buf();
            if rel.components().all(|c| matches!(c, Component::Normal(_))) {
                files.push(rel);
            }
        }
    }
    files.sort();
    Ok(files)
}

// --- Compact Fail-Closed TOML Helpers ---

fn strip_toml_comment(line: &str) -> &str {
    let mut in_dq = false;
    let mut in_sq = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        match ch {
            '\\' if in_dq => escaped = true,
            '"' if !in_sq => in_dq = !in_dq,
            '\'' if !in_dq => in_sq = !in_sq,
            '#' if !in_dq && !in_sq => return &line[..idx],
            _ => {}
        }
    }
    line
}

fn needs_array_continuation(val: &str) -> bool {
    if !val.starts_with('[') {
        return false;
    }
    let mut depth = 0i32;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    for ch in val.chars() {
        if esc {
            esc = false;
            continue;
        }
        match ch {
            '\\' if in_dq => esc = true,
            '"' if !in_sq => in_dq = !in_dq,
            '\'' if !in_dq => in_sq = !in_sq,
            '[' if !in_dq && !in_sq => depth += 1,
            ']' if !in_dq && !in_sq => depth -= 1,
            _ => {}
        }
    }
    depth > 0
}

fn parse_toml_val(raw: &str) -> Result<TomlVal, Failure> {
    if raw == "true" {
        return Ok(TomlVal::Bool(true));
    }
    if raw == "false" {
        return Ok(TomlVal::Bool(false));
    }
    if (raw.starts_with('"') && raw.ends_with('"') && raw.len() >= 2)
        || (raw.starts_with('\'') && raw.ends_with('\'') && raw.len() >= 2)
    {
        return Ok(TomlVal::Str(raw[1..raw.len() - 1].replace("\\\"", "\"")));
    }
    if raw.starts_with('[') && raw.ends_with(']') {
        let inner = raw[1..raw.len() - 1].trim();
        if inner.is_empty() {
            return Ok(TomlVal::Array(Vec::new()));
        }
        let parts = split_toml_array(inner)?;
        let vals =
            parts.into_iter().map(|p| parse_toml_val(p.trim())).collect::<Result<Vec<_>, _>>()?;
        return Ok(TomlVal::Array(vals));
    }
    if let Ok(n) = raw.parse::<i64>() {
        return Ok(TomlVal::Int(n));
    }
    Err(Failure::operational("config", format!("invalid `anneal.toml` value `{raw}`")))
}

fn split_toml_array(inner: &str) -> Result<Vec<String>, Failure> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut depth = 0i32;
    let mut in_dq = false;
    let mut in_sq = false;
    let mut esc = false;
    for ch in inner.chars() {
        if esc {
            cur.push(ch);
            esc = false;
            continue;
        }
        match ch {
            '\\' if in_dq => {
                cur.push(ch);
                esc = true;
            }
            '"' if !in_sq => {
                in_dq = !in_dq;
                cur.push(ch);
            }
            '\'' if !in_dq => {
                in_sq = !in_sq;
                cur.push(ch);
            }
            '[' if !in_dq && !in_sq => {
                depth += 1;
                cur.push(ch);
            }
            ']' if !in_dq && !in_sq => {
                depth -= 1;
                cur.push(ch);
            }
            ',' if !in_dq && !in_sq && depth == 0 => {
                if !cur.trim().is_empty() {
                    out.push(std::mem::take(&mut cur));
                }
            }
            _ => cur.push(ch),
        }
    }
    if depth != 0 || in_dq || in_sq {
        return Err(Failure::operational("config", "unclosed string or array in `anneal.toml`"));
    }
    if !cur.trim().is_empty() {
        out.push(cur);
    }
    Ok(out)
}

fn reject_unknown_keys(tbl: &TomlTable, allowed: &[&str], scope: &str) -> Result<(), Failure> {
    for k in tbl.keys() {
        if !allowed.contains(&k.as_str()) {
            return Err(Failure::operational(
                "config",
                format!("unknown key `{k}` in {scope} section of `anneal.toml`"),
            ));
        }
    }
    Ok(())
}

fn opt_str(tbl: &TomlTable, key: &str, scope: &str) -> Result<Option<String>, Failure> {
    match tbl.get(key) {
        None => Ok(None),
        Some(TomlVal::Str(s)) => Ok(Some(s.clone())),
        Some(_) => {
            Err(Failure::operational("config", format!("`{key}` in {scope} must be a string")))
        }
    }
}

fn opt_bool(tbl: &TomlTable, key: &str, scope: &str) -> Result<Option<bool>, Failure> {
    match tbl.get(key) {
        None => Ok(None),
        Some(TomlVal::Bool(b)) => Ok(Some(*b)),
        Some(_) => {
            Err(Failure::operational("config", format!("`{key}` in {scope} must be a bool")))
        }
    }
}

fn opt_str_list(tbl: &TomlTable, key: &str, scope: &str) -> Result<Vec<String>, Failure> {
    match tbl.get(key) {
        None => Ok(Vec::new()),
        Some(TomlVal::Array(items)) => items
            .iter()
            .map(|v| match v {
                TomlVal::Str(s) => Ok(s.clone()),
                _ => Err(Failure::operational(
                    "config",
                    format!("`{key}` in {scope} must contain only strings"),
                )),
            })
            .collect(),
        Some(_) => {
            Err(Failure::operational("config", format!("`{key}` in {scope} must be an array")))
        }
    }
}

fn opt_clean_rel_path(tbl: &TomlTable, key: &str, scope: &str) -> Result<Option<PathBuf>, Failure> {
    let Some(raw) = opt_str(tbl, key, scope)? else {
        return Ok(None);
    };
    if !is_clean_relative_path(&raw) {
        return Err(Failure::operational(
            "config",
            format!("`{key}` in `{scope}` must be a clean relative path: `{raw}`"),
        ));
    }
    Ok(Some(PathBuf::from(raw)))
}

fn parse_mod_file_list(
    tbl: &TomlTable,
    key: &str,
    scope: &str,
) -> Result<BTreeMap<String, PathBuf>, Failure> {
    let mut out = BTreeMap::new();
    for item in opt_str_list(tbl, key, scope)? {
        let Some((module, path)) = item.split_once('=') else {
            return Err(Failure::operational(
                "config",
                format!("`{key}` in `{scope}` expected `MOD=PATH`, got `{item}`"),
            ));
        };
        if !module.split('.').all(is_lean_ident) || !is_clean_relative_path(path) {
            return Err(Failure::operational(
                "config",
                format!("invalid `{key}` entry `{item}` in `{scope}`"),
            ));
        }
        if out.insert(module.to_owned(), PathBuf::from(path)).is_some() {
            return Err(Failure::operational(
                "config",
                format!("duplicate Lean module `{module}` in `{scope}.{key}`"),
            ));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_manifest_with_profile_and_units() {
        let toml = r#"
schema_version = 1

[capture_profile]
rustc_channel = "1.100.0"
overflow_checks = true
panic = "unwind"

[build_scripts]
policy = "allow"

[unit.zc_ptr]
crate_name = "zerocopy"
request = "proofs/01_usize_pointer_metadata/request.json"
record_env_keys = ["__ZEROCOPY_LOCAL_DEV"]
"#;
        let m = parse_anneal_toml(toml).unwrap();
        assert_eq!(m.schema_version, 1);
        assert_eq!(m.build_scripts, BuildScriptPolicy::AllowSafeMetadata);
        assert_eq!(m.capture_profile.overflow_checks, Some(true));
        assert_eq!(m.units.len(), 1);
        assert_eq!(m.units[0].name, "zc_ptr");
        assert_eq!(m.units[0].record_env_keys, vec!["__ZEROCOPY_LOCAL_DEV"]);
    }

    #[test]
    fn rejects_unknown_keys_and_path_traversal() {
        assert!(
            parse_anneal_toml(
                "schema_version = 2\n[[unit]]\ncrate_name = \"x\"\nrequest = \"r.json\""
            )
            .is_err()
        );
        assert!(parse_anneal_toml("schema_version = 1\nbogus = true").is_err());
        assert!(
            parse_anneal_toml(
                "schema_version = 1\n[[unit]]\ncrate_name = \"x\"\nrequest = \"../escape.json\""
            )
            .is_err()
        );
    }
}
