// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Cargo JSON stream parser and strict artifact-to-invocation joiner.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};

use serde::Deserialize;

use super::{
    normalize_crate_name,
    recorder::{CargoRustcInvocation, RECORD_SCHEMA_ID, RECORD_SCHEMA_VERSION},
};
use crate::sys_util::SafeFs;

const MAX_RECORD_FILE_BYTES: u64 = 8 * 1024 * 1024;

/// Failure mode when joining Cargo JSON artifacts to recorded `rustc` runs.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum JoinError {
    MalformedStream { line: usize, detail: String },
    MalformedRecord { path: PathBuf, detail: String },
    MissingRecord { package_id: String, target_name: String, detail: String },
    AmbiguousRecord { package_id: String, target_name: String, count: usize },
    BlockedBuildScript { package_id: String, detail: String },
    BuildScriptMismatch { package_id: String, detail: String },
    UnsupportedTargetFlags { package_id: String, target_name: String, detail: String },
}

impl std::fmt::Display for JoinError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::MalformedStream { line, detail } => {
                write!(f, "malformed Cargo JSON line {line}: {detail}")
            }
            Self::MalformedRecord { path, detail } => {
                write!(f, "malformed invocation record {}: {detail}", path.display())
            }
            Self::MissingRecord { target_name, detail, .. } => {
                write!(
                    f,
                    "missing rustc invocation record for `{target_name}`: {detail}; \
                     run `cargo clean -p {target_name}` or pass `--refresh-cargo`"
                )
            }
            Self::AmbiguousRecord { package_id, target_name, count } => write!(
                f,
                "ambiguous invocation match ({count} records) for `{target_name}` in `{package_id}`"
            ),
            Self::BlockedBuildScript { package_id, detail } => {
                write!(f, "build script blocked for `{package_id}`: {detail}")
            }
            Self::BuildScriptMismatch { package_id, detail } => {
                write!(f, "build-script corroboration failed for `{package_id}`: {detail}")
            }
            Self::UnsupportedTargetFlags { target_name, detail, .. } => {
                write!(f, "unsupported compiler flags for `{target_name}`: {detail}")
            }
        }
    }
}

/// Build-script handling policy for Cargo passthrough runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum BuildScriptPolicy {
    /// Fail closed whenever a workspace package executes a build script.
    #[default]
    Deny,
    /// Permit build scripts only when they emit no `-l`/`-L` link directives
    /// and every emitted `--cfg`/env binding matches the recorded `rustc` call.
    AllowSafeMetadata,
}

/// Parsed `target` block inside Cargo's `compiler-artifact` message.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct CargoTarget {
    pub name: String,
    pub kind: Vec<String>,
    pub crate_types: Vec<String>,
    pub src_path: PathBuf,
    pub edition: String,
    #[serde(default)]
    pub test: bool,
}

/// Parsed `profile` block inside Cargo's `compiler-artifact` message.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct CargoProfile {
    pub opt_level: String,
    #[serde(default)]
    pub debug_assertions: bool,
    #[serde(default)]
    pub overflow_checks: bool,
    #[serde(default)]
    pub test: bool,
}

/// One `compiler-artifact` message emitted by Cargo.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct CargoArtifact {
    pub package_id: String,
    pub manifest_path: PathBuf,
    pub target: CargoTarget,
    pub profile: CargoProfile,
    #[serde(default)]
    pub features: Vec<String>,
    #[serde(default)]
    pub filenames: Vec<PathBuf>,
    pub executable: Option<PathBuf>,
    #[serde(default)]
    pub fresh: bool,
}

/// One `build-script-executed` message emitted by Cargo.
#[derive(Debug, Clone, PartialEq, Eq, Deserialize)]
pub struct BuildScriptExecuted {
    pub package_id: String,
    #[serde(default)]
    pub linked_libs: Vec<String>,
    #[serde(default)]
    pub linked_paths: Vec<String>,
    #[serde(default)]
    pub cfgs: Vec<String>,
    #[serde(default)]
    pub env: Vec<(String, String)>,
    pub out_dir: Option<PathBuf>,
}

/// Relevant structured messages parsed from Cargo `--message-format=json`.
#[derive(Debug, Clone, Default)]
pub struct CargoStream {
    pub artifacts: Vec<CargoArtifact>,
    pub build_scripts: BTreeMap<String, BuildScriptExecuted>,
    pub build_finished_success: Option<bool>,
}

/// One workspace Cargo artifact paired with its exact `rustc` record.
#[derive(Debug, Clone)]
pub struct JoinedTarget {
    pub artifact: CargoArtifact,
    pub invocation: CargoRustcInvocation,
    pub build_script: Option<BuildScriptExecuted>,
}

/// Parse NDJSON lines emitted by `cargo ... --message-format=json`.
pub fn parse_cargo_json_stream(bytes: &[u8]) -> Result<CargoStream, JoinError> {
    let text = std::str::from_utf8(bytes).map_err(|e| JoinError::MalformedStream {
        line: 1,
        detail: format!("stream is not UTF-8: {e}"),
    })?;
    let mut stream = CargoStream::default();
    for (idx, raw) in text.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        let val: serde_json::Value = serde_json::from_str(trimmed).map_err(|e| {
            JoinError::MalformedStream { line: line_no, detail: format!("invalid JSON: {e}") }
        })?;
        match val.get("reason").and_then(|v| v.as_str()) {
            Some("compiler-artifact") => {
                let art: CargoArtifact =
                    serde_json::from_value(val).map_err(|e| JoinError::MalformedStream {
                        line: line_no,
                        detail: format!("invalid compiler-artifact: {e}"),
                    })?;
                stream.artifacts.push(art);
            }
            Some("build-script-executed") => {
                let bs: BuildScriptExecuted =
                    serde_json::from_value(val).map_err(|e| JoinError::MalformedStream {
                        line: line_no,
                        detail: format!("invalid build-script-executed: {e}"),
                    })?;
                stream.build_scripts.insert(bs.package_id.clone(), bs);
            }
            Some("build-finished") => {
                stream.build_finished_success = val.get("success").and_then(|v| v.as_bool());
            }
            _ => {}
        }
    }
    Ok(stream)
}

/// Load all `anneal-cargo-invocation-v1` JSON records from `records/`.
pub fn load_invocation_records(record_dir: &Path) -> Result<Vec<CargoRustcInvocation>, JoinError> {
    let records_sub = record_dir.join("records");
    if !records_sub.exists() {
        return Ok(Vec::new());
    }
    let entries = fs::read_dir(&records_sub).map_err(|e| JoinError::MalformedRecord {
        path: records_sub.clone(),
        detail: format!("cannot read records directory: {e}"),
    })?;
    let mut paths = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|e| JoinError::MalformedRecord {
            path: records_sub.clone(),
            detail: format!("cannot list record entry: {e}"),
        })?;
        let p = entry.path();
        if p.extension().is_some_and(|ext| ext == "json") {
            paths.push(p);
        }
    }
    paths.sort();

    let mut out = Vec::with_capacity(paths.len());
    for path in paths {
        let json_str = SafeFs::read_regular_string_capped(&path, MAX_RECORD_FILE_BYTES, "cargo")
            .map_err(|e| JoinError::MalformedRecord { path: path.clone(), detail: e.message })?;
        let rec: CargoRustcInvocation =
            serde_json::from_str(&json_str).map_err(|e| JoinError::MalformedRecord {
                path: path.clone(),
                detail: format!("invalid record JSON: {e}"),
            })?;
        if rec.schema != RECORD_SCHEMA_ID || rec.schema_version != RECORD_SCHEMA_VERSION {
            return Err(JoinError::MalformedRecord {
                path,
                detail: format!(
                    "unsupported record schema `{}` v{}",
                    rec.schema, rec.schema_version
                ),
            });
        }
        out.push(rec);
    }
    Ok(out)
}

/// Join workspace `compiler-artifact` targets with recorded `rustc` calls.
///
/// Fails closed if any verifiable workspace target lacks an exact matching
/// record (such as when Cargo reused an unrecorded fingerprint cache) or
/// matches more than one distinct record.
pub fn join_artifacts_with_records(
    stream: &CargoStream,
    records: &[CargoRustcInvocation],
    workspace_package_ids: &BTreeSet<String>,
) -> Result<Vec<JoinedTarget>, JoinError> {
    let mut joined = Vec::new();
    for artifact in &stream.artifacts {
        if !workspace_package_ids.contains(&artifact.package_id) {
            continue;
        }
        if artifact.target.kind.iter().all(|k| k == "custom-build") {
            continue;
        }

        let candidates = matching_records_for_artifact(artifact, records);
        match candidates.len() {
            0 => {
                let reason = if artifact.fresh {
                    "Cargo marked target `fresh: true` without invoking rustc"
                } else {
                    "no matching rustc invocation was captured"
                };
                return Err(JoinError::MissingRecord {
                    package_id: artifact.package_id.clone(),
                    target_name: artifact.target.name.clone(),
                    detail: reason.to_owned(),
                });
            }
            1 => {
                let inv = candidates[0].clone();
                let bs = stream.build_scripts.get(&artifact.package_id).cloned();
                joined.push(JoinedTarget {
                    artifact: artifact.clone(),
                    invocation: inv,
                    build_script: bs,
                });
            }
            count => {
                return Err(JoinError::AmbiguousRecord {
                    package_id: artifact.package_id.clone(),
                    target_name: artifact.target.name.clone(),
                    count,
                });
            }
        }
    }
    Ok(joined)
}

fn matching_records_for_artifact<'a>(
    artifact: &CargoArtifact,
    records: &'a [CargoRustcInvocation],
) -> Vec<&'a CargoRustcInvocation> {
    let expected_crate = normalize_crate_name(&artifact.target.name);
    let art_src = normalize_path(&artifact.target.src_path);
    let mut exact = Vec::new();
    for rec in records {
        if rec.crate_name != expected_crate || rec.is_test != artifact.profile.test {
            continue;
        }
        let rec_src = resolve_record_src(rec);
        if rec_src != art_src {
            continue;
        }
        if let Some(extra) = rec.extra_filename.as_deref()
            && !extra.is_empty()
            && !artifact.filenames.is_empty()
            && !artifact
                .filenames
                .iter()
                .any(|f| f.file_name().and_then(|s| s.to_str()).is_some_and(|n| n.contains(extra)))
        {
            continue;
        }
        exact.push(rec);
    }
    exact
}

fn resolve_record_src(rec: &CargoRustcInvocation) -> PathBuf {
    let raw = if rec.crate_root.is_absolute() {
        rec.crate_root.clone()
    } else if let Some(cwd) = &rec.cwd {
        cwd.join(&rec.crate_root)
    } else {
        rec.crate_root.clone()
    };
    normalize_path(&raw)
}

fn normalize_path(path: &Path) -> PathBuf {
    if let Ok(canon) = fs::canonicalize(path) {
        return canon;
    }
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

/// Validate build-script output and recorded `rustc` flags for safety.
pub fn validate_joined_target(
    joined: &JoinedTarget,
    policy: BuildScriptPolicy,
) -> Result<(), JoinError> {
    let pkg_id = &joined.artifact.package_id;
    let target_name = &joined.artifact.target.name;
    let inv = &joined.invocation;

    if let Some(bs) = &joined.build_script {
        corroborate_build_script(pkg_id, inv, bs, policy)?;
    }

    if !inv.externs.is_empty() {
        let names: Vec<_> = inv.externs.iter().map(|e| e.name.as_str()).collect();
        return Err(JoinError::UnsupportedTargetFlags {
            package_id: pkg_id.clone(),
            target_name: target_name.clone(),
            detail: format!(
                "external dependencies (`--extern {}`) are not yet supported by rustc capture",
                names.join(", ")
            ),
        });
    }
    if !inv.link_libs.is_empty() {
        return Err(JoinError::UnsupportedTargetFlags {
            package_id: pkg_id.clone(),
            target_name: target_name.clone(),
            detail: format!(
                "native link flags (`-l {}`) are unsupported",
                inv.link_libs.join(", ")
            ),
        });
    }
    if !inv.unstable_flags.is_empty() {
        return Err(JoinError::UnsupportedTargetFlags {
            package_id: pkg_id.clone(),
            target_name: target_name.clone(),
            detail: format!(
                "unstable compiler flags (`-Z {}`) are unsupported",
                inv.unstable_flags.join(", ")
            ),
        });
    }
    Ok(())
}

fn corroborate_build_script(
    pkg_id: &str,
    inv: &CargoRustcInvocation,
    bs: &BuildScriptExecuted,
    policy: BuildScriptPolicy,
) -> Result<(), JoinError> {
    match policy {
        BuildScriptPolicy::Deny => {
            return Err(JoinError::BlockedBuildScript {
                package_id: pkg_id.to_owned(),
                detail: "allow `[build_scripts] policy = \"allow\"` in `anneal.toml` or pass \
                         explicit build-script opt-in"
                    .to_owned(),
            });
        }
        BuildScriptPolicy::AllowSafeMetadata => {}
    }

    if !bs.linked_libs.is_empty() || !bs.linked_paths.is_empty() {
        return Err(JoinError::BuildScriptMismatch {
            package_id: pkg_id.to_owned(),
            detail: format!(
                "build script emitted native link directives (linked_libs={:?}, linked_paths={:?})",
                bs.linked_libs, bs.linked_paths
            ),
        });
    }
    for cfg in &bs.cfgs {
        if !inv.cfgs.iter().any(|recorded| recorded == cfg) {
            return Err(JoinError::BuildScriptMismatch {
                package_id: pkg_id.to_owned(),
                detail: format!("build-script `--cfg {cfg}` missing from recorded rustc call"),
            });
        }
    }
    for (k, v) in &bs.env {
        let recorded = inv.env_set.get(k).or_else(|| inv.cargo_env.get(k));
        if let Some(actual) = recorded
            && actual != v
        {
            return Err(JoinError::BuildScriptMismatch {
                package_id: pkg_id.to_owned(),
                detail: format!(
                    "build-script env `{k}` (`{v}`) conflicts with recorded value (`{actual}`)"
                ),
            });
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cargo_passthrough::recorder::{ExternArg, RECORD_SCHEMA_ID, RECORD_SCHEMA_VERSION};

    fn sample_invocation(
        crate_name: &str,
        root: PathBuf,
        extra: Option<&str>,
    ) -> CargoRustcInvocation {
        CargoRustcInvocation {
            schema: RECORD_SCHEMA_ID.to_owned(),
            schema_version: RECORD_SCHEMA_VERSION,
            rustc_path: PathBuf::from("rustc"),
            cwd: None,
            crate_name: crate_name.to_owned(),
            crate_root: root,
            crate_types: vec!["lib".to_owned()],
            is_test: false,
            edition: Some("2021".to_owned()),
            target: Some("x86_64-unknown-linux-gnu".to_owned()),
            panic: None,
            overflow_checks: None,
            metadata_hash: None,
            extra_filename: extra.map(ToOwned::to_owned),
            out_dir: None,
            sysroot: None,
            emit: vec![],
            cfgs: vec!["no_zerocopy_allocator_api_1_100_0".to_owned()],
            check_cfgs: vec![],
            env_set: BTreeMap::new(),
            cargo_env: BTreeMap::new(),
            library_dirs: vec![],
            link_libs: vec![],
            externs: vec![],
            remap_path_prefixes: vec![],
            unstable_flags: vec![],
            codegen_flags: vec![],
            raw_args: vec![],
        }
    }

    #[test]
    fn joins_workspace_artifact_and_skips_custom_build() {
        let dir = tempfile::tempdir().unwrap();
        let src = dir.path().join("src_lib.rs");
        fs::write(&src, "").unwrap();
        let line_bs = r#"{"reason":"compiler-artifact","package_id":"pkg#1","manifest_path":"/m/Cargo.toml","target":{"name":"build-script-build","kind":["custom-build"],"crate_types":["bin"],"src_path":"/m/build.rs","edition":"2021"},"profile":{"opt_level":"0"}}"#;
        let line_lib = serde_json::json!({
            "reason": "compiler-artifact",
            "package_id": "pkg#1",
            "manifest_path": "/m/Cargo.toml",
            "target": {
                "name": "my-crate",
                "kind": ["lib"],
                "crate_types": ["lib"],
                "src_path": src,
                "edition": "2021",
                "test": false
            },
            "profile": {"opt_level": "0", "debug_assertions": true, "overflow_checks": true, "test": false},
            "filenames": ["/t/libmy_crate-abc123.rmeta"],
            "fresh": false
        });
        let raw = format!("{line_bs}\n{line_lib}\n");
        let stream = parse_cargo_json_stream(raw.as_bytes()).unwrap();
        let rec = sample_invocation("my_crate", src, Some("-abc123"));
        let ws = BTreeSet::from(["pkg#1".to_owned()]);

        let joined = join_artifacts_with_records(&stream, &[rec], &ws).unwrap();
        assert_eq!(joined.len(), 1);
        assert_eq!(joined[0].artifact.target.name, "my-crate");
    }

    #[test]
    fn fails_closed_on_fresh_missing_record() {
        let stream = parse_cargo_json_stream(
            br#"{"reason":"compiler-artifact","package_id":"pkg#1","manifest_path":"/m/Cargo.toml","target":{"name":"foo","kind":["lib"],"crate_types":["lib"],"src_path":"/m/src/lib.rs","edition":"2021"},"profile":{"opt_level":"0"},"filenames":["/t/libfoo.rmeta"],"fresh":true}"#,
        )
        .unwrap();
        let ws = BTreeSet::from(["pkg#1".to_owned()]);
        let err = join_artifacts_with_records(&stream, &[], &ws).unwrap_err();
        assert!(matches!(err, JoinError::MissingRecord { .. }));
        assert!(err.to_string().contains("--refresh-cargo"));
    }

    #[test]
    fn enforces_build_script_and_extern_boundaries() {
        let mut inv = sample_invocation("zc", PathBuf::from("/zc/src/lib.rs"), None);
        let art = CargoArtifact {
            package_id: "zc#0.8".to_owned(),
            manifest_path: PathBuf::from("/zc/Cargo.toml"),
            target: CargoTarget {
                name: "zc".to_owned(),
                kind: vec!["lib".to_owned()],
                crate_types: vec!["lib".to_owned()],
                src_path: PathBuf::from("/zc/src/lib.rs"),
                edition: "2021".to_owned(),
                test: false,
            },
            profile: CargoProfile {
                opt_level: "0".to_owned(),
                debug_assertions: true,
                overflow_checks: true,
                test: false,
            },
            features: vec![],
            filenames: vec![],
            executable: None,
            fresh: false,
        };
        let bs = BuildScriptExecuted {
            package_id: "zc#0.8".to_owned(),
            linked_libs: vec![],
            linked_paths: vec![],
            cfgs: vec!["no_zerocopy_allocator_api_1_100_0".to_owned()],
            env: vec![],
            out_dir: None,
        };
        let joined = JoinedTarget {
            artifact: art.clone(),
            invocation: inv.clone(),
            build_script: Some(bs.clone()),
        };

        assert!(matches!(
            validate_joined_target(&joined, BuildScriptPolicy::Deny),
            Err(JoinError::BlockedBuildScript { .. })
        ));
        validate_joined_target(&joined, BuildScriptPolicy::AllowSafeMetadata).unwrap();

        inv.externs.push(ExternArg {
            raw: "zerocopy_derive=/t/libzerocopy_derive.so".to_owned(),
            name: "zerocopy_derive".to_owned(),
            path: Some("/t/libzerocopy_derive.so".to_owned()),
        });
        let bad = JoinedTarget { artifact: art, invocation: inv, build_script: Some(bs) };
        assert!(matches!(
            validate_joined_target(&bad, BuildScriptPolicy::AllowSafeMetadata),
            Err(JoinError::UnsupportedTargetFlags { .. })
        ));
    }
}
