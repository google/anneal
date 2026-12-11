// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Declarative `ManifestV2` (`schema_version = 2`) schema and pure DAG
//! validator.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::de::{MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use crate::ModelError;
use crate::digest::is_lower_hex;

/// Target CPU architecture for environments, data blobs, and checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TargetArch {
    #[default]
    X86_64,
    Aarch64,
}

impl TargetArch {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::X86_64 => "x86_64",
            Self::Aarch64 => "aarch64",
        }
    }
}

/// Supported GitHub Actions runner fleet profiles (`large` | `free`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum RunnerProfile {
    #[default]
    Large,
    Free,
}

/// Top-level `checks.toml` (`schema_version = 2`) manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ManifestV2 {
    pub schema_version: u32,
    pub cas_epoch: u64,
    pub repo: RepoConfig,
    pub tcb: TcbConfig,
    #[serde(default)]
    pub runners: RunnersConfig,
    #[serde(default)]
    pub sandbox: SandboxConfig,
    #[serde(default)]
    pub envs: BTreeMap<String, EnvNode>,
    #[serde(default)]
    pub data_blobs: BTreeMap<String, DataBlobNode>,
    #[serde(default)]
    pub stage1: Stage1Config,
    #[serde(default)]
    pub build_slots: BTreeMap<String, WsBundleNode>,
    #[serde(default, deserialize_with = "deserialize_checks")]
    pub checks: Vec<CheckNode>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RepoConfig {
    pub slug: String,
    pub id: String,
    #[serde(default)]
    pub owner: Option<String>,
    #[serde(default)]
    pub owner_id: Option<String>,
    #[serde(default = "default_branch")]
    pub default_branch: String,
    #[serde(default = "default_trusted_workflow")]
    pub trusted_workflow_path: String,
    #[serde(default)]
    pub trusted_engine_shas: Vec<String>,
}

fn default_branch() -> String {
    "main".to_string()
}

fn default_trusted_workflow() -> String {
    ".github/workflows/_ci-trusted-impl.yml".to_string()
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TcbConfig {
    pub owner_user_ids: Vec<u64>,
    #[serde(default)]
    pub allow_owner_self_approval: bool,
    #[serde(default)]
    pub owned_paths: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct RunnersConfig {
    #[serde(default)]
    pub profile: RunnerProfile,
    #[serde(default)]
    pub labels: BTreeMap<String, String>,
    #[serde(default)]
    pub profiles: BTreeMap<RunnerProfile, BTreeMap<String, String>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SandboxConfig {
    #[serde(default = "default_work_mount")]
    pub work_mount: String,
    #[serde(default = "default_scratch_mount")]
    pub scratch_mount: String,
    #[serde(default = "default_nextest_target_dir")]
    pub nextest_target_dir: String,
    #[serde(default = "default_timeout_secs")]
    pub default_timeout_secs: u64,
    #[serde(default)]
    pub env_allowlist: Vec<String>,
}

impl Default for SandboxConfig {
    fn default() -> Self {
        Self {
            work_mount: default_work_mount(),
            scratch_mount: default_scratch_mount(),
            nextest_target_dir: default_nextest_target_dir(),
            default_timeout_secs: default_timeout_secs(),
            env_allowlist: vec![
                "PATH".to_string(),
                "HOME".to_string(),
                "TMPDIR".to_string(),
                "LANG".to_string(),
            ],
        }
    }
}

fn default_work_mount() -> String {
    "/work".to_string()
}

fn default_scratch_mount() -> String {
    "/scratch".to_string()
}

fn default_nextest_target_dir() -> String {
    "/scratch/ws-nextest-extracted/target".to_string()
}

fn default_timeout_secs() -> u64 {
    1800
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EnvNode {
    pub dockerfile: String,
    #[serde(default, alias = "inputs")]
    pub context_paths: Vec<String>,
    #[serde(default)]
    pub arch: TargetArch,
    #[serde(default)]
    pub base_env: Option<String>,
    #[serde(default)]
    pub build_args: BTreeMap<String, String>,
    #[serde(default)]
    pub env_vars: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DataBlobNode {
    pub mount_path: String,
    #[serde(default)]
    pub env: Option<String>,
    #[serde(default, alias = "inputs")]
    pub input_paths: Vec<String>,
    #[serde(default)]
    pub arch: TargetArch,
    #[serde(default)]
    pub command: Vec<String>,
    #[serde(default)]
    pub env_vars: BTreeMap<String, String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Stage1Config {
    #[serde(default)]
    pub ws_bundle: Option<WsBundleNode>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WsBundleNode {
    #[serde(default = "default_ws_bundle_id")]
    pub id: String,
    pub env: String,
    #[serde(default)]
    pub data_blobs: Vec<String>,
    #[serde(default)]
    pub runner: Option<RunnerProfile>,
    #[serde(default = "default_ws_runner_size")]
    pub runner_size: String,
    #[serde(default = "default_max_ws_bundle_bytes")]
    pub max_total_bytes: u64,
    #[serde(default)]
    pub sub_sandboxes: Vec<SubSandboxNode>,
}

fn default_ws_bundle_id() -> String {
    "ws-bundle".to_string()
}

fn default_ws_runner_size() -> String {
    "large".to_string()
}

fn default_max_ws_bundle_bytes() -> u64 {
    4 * 1024 * 1024 * 1024
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SubSandboxNode {
    pub id: String,
    #[serde(alias = "inputs")]
    pub key_inputs: Vec<String>,
    #[serde(default)]
    pub read_inputs: Option<Vec<String>>,
    #[serde(default)]
    pub output_dir: Option<String>,
    #[serde(alias = "max_bytes")]
    pub max_artifact_bytes: u64,
    #[serde(default)]
    pub omit_root_cargo_toml: bool,
    #[serde(default)]
    pub disable_lean_elab: bool,
    #[serde(default)]
    pub command: Vec<String>,
    #[serde(default)]
    pub env_vars: BTreeMap<String, String>,
    #[serde(default)]
    pub base_cache_slot: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize)]
pub struct CheckMatrix {
    #[serde(default)]
    pub shards: Option<u32>,
    #[serde(default)]
    pub labels: Vec<String>,
    #[serde(default)]
    pub values: Vec<BTreeMap<String, String>>,
}

impl<'de> Deserialize<'de> for CheckMatrix {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        struct CheckMatrixTable {
            #[serde(default)]
            shards: Option<u32>,
            #[serde(default)]
            labels: Vec<String>,
            #[serde(default)]
            values: Vec<BTreeMap<String, String>>,
        }

        struct CheckMatrixVisitor;

        impl<'de> Visitor<'de> for CheckMatrixVisitor {
            type Value = CheckMatrix;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a list of shard labels or a matrix table `{ shards = ..., values = ... }`")
            }

            fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
                let mut labels = Vec::new();
                while let Some(label) = seq.next_element::<String>()? {
                    labels.push(label);
                }
                Ok(CheckMatrix {
                    shards: None,
                    labels,
                    values: Vec::new(),
                })
            }

            fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
                let tbl = CheckMatrixTable::deserialize(
                    serde::de::value::MapAccessDeserializer::new(map),
                )?;
                Ok(CheckMatrix {
                    shards: tbl.shards,
                    labels: tbl.labels,
                    values: tbl.values,
                })
            }
        }

        deserializer.deserialize_any(CheckMatrixVisitor)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckNode {
    pub id: String,
    pub env: String,
    #[serde(default)]
    pub data_blobs: Vec<String>,
    #[serde(default)]
    pub needs_ws_bundle: bool,
    #[serde(default)]
    pub build_slot: Option<String>,
    #[serde(default)]
    pub needs_sub_sandboxes: Vec<String>,
    #[serde(default)]
    pub depends_on: Vec<String>,
    #[serde(default, alias = "inputs")]
    pub input_paths: Vec<String>,
    #[serde(default)]
    pub command: Vec<String>,
    #[serde(default)]
    pub env_vars: BTreeMap<String, String>,
    #[serde(default)]
    pub runner: Option<RunnerProfile>,
    #[serde(default = "default_check_runner_size")]
    pub runner_size: String,
    #[serde(default)]
    pub arch: TargetArch,
    #[serde(default)]
    pub matrix: Option<CheckMatrix>,
    #[serde(default = "default_true")]
    pub required: bool,
    #[serde(default)]
    pub timeout_secs: Option<u64>,
    #[serde(default)]
    pub post_audit_caches: Vec<String>,
}

fn deserialize_checks<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Vec<CheckNode>, D::Error> {
    #[derive(Deserialize)]
    struct CheckTableEntry {
        #[serde(default)]
        id: Option<String>,
        env: String,
        #[serde(default)]
        data_blobs: Vec<String>,
        #[serde(default)]
        needs_ws_bundle: bool,
        #[serde(default)]
        build_slot: Option<String>,
        #[serde(default)]
        needs_sub_sandboxes: Vec<String>,
        #[serde(default)]
        depends_on: Vec<String>,
        #[serde(default, alias = "inputs")]
        input_paths: Vec<String>,
        #[serde(default)]
        command: Vec<String>,
        #[serde(default)]
        env_vars: BTreeMap<String, String>,
        #[serde(default)]
        runner: Option<RunnerProfile>,
        #[serde(default = "default_check_runner_size")]
        runner_size: String,
        #[serde(default)]
        arch: TargetArch,
        #[serde(default)]
        matrix: Option<CheckMatrix>,
        #[serde(default = "default_true")]
        required: bool,
        #[serde(default)]
        timeout_secs: Option<u64>,
        #[serde(default)]
        post_audit_caches: Vec<String>,
    }

    struct ChecksVisitor;

    impl<'de> Visitor<'de> for ChecksVisitor {
        type Value = Vec<CheckNode>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a `[[checks]]` sequence or `[checks.<id>]` table map")
        }

        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
            let mut out = Vec::new();
            while let Some(item) = seq.next_element::<CheckNode>()? {
                out.push(item);
            }
            Ok(out)
        }

        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
            let mut out = Vec::new();
            while let Some((key, entry)) = map.next_entry::<String, CheckTableEntry>()? {
                if let Some(ref inner_id) = entry.id
                    && inner_id != &key
                {
                    return Err(serde::de::Error::custom(format!(
                        "check table key `{key}` conflicts with inner id `{inner_id}`"
                    )));
                }
                out.push(CheckNode {
                    id: key,
                    env: entry.env,
                    data_blobs: entry.data_blobs,
                    needs_ws_bundle: entry.needs_ws_bundle,
                    build_slot: entry.build_slot,
                    needs_sub_sandboxes: entry.needs_sub_sandboxes,
                    depends_on: entry.depends_on,
                    input_paths: entry.input_paths,
                    command: entry.command,
                    env_vars: entry.env_vars,
                    runner: entry.runner,
                    runner_size: entry.runner_size,
                    arch: entry.arch,
                    matrix: entry.matrix,
                    required: entry.required,
                    timeout_secs: entry.timeout_secs,
                    post_audit_caches: entry.post_audit_caches,
                });
            }
            Ok(out)
        }
    }

    deserializer.deserialize_any(ChecksVisitor)
}

fn default_check_runner_size() -> String {
    "medium".to_string()
}

fn default_true() -> bool {
    true
}

/// Output of a validated `ManifestV2` DAG.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedDag {
    pub env_order: Vec<String>,
    pub data_blob_ids: Vec<String>,
    pub sub_sandbox_ids: Vec<String>,
    pub check_order: Vec<String>,
    pub expanded_required_checks: Vec<String>,
}

impl ManifestV2 {
    /// Parse a `ManifestV2` from a TOML string (without validating the DAG
    /// yet).
    pub fn from_toml_str(src: &str) -> Result<Self, ModelError> {
        toml::from_str(src).map_err(|e| ModelError::TomlParse(e.to_string()))
    }

    /// Parse and immediately validate a `ManifestV2` from TOML.
    pub fn parse_and_validate(src: &str) -> Result<(Self, ValidatedDag), ModelError> {
        let manifest = Self::from_toml_str(src)?;
        let dag = manifest.validate()?;
        Ok((manifest, dag))
    }

    /// Expand a `CheckNode`'s concrete check instance identifiers (accounting
    /// for matrix shards/labels/values).
    pub fn expand_check_ids(check: &CheckNode) -> Result<Vec<String>, ModelError> {
        match &check.matrix {
            None => Ok(vec![check.id.clone()]),
            Some(matrix) => {
                if let Some(shards) = matrix.shards {
                    if shards == 0 {
                        return Err(ModelError::InvalidNode {
                            node: check.id.clone(),
                            reason: "matrix.shards must be >= 1".to_string(),
                        });
                    }
                    if !matrix.values.is_empty() || !matrix.labels.is_empty() {
                        return Err(ModelError::InvalidNode {
                            node: check.id.clone(),
                            reason: "matrix cannot specify `shards` alongside `labels` or `values`"
                                .to_string(),
                        });
                    }
                    return Ok((1..=shards)
                        .map(|i| format!("{} ({i}/{shards})", check.id))
                        .collect());
                }
                if !matrix.labels.is_empty() {
                    if !matrix.values.is_empty() {
                        return Err(ModelError::InvalidNode {
                            node: check.id.clone(),
                            reason: "matrix cannot specify both `labels` and `values`".to_string(),
                        });
                    }
                    let mut out = Vec::with_capacity(matrix.labels.len());
                    for label in &matrix.labels {
                        if label.is_empty() {
                            return Err(ModelError::InvalidNode {
                                node: check.id.clone(),
                                reason: "matrix label must not be empty".to_string(),
                            });
                        }
                        out.push(format!("{} ({label})", check.id));
                    }
                    return Ok(out);
                }
                if matrix.values.is_empty() {
                    return Err(ModelError::InvalidNode {
                        node: check.id.clone(),
                        reason: "matrix must specify non-empty `shards`, `labels`, or `values`"
                            .to_string(),
                    });
                }
                let mut out = Vec::with_capacity(matrix.values.len());
                for entry in &matrix.values {
                    if entry.is_empty() {
                        return Err(ModelError::InvalidNode {
                            node: check.id.clone(),
                            reason: "matrix value entry must not be empty".to_string(),
                        });
                    }
                    let label = entry
                        .iter()
                        .map(|(k, v)| format!("{k}={v}"))
                        .collect::<Vec<_>>()
                        .join(",");
                    out.push(format!("{} ({label})", check.id));
                }
                Ok(out)
            }
        }
    }

    /// Validate schema version, repo/TCB invariants, node uniqueness, reference
    /// integrity,
    /// canonical mount paths, sub-sandbox isolation, and DAG acyclicity.
    pub fn validate(&self) -> Result<ValidatedDag, ModelError> {
        if self.schema_version != 2 {
            return Err(ModelError::InvalidSchemaVersion(self.schema_version));
        }

        // Validate [repo]
        let slug_parts: Vec<&str> = self.repo.slug.split('/').collect();
        if slug_parts.len() != 2 || slug_parts.iter().any(|p| p.is_empty()) {
            return Err(ModelError::InvalidRepoConfig(format!(
                "repo.slug must be `<owner>/<repo>`, got `{}`",
                self.repo.slug
            )));
        }
        if self.repo.id.is_empty() || !self.repo.id.bytes().all(|b| b.is_ascii_digit()) {
            return Err(ModelError::InvalidRepoConfig(format!(
                "repo.id must be a non-empty numeric string, got `{}`",
                self.repo.id
            )));
        }
        if let Some(owner) = &self.repo.owner
            && owner != slug_parts[0]
        {
            return Err(ModelError::InvalidRepoConfig(format!(
                "repo.owner `{owner}` does not match repo.slug owner `{}`",
                slug_parts[0]
            )));
        }
        if let Some(owner_id) = &self.repo.owner_id
            && (owner_id.is_empty() || !owner_id.bytes().all(|b| b.is_ascii_digit()))
        {
            return Err(ModelError::InvalidRepoConfig(format!(
                "repo.owner_id must be a non-empty numeric string, got `{owner_id}`"
            )));
        }
        if self.repo.default_branch.is_empty() {
            return Err(ModelError::InvalidRepoConfig(
                "repo.default_branch must not be empty".to_string(),
            ));
        }
        for sha in &self.repo.trusted_engine_shas {
            if !is_lower_hex(sha, 40) {
                return Err(ModelError::InvalidRepoConfig(format!(
                    "trusted_engine_shas entry `{sha}` must be 40 lowercase hex chars"
                )));
            }
        }

        // Validate [tcb]
        if self.tcb.owner_user_ids.is_empty() {
            return Err(ModelError::InvalidTcbConfig(
                "tcb.owner_user_ids must not be empty".to_string(),
            ));
        }

        // Validate [sandbox] mount paths
        validate_abs_canonical_path("sandbox.work_mount", &self.sandbox.work_mount)?;
        validate_abs_canonical_path("sandbox.scratch_mount", &self.sandbox.scratch_mount)?;
        validate_abs_canonical_path(
            "sandbox.nextest_target_dir",
            &self.sandbox.nextest_target_dir,
        )?;

        // Validate [envs.*] references and detect cycles
        for (env_id, env_node) in &self.envs {
            if env_id.is_empty() {
                return Err(ModelError::InvalidNode {
                    node: "<empty>".to_string(),
                    reason: "env id must not be empty".to_string(),
                });
            }
            if env_node.dockerfile.is_empty() {
                return Err(ModelError::InvalidNode {
                    node: format!("envs.{env_id}"),
                    reason: "dockerfile path must not be empty".to_string(),
                });
            }
            if let Some(base) = &env_node.base_env
                && !self.envs.contains_key(base)
            {
                return Err(ModelError::MissingReference {
                    from: format!("envs.{env_id}"),
                    target_kind: "env",
                    target_id: base.clone(),
                });
            }
        }
        let env_order = topo_sort_map(&self.envs, |node| {
            node.base_env.iter().cloned().collect()
        })?;

        // Validate [data_blobs.*]
        let mut seen_mounts: Vec<(String, String)> = Vec::new();
        for (blob_id, blob) in &self.data_blobs {
            if blob_id.is_empty() {
                return Err(ModelError::InvalidNode {
                    node: "<empty>".to_string(),
                    reason: "data_blob id must not be empty".to_string(),
                });
            }
            validate_abs_canonical_path(&format!("data_blobs.{blob_id}.mount_path"), &blob.mount_path)?;
            if let Some(env_ref) = &blob.env
                && !self.envs.contains_key(env_ref)
            {
                return Err(ModelError::MissingReference {
                    from: format!("data_blobs.{blob_id}"),
                    target_kind: "env",
                    target_id: env_ref.clone(),
                });
            }
            for (prev_id, prev_mount) in &seen_mounts {
                if paths_overlap(&blob.mount_path, prev_mount) {
                    return Err(ModelError::InvalidNode {
                        node: format!("data_blobs.{blob_id}"),
                        reason: format!(
                            "mount_path `{}` overlaps with `data_blobs.{prev_id}` (`{prev_mount}`)",
                            blob.mount_path
                        ),
                    });
                }
            }
            seen_mounts.push((blob_id.clone(), blob.mount_path.clone()));
        }

        // Validate [stage1.ws_bundle] and [build_slots.*]
        let mut sub_sandbox_ids = Vec::new();
        let mut sub_sandbox_set = BTreeSet::new();
        if let Some(ws) = &self.stage1.ws_bundle {
            self.validate_build_slot(
                &format!("stage1.ws_bundle({})", ws.id),
                ws,
                &mut sub_sandbox_ids,
                &mut sub_sandbox_set,
            )?;
        }
        for (slot_id, slot) in &self.build_slots {
            if slot_id.is_empty() {
                return Err(ModelError::InvalidNode {
                    node: "<empty>".to_string(),
                    reason: "build_slot id must not be empty".to_string(),
                });
            }
            self.validate_build_slot(
                &format!("build_slots.{slot_id}"),
                slot,
                &mut sub_sandbox_ids,
                &mut sub_sandbox_set,
            )?;
        }

        // Validate [[checks]]
        let mut check_map: BTreeMap<String, &CheckNode> = BTreeMap::new();
        for check in &self.checks {
            if check.id.is_empty() {
                return Err(ModelError::InvalidNode {
                    node: "checks".to_string(),
                    reason: "check id must not be empty".to_string(),
                });
            }
            if check_map.insert(check.id.clone(), check).is_some() {
                return Err(ModelError::DuplicateId {
                    kind: "check",
                    id: check.id.clone(),
                });
            }
        }

        let mut expanded_all = BTreeSet::new();
        let mut expanded_required_checks = Vec::new();
        for check in &self.checks {
            if !self.envs.contains_key(&check.env) {
                return Err(ModelError::MissingReference {
                    from: format!("checks.{}", check.id),
                    target_kind: "env",
                    target_id: check.env.clone(),
                });
            }
            for blob_ref in &check.data_blobs {
                if !self.data_blobs.contains_key(blob_ref) {
                    return Err(ModelError::MissingReference {
                        from: format!("checks.{}", check.id),
                        target_kind: "data_blob",
                        target_id: blob_ref.clone(),
                    });
                }
            }
            if (check.needs_ws_bundle || !check.needs_sub_sandboxes.is_empty())
                && self.stage1.ws_bundle.is_none()
                && self.build_slots.is_empty()
            {
                return Err(ModelError::MissingReference {
                    from: format!("checks.{}", check.id),
                    target_kind: "stage1.ws_bundle",
                    target_id: "ws_bundle".to_string(),
                });
            }
            if let Some(slot_ref) = &check.build_slot {
                let matches_stage1 = self
                    .stage1
                    .ws_bundle
                    .as_ref()
                    .is_some_and(|ws| ws.id == *slot_ref);
                if !self.build_slots.contains_key(slot_ref) && !matches_stage1 {
                    return Err(ModelError::MissingReference {
                        from: format!("checks.{}", check.id),
                        target_kind: "build_slot",
                        target_id: slot_ref.clone(),
                    });
                }
            }
            for sub_ref in &check.needs_sub_sandboxes {
                if !sub_sandbox_set.contains(sub_ref) {
                    return Err(ModelError::MissingReference {
                        from: format!("checks.{}", check.id),
                        target_kind: "sub_sandbox",
                        target_id: sub_ref.clone(),
                    });
                }
            }
            for dep in &check.depends_on {
                if !check_map.contains_key(dep) {
                    return Err(ModelError::MissingReference {
                        from: format!("checks.{}", check.id),
                        target_kind: "check",
                        target_id: dep.clone(),
                    });
                }
            }

            let instances = Self::expand_check_ids(check)?;
            for inst in instances {
                if !expanded_all.insert(inst.clone()) {
                    return Err(ModelError::DuplicateId {
                        kind: "expanded_check",
                        id: inst,
                    });
                }
                if check.required {
                    expanded_required_checks.push(inst);
                }
            }
        }

        let check_order = topo_sort_map(&check_map, |node| node.depends_on.clone())?;

        Ok(ValidatedDag {
            env_order,
            data_blob_ids: self.data_blobs.keys().cloned().collect(),
            sub_sandbox_ids,
            check_order,
            expanded_required_checks,
        })
    }

    fn validate_build_slot(
        &self,
        label: &str,
        ws: &WsBundleNode,
        sub_sandbox_ids: &mut Vec<String>,
        sub_sandbox_set: &mut BTreeSet<String>,
    ) -> Result<(), ModelError> {
        if !self.envs.contains_key(&ws.env) {
            return Err(ModelError::MissingReference {
                from: label.to_string(),
                target_kind: "env",
                target_id: ws.env.clone(),
            });
        }
        for blob_ref in &ws.data_blobs {
            if !self.data_blobs.contains_key(blob_ref) {
                return Err(ModelError::MissingReference {
                    from: label.to_string(),
                    target_kind: "data_blob",
                    target_id: blob_ref.clone(),
                });
            }
        }
        let mut seen_output_dirs: Vec<(String, String)> = Vec::new();
        let mut sum_caps: u128 = 0;
        for sub in &ws.sub_sandboxes {
            if sub.id.is_empty() {
                return Err(ModelError::InvalidNode {
                    node: format!("{label}.sub_sandboxes"),
                    reason: "sub-sandbox id must not be empty".to_string(),
                });
            }
            if !sub_sandbox_set.insert(sub.id.clone()) {
                return Err(ModelError::DuplicateId {
                    kind: "sub_sandbox",
                    id: sub.id.clone(),
                });
            }
            if sub.key_inputs.is_empty() {
                return Err(ModelError::InvalidNode {
                    node: format!("sub_sandbox.{}", sub.id),
                    reason: "key_inputs must not be empty".to_string(),
                });
            }
            if let Some(read_inputs) = &sub.read_inputs {
                let key_set: BTreeSet<&str> =
                    sub.key_inputs.iter().map(String::as_str).collect();
                let read_set: BTreeSet<&str> =
                    read_inputs.iter().map(String::as_str).collect();
                if key_set != read_set {
                    return Err(ModelError::InvalidNode {
                        node: format!("sub_sandbox.{}", sub.id),
                        reason: "read_inputs must exactly equal key_inputs".to_string(),
                    });
                }
            }
            if let Some(output_dir) = &sub.output_dir {
                validate_abs_canonical_path(
                    &format!("sub_sandbox.{}.output_dir", sub.id),
                    output_dir,
                )?;
                for (prev_id, prev_dir) in &seen_output_dirs {
                    if paths_overlap(output_dir, prev_dir) {
                        return Err(ModelError::InvalidNode {
                            node: format!("sub_sandbox.{}", sub.id),
                            reason: format!(
                                "output_dir `{output_dir}` overlaps with `{prev_id}` (`{prev_dir}`)"
                            ),
                        });
                    }
                }
                seen_output_dirs.push((sub.id.clone(), output_dir.clone()));
            }
            if sub.max_artifact_bytes == 0 {
                return Err(ModelError::InvalidNode {
                    node: format!("sub_sandbox.{}", sub.id),
                    reason: "max_artifact_bytes must be > 0".to_string(),
                });
            }
            sum_caps += u128::from(sub.max_artifact_bytes);
            sub_sandbox_ids.push(sub.id.clone());
        }
        if ws.max_total_bytes > 0 && sum_caps > u128::from(ws.max_total_bytes) {
            return Err(ModelError::InvalidNode {
                node: label.to_string(),
                reason: format!(
                    "sum of sub_sandbox max_artifact_bytes ({sum_caps}) exceeds max_total_bytes ({})",
                    ws.max_total_bytes
                ),
            });
        }
        Ok(())
    }
}

fn validate_abs_canonical_path(node: &str, path: &str) -> Result<(), ModelError> {
    if !path.starts_with('/') {
        return Err(ModelError::InvalidNode {
            node: node.to_string(),
            reason: format!("path `{path}` must be absolute"),
        });
    }
    if path.len() > 1 && path.ends_with('/') {
        return Err(ModelError::InvalidNode {
            node: node.to_string(),
            reason: format!("path `{path}` must not have a trailing slash"),
        });
    }
    for segment in path.split('/').skip(1) {
        if segment.is_empty() || segment == "." || segment == ".." {
            return Err(ModelError::InvalidNode {
                node: node.to_string(),
                reason: format!("path `{path}` must be canonical (no empty, `.`, or `..` segments)"),
            });
        }
    }
    Ok(())
}

fn paths_overlap(a: &str, b: &str) -> bool {
    a == b
        || a.strip_prefix(b).is_some_and(|rest| rest.starts_with('/'))
        || b.strip_prefix(a).is_some_and(|rest| rest.starts_with('/'))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum VisitState {
    Visiting,
    Visited,
}

fn topo_sort_map<T, F>(nodes: &BTreeMap<String, T>, deps_of: F) -> Result<Vec<String>, ModelError>
where
    F: Fn(&T) -> Vec<String>,
{
    let mut state: BTreeMap<String, VisitState> = BTreeMap::new();
    let mut order = Vec::with_capacity(nodes.len());

    fn dfs<T, F>(
        id: &str,
        nodes: &BTreeMap<String, T>,
        deps_of: &F,
        state: &mut BTreeMap<String, VisitState>,
        order: &mut Vec<String>,
    ) -> Result<(), ModelError>
    where
        F: Fn(&T) -> Vec<String>,
    {
        match state.get(id) {
            Some(VisitState::Visited) => return Ok(()),
            Some(VisitState::Visiting) => {
                return Err(ModelError::CycleDetected(id.to_string()));
            }
            None => {}
        }
        state.insert(id.to_string(), VisitState::Visiting);
        if let Some(node) = nodes.get(id) {
            for dep in deps_of(node) {
                dfs(&dep, nodes, deps_of, state, order)?;
            }
        }
        state.insert(id.to_string(), VisitState::Visited);
        order.push(id.to_string());
        Ok(())
    }

    for id in nodes.keys() {
        dfs(id, nodes, &deps_of, &mut state, &mut order)?;
    }
    Ok(order)
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    fn valid_manifest_toml() -> &'static str {
        r#"
schema_version = 2
cas_epoch = 1

[repo]
slug = "google/anneal"
id = "1470611610"
default_branch = "main"
trusted_engine_shas = ["0123456789abcdef0123456789abcdef01234567"]

[tcb]
owner_user_ids = [1001, 1002, 1003]
allow_owner_self_approval = false

[runners]
profile = "large"

[sandbox]
work_mount = "/work"
scratch_mount = "/scratch"
nextest_target_dir = "/scratch/ws-nextest-extracted/target"

[envs.anneal-base]
dockerfile = "envs/anneal-base.Dockerfile"
context_paths = ["envs/anneal-base.Dockerfile"]

[envs.anneal-verify]
dockerfile = "envs/anneal-verify.Dockerfile"
base_env = "anneal-base"
context_paths = ["envs/anneal-verify.Dockerfile"]

[data_blobs.vendor-crates]
mount_path = "/opt/anneal-cargo-vendor"
env = "anneal-verify"
input_paths = ["Cargo.lock"]

[stage1.ws_bundle]
env = "anneal-verify"
data_blobs = ["vendor-crates"]
max_total_bytes = 4294967296

[[stage1.ws_bundle.sub_sandboxes]]
id = "anneal-rustc-capture-v1"
key_inputs = ["trusted/rustc-capture/**", "Cargo.lock"]
read_inputs = ["Cargo.lock", "trusted/rustc-capture/**"]
output_dir = "/scratch/out/capture"
max_artifact_bytes = 536870912
omit_root_cargo_toml = true

[[stage1.ws_bundle.sub_sandboxes]]
id = "anneal-ws-nextest-archive-v1"
key_inputs = ["trusted/**", "tests/**"]
output_dir = "/scratch/out/nextest"
max_artifact_bytes = 2147483648
disable_lean_elab = true

[[checks]]
id = "lint-and-tools"
env = "anneal-base"
command = ["python3", "-I", "-B", "ci/checks/lint.py"]

[[checks]]
id = "ws-test"
env = "anneal-verify"
data_blobs = ["vendor-crates"]
needs_ws_bundle = true
needs_sub_sandboxes = ["anneal-ws-nextest-archive-v1"]
matrix = { shards = 4 }
command = ["python3", "-I", "-B", "ci/checks/ws_test.py"]
"#
    }

    #[test]
    fn valid_manifest_parses_and_validates() {
        let (manifest, dag) = ManifestV2::parse_and_validate(valid_manifest_toml()).unwrap();
        assert_eq!(manifest.schema_version, 2);
        assert_eq!(manifest.runners.profile, RunnerProfile::Large);
        assert_eq!(dag.env_order, vec!["anneal-base", "anneal-verify"]);
        assert_eq!(
            dag.expanded_required_checks,
            vec![
                "lint-and-tools",
                "ws-test (1/4)",
                "ws-test (2/4)",
                "ws-test (3/4)",
                "ws-test (4/4)",
            ]
        );
    }

    #[test]
    fn rejects_wrong_schema_version() {
        let bad = valid_manifest_toml().replace("schema_version = 2", "schema_version = 1");
        assert!(matches!(
            ManifestV2::parse_and_validate(&bad),
            Err(ModelError::InvalidSchemaVersion(1))
        ));
    }

    #[test]
    fn detects_env_cycle() {
        let mut m = ManifestV2::from_toml_str(valid_manifest_toml()).unwrap();
        m.envs.get_mut("anneal-base").unwrap().base_env = Some("anneal-verify".to_string());
        assert!(matches!(m.validate(), Err(ModelError::CycleDetected(_))));
    }

    #[test]
    fn detects_check_cycle() {
        let mut m = ManifestV2::from_toml_str(valid_manifest_toml()).unwrap();
        m.checks[0].depends_on = vec!["ws-test".to_string()];
        m.checks[1].depends_on = vec!["lint-and-tools".to_string()];
        assert!(matches!(m.validate(), Err(ModelError::CycleDetected(_))));
    }

    #[test]
    fn rejects_duplicate_check_ids() {
        let mut m = ManifestV2::from_toml_str(valid_manifest_toml()).unwrap();
        let dup = m.checks[0].clone();
        m.checks.push(dup);
        assert!(matches!(
            m.validate(),
            Err(ModelError::DuplicateId { kind: "check", .. })
        ));
    }

    #[test]
    fn rejects_missing_env_blob_and_stage1_refs() {
        let mut m1 = ManifestV2::from_toml_str(valid_manifest_toml()).unwrap();
        m1.checks[0].env = "nonexistent".to_string();
        assert!(matches!(
            m1.validate(),
            Err(ModelError::MissingReference {
                target_kind: "env",
                ..
            })
        ));

        let mut m2 = ManifestV2::from_toml_str(valid_manifest_toml()).unwrap();
        m2.checks[0].data_blobs.push("missing-blob".to_string());
        assert!(matches!(
            m2.validate(),
            Err(ModelError::MissingReference {
                target_kind: "data_blob",
                ..
            })
        ));

        let mut m3 = ManifestV2::from_toml_str(valid_manifest_toml()).unwrap();
        m3.stage1.ws_bundle = None;
        assert!(matches!(
            m3.validate(),
            Err(ModelError::MissingReference {
                target_kind: "stage1.ws_bundle",
                ..
            })
        ));
    }

    #[test]
    fn rejects_mismatched_read_and_key_inputs() {
        let mut m = ManifestV2::from_toml_str(valid_manifest_toml()).unwrap();
        m.stage1
            .ws_bundle
            .as_mut()
            .unwrap()
            .sub_sandboxes[0]
            .read_inputs = Some(vec!["trusted/rustc-capture/**".to_string()]);
        assert!(matches!(m.validate(), Err(ModelError::InvalidNode { .. })));
    }

    #[test]
    fn supports_free_runner_profile() {
        let free_toml = valid_manifest_toml().replace("profile = \"large\"", "profile = \"free\"");
        let (m, _) = ManifestV2::parse_and_validate(&free_toml).unwrap();
        assert_eq!(m.runners.profile, RunnerProfile::Free);
    }
}
