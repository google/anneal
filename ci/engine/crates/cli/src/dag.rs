// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Deterministic DAG digest calculation over bare Git tree Merkle hashes and
//! `DigestInput`.

use std::collections::BTreeMap;

use anneal_ci_git_bare::{BareRepo, TreeEntry, merkle_hash_entries, path_matches_selector};
use anneal_ci_model::{
    ActionDigest, CacheKeyDigest, CheckNode, DataBlobDigest, DigestInput, EnvDigest, ManifestV2,
    SubSandboxNode, TargetArch, ValidatedDag,
};

use crate::CliError;

/// All computed content-addressed digests for a `ManifestV2` at a specific Git
/// revision.
#[derive(Debug, Clone)]
pub struct ComputedDagDigests {
    pub env_digests: BTreeMap<String, EnvDigest>,
    pub blob_digests: BTreeMap<String, DataBlobDigest>,
    pub sub_sandbox_digests: BTreeMap<String, CacheKeyDigest>,
    pub check_digests: BTreeMap<String, ActionDigest>,
}

/// Read a file directly from a bare Git commit tree without touching any
/// working tree.
pub fn read_file_from_bare_tree(
    repo: &BareRepo,
    rev: &str,
    rel_path: &str,
) -> Result<Option<Vec<u8>>, CliError> {
    let entries = repo.list_tree_entries(rev)?;
    let norm = rel_path.trim_start_matches('/');
    let Some(entry) = entries.iter().find(|e| e.path == norm) else {
        return Ok(None);
    };
    let bytes = repo.cat_blob(&entry.oid)?;
    Ok(Some(bytes))
}

/// Compute `EnvDigest`, `DataBlobDigest`, `CacheKeyDigest`, and `ActionDigest`
/// in DAG order
/// from bare-git tree entries at `rev`.
pub fn compute_dag_digests(
    manifest: &ManifestV2,
    dag: &ValidatedDag,
    entries: &[TreeEntry],
) -> Result<ComputedDagDigests, CliError> {
    let mut env_digests: BTreeMap<String, EnvDigest> = BTreeMap::new();
    for env_id in &dag.env_order {
        let Some(env_node) = manifest.envs.get(env_id) else {
            continue;
        };
        let mut selectors = vec![env_node.dockerfile.clone()];
        selectors.extend(env_node.context_paths.iter().cloned());
        let file_merkle_hashes = merkle_map_for_selectors(entries, &selectors);

        let mut upstream_digests = BTreeMap::new();
        if let Some(base_id) = &env_node.base_env
            && let Some(base_dig) = env_digests.get(base_id)
        {
            upstream_digests.insert(format!("env:{base_id}"), base_dig.as_str().to_string());
        }

        let mut env_vars = env_node.env_vars.clone();
        for (k, v) in &env_node.build_args {
            env_vars.insert(format!("BUILD_ARG:{k}"), v.clone());
        }

        let input = DigestInput {
            schema_version: manifest.schema_version,
            cas_epoch: manifest.cas_epoch,
            node_id: env_id.clone(),
            file_merkle_hashes,
            upstream_digests,
            mount_paths: BTreeMap::from([("dockerfile".to_string(), env_node.dockerfile.clone())]),
            argv: Vec::new(),
            env_vars,
            target_arch: env_node.arch,
        };
        let digest = EnvDigest::compute(&input)?;
        env_digests.insert(env_id.clone(), digest);
    }

    let mut blob_digests: BTreeMap<String, DataBlobDigest> = BTreeMap::new();
    for blob_id in &dag.data_blob_ids {
        let Some(blob_node) = manifest.data_blobs.get(blob_id) else {
            continue;
        };
        let file_merkle_hashes = merkle_map_for_selectors(entries, &blob_node.input_paths);
        let mut upstream_digests = BTreeMap::new();
        if let Some(env_ref) = &blob_node.env
            && let Some(ed) = env_digests.get(env_ref)
        {
            upstream_digests.insert(format!("env:{env_ref}"), ed.as_str().to_string());
        }
        let input = DigestInput {
            schema_version: manifest.schema_version,
            cas_epoch: manifest.cas_epoch,
            node_id: blob_id.clone(),
            file_merkle_hashes,
            upstream_digests,
            mount_paths: BTreeMap::from([("mount".to_string(), blob_node.mount_path.clone())]),
            argv: blob_node.command.clone(),
            env_vars: blob_node.env_vars.clone(),
            target_arch: blob_node.arch,
        };
        let digest = DataBlobDigest::compute(&input)?;
        blob_digests.insert(blob_id.clone(), digest);
    }

    let mut sub_sandbox_digests: BTreeMap<String, CacheKeyDigest> = BTreeMap::new();
    if let Some(ws) = &manifest.stage1.ws_bundle {
        compute_ws_sub_sandbox_digests(
            manifest,
            ws,
            entries,
            &env_digests,
            &blob_digests,
            &mut sub_sandbox_digests,
        )?;
    }
    for slot in manifest.build_slots.values() {
        compute_ws_sub_sandbox_digests(
            manifest,
            slot,
            entries,
            &env_digests,
            &blob_digests,
            &mut sub_sandbox_digests,
        )?;
    }

    let check_map: BTreeMap<&str, &CheckNode> = manifest
        .checks
        .iter()
        .map(|c| (c.id.as_str(), c))
        .collect();
    let mut check_digests: BTreeMap<String, ActionDigest> = BTreeMap::new();

    for check_base_id in &dag.check_order {
        let Some(&check) = check_map.get(check_base_id.as_str()) else {
            continue;
        };
        let file_merkle_hashes = merkle_map_for_selectors(entries, &check.input_paths);
        let mut upstream_digests = BTreeMap::new();
        if let Some(ed) = env_digests.get(&check.env) {
            upstream_digests.insert(format!("env:{}", check.env), ed.as_str().to_string());
        }
        for blob_id in &check.data_blobs {
            if let Some(bd) = blob_digests.get(blob_id) {
                upstream_digests.insert(format!("blob:{blob_id}"), bd.as_str().to_string());
            }
        }
        if !check.needs_sub_sandboxes.is_empty() {
            for sub_id in &check.needs_sub_sandboxes {
                if let Some(kd) = sub_sandbox_digests.get(sub_id) {
                    upstream_digests.insert(format!("sub:{sub_id}"), kd.as_str().to_string());
                }
            }
        } else if check.needs_ws_bundle {
            for (sub_id, kd) in &sub_sandbox_digests {
                upstream_digests.insert(format!("sub:{sub_id}"), kd.as_str().to_string());
            }
        }
        for dep in &check.depends_on {
            if let Some(ad) = check_digests.get(dep) {
                upstream_digests.insert(format!("dep:{dep}"), ad.as_str().to_string());
            }
        }

        let mut mount_paths = BTreeMap::from([
            ("work".to_string(), manifest.sandbox.work_mount.clone()),
            ("scratch".to_string(), manifest.sandbox.scratch_mount.clone()),
            (
                "nextest_target".to_string(),
                manifest.sandbox.nextest_target_dir.clone(),
            ),
        ]);
        for blob_id in &check.data_blobs {
            if let Some(b) = manifest.data_blobs.get(blob_id) {
                mount_paths.insert(format!("blob:{blob_id}"), b.mount_path.clone());
            }
        }

        let instances = ManifestV2::expand_check_ids(check)?;
        for inst_id in instances {
            let mut inst_env = check.env_vars.clone();
            if inst_id != check.id {
                inst_env.insert("ANNEAL_CI_MATRIX_INSTANCE".to_string(), inst_id.clone());
            }
            let input = DigestInput {
                schema_version: manifest.schema_version,
                cas_epoch: manifest.cas_epoch,
                node_id: inst_id.clone(),
                file_merkle_hashes: file_merkle_hashes.clone(),
                upstream_digests: upstream_digests.clone(),
                mount_paths: mount_paths.clone(),
                argv: check.command.clone(),
                env_vars: inst_env,
                target_arch: check.arch,
            };
            let ad = ActionDigest::compute(&input)?;
            check_digests.insert(inst_id, ad);
        }
    }

    Ok(ComputedDagDigests {
        env_digests,
        blob_digests,
        sub_sandbox_digests,
        check_digests,
    })
}

fn compute_ws_sub_sandbox_digests(
    manifest: &ManifestV2,
    ws: &anneal_ci_model::WsBundleNode,
    entries: &[TreeEntry],
    env_digests: &BTreeMap<String, EnvDigest>,
    blob_digests: &BTreeMap<String, DataBlobDigest>,
    out: &mut BTreeMap<String, CacheKeyDigest>,
) -> Result<(), CliError> {
    let arch = manifest
        .envs
        .get(&ws.env)
        .map(|e| e.arch)
        .unwrap_or(TargetArch::X86_64);
    for sub in &ws.sub_sandboxes {
        let digest = compute_sub_sandbox_digest(
            manifest,
            &ws.env,
            &ws.data_blobs,
            sub,
            arch,
            entries,
            env_digests,
            blob_digests,
        )?;
        out.insert(sub.id.clone(), digest);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn compute_sub_sandbox_digest(
    manifest: &ManifestV2,
    env_id: &str,
    data_blobs: &[String],
    sub: &SubSandboxNode,
    arch: TargetArch,
    entries: &[TreeEntry],
    env_digests: &BTreeMap<String, EnvDigest>,
    blob_digests: &BTreeMap<String, DataBlobDigest>,
) -> Result<CacheKeyDigest, CliError> {
    let file_merkle_hashes = merkle_map_for_selectors(entries, &sub.key_inputs);
    let mut upstream_digests = BTreeMap::new();
    if let Some(ed) = env_digests.get(env_id) {
        upstream_digests.insert(format!("env:{env_id}"), ed.as_str().to_string());
    }
    for blob_id in data_blobs {
        if let Some(bd) = blob_digests.get(blob_id) {
            upstream_digests.insert(format!("blob:{blob_id}"), bd.as_str().to_string());
        }
    }
    let mut mount_paths = BTreeMap::from([
        ("work".to_string(), manifest.sandbox.work_mount.clone()),
        ("scratch".to_string(), manifest.sandbox.scratch_mount.clone()),
        (
            "nextest_target".to_string(),
            manifest.sandbox.nextest_target_dir.clone(),
        ),
    ]);
    for blob_id in data_blobs {
        if let Some(b) = manifest.data_blobs.get(blob_id) {
            mount_paths.insert(format!("blob:{blob_id}"), b.mount_path.clone());
        }
    }
    let mut env_vars = sub.env_vars.clone();
    if sub.omit_root_cargo_toml {
        env_vars.insert("ANNEAL_OMIT_ROOT_CARGO_TOML".to_string(), "1".to_string());
    }
    if sub.disable_lean_elab {
        env_vars.insert("ANNEAL_DISABLE_LEAN_ELAB".to_string(), "1".to_string());
    }

    let input = DigestInput {
        schema_version: manifest.schema_version,
        cas_epoch: manifest.cas_epoch,
        node_id: sub.id.clone(),
        file_merkle_hashes,
        upstream_digests,
        mount_paths,
        argv: sub.command.clone(),
        env_vars,
        target_arch: arch,
    };
    Ok(CacheKeyDigest::compute(&input)?)
}

/// Compute a cross-tree Tier-3 base cache key (`CacheKeyDigest`) for a
/// workspace sub-sandbox slot. Intentionally excludes individual source file
/// Merkle hashes (`sub.key_inputs`) so commits sharing the same toolchain
/// environment (`env:<ws.env>`) and data blobs (such as `vendor-crates`, which
/// hashes `Cargo.lock` and `Cargo.toml`) reuse the warm build cache.
pub fn compute_tier3_base_cache_key(
    manifest: &ManifestV2,
    ws: &anneal_ci_model::WsBundleNode,
    sub: &SubSandboxNode,
    base_slot_id: &str,
    env_digests: &BTreeMap<String, EnvDigest>,
    blob_digests: &BTreeMap<String, DataBlobDigest>,
) -> Result<CacheKeyDigest, CliError> {
    let arch = manifest
        .envs
        .get(&ws.env)
        .map(|e| e.arch)
        .unwrap_or(TargetArch::X86_64);
    let mut upstream_digests = BTreeMap::new();
    if let Some(ed) = env_digests.get(&ws.env) {
        upstream_digests.insert(format!("env:{}", ws.env), ed.as_str().to_string());
    }
    for blob_id in &ws.data_blobs {
        if let Some(bd) = blob_digests.get(blob_id) {
            upstream_digests.insert(format!("blob:{blob_id}"), bd.as_str().to_string());
        }
    }
    let mut mount_paths = BTreeMap::from([
        ("work".to_string(), manifest.sandbox.work_mount.clone()),
        ("scratch".to_string(), manifest.sandbox.scratch_mount.clone()),
        (
            "nextest_target".to_string(),
            manifest.sandbox.nextest_target_dir.clone(),
        ),
    ]);
    for blob_id in &ws.data_blobs {
        if let Some(b) = manifest.data_blobs.get(blob_id) {
            mount_paths.insert(format!("blob:{blob_id}"), b.mount_path.clone());
        }
    }
    let mut env_vars = sub.env_vars.clone();
    env_vars.insert("ANNEAL_TIER3_CACHE_FORMAT".to_string(), "v1".to_string());
    if sub.omit_root_cargo_toml {
        env_vars.insert("ANNEAL_OMIT_ROOT_CARGO_TOML".to_string(), "1".to_string());
    }
    if sub.disable_lean_elab {
        env_vars.insert("ANNEAL_DISABLE_LEAN_ELAB".to_string(), "1".to_string());
    }
    let input = DigestInput {
        schema_version: manifest.schema_version,
        cas_epoch: manifest.cas_epoch,
        node_id: format!("tier3:{base_slot_id}"),
        file_merkle_hashes: BTreeMap::new(),
        upstream_digests,
        mount_paths,
        argv: sub.command.clone(),
        env_vars,
        target_arch: arch,
    };
    Ok(CacheKeyDigest::compute(&input)?)
}

fn merkle_map_for_selectors(entries: &[TreeEntry], selectors: &[String]) -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    if selectors.is_empty() {
        map.insert("*".to_string(), merkle_hash_entries(entries));
        return map;
    }
    for sel in selectors {
        let matched: Vec<TreeEntry> = entries
            .iter()
            .filter(|e| path_matches_selector(&e.path, sel))
            .cloned()
            .collect();
        map.insert(sel.clone(), merkle_hash_entries(&matched));
    }
    map
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn needs_sub_sandboxes_scopes_action_digest_to_listed_slots_only() {
        let toml = r#"
schema_version = 2
cas_epoch = 1

[repo]
slug = "google/anneal"
id = "1470611610"

[tcb]
owner_user_ids = [1001]

[envs.anneal-verify]
dockerfile = "envs/anneal-verify.Dockerfile"

[stage1.ws_bundle]
id = "ws-bundle"
env = "anneal-verify"
max_total_bytes = 4294967296

[[stage1.ws_bundle.sub_sandboxes]]
id = "slot-a"
key_inputs = ["a/**"]
read_inputs = ["a/**"]
max_artifact_bytes = 1048576
command = ["/bin/true"]

[[stage1.ws_bundle.sub_sandboxes]]
id = "slot-b"
key_inputs = ["b/**"]
read_inputs = ["b/**"]
max_artifact_bytes = 1048576
command = ["/bin/true"]

[[checks]]
id = "only-slot-a"
env = "anneal-verify"
needs_ws_bundle = true
needs_sub_sandboxes = ["slot-a"]
input_paths = ["c/**"]
command = ["/bin/true"]

[[checks]]
id = "all-slots"
env = "anneal-verify"
needs_ws_bundle = true
input_paths = ["c/**"]
command = ["/bin/true"]
"#;
        let (manifest, dag) = ManifestV2::parse_and_validate(toml).unwrap();
        let mk_entry = |path: &str, oid_char: char| TreeEntry {
            mode: "100644".to_string(),
            obj_type: "blob".to_string(),
            oid: oid_char.to_string().repeat(40),
            path: path.to_string(),
        };
        let entries_v1 = vec![
            mk_entry("envs/anneal-verify.Dockerfile", '1'),
            mk_entry("a/file.rs", 'a'),
            mk_entry("b/file.rs", 'b'),
            mk_entry("c/file.rs", 'c'),
        ];
        // Change ONLY `b/file.rs` (slot-b), leaving `a/file.rs` (slot-a) and
        // `c/file.rs` untouched.
        let entries_v2 = vec![
            mk_entry("envs/anneal-verify.Dockerfile", '1'),
            mk_entry("a/file.rs", 'a'),
            mk_entry("b/file.rs", 'f'),
            mk_entry("c/file.rs", 'c'),
        ];

        let d1 = compute_dag_digests(&manifest, &dag, &entries_v1).unwrap();
        let d2 = compute_dag_digests(&manifest, &dag, &entries_v2).unwrap();

        assert_eq!(d1.sub_sandbox_digests["slot-a"], d2.sub_sandbox_digests["slot-a"]);
        assert_ne!(d1.sub_sandbox_digests["slot-b"], d2.sub_sandbox_digests["slot-b"]);

        // `only-slot-a` lists `needs_sub_sandboxes = ["slot-a"]`, so changing
        // `slot-b` MUST NOT invalidate it!
        assert_eq!(d1.check_digests["only-slot-a"], d2.check_digests["only-slot-a"]);
        // `all-slots` has `needs_ws_bundle = true` with empty
        // `needs_sub_sandboxes`, so changing `slot-b` DOES invalidate it!
        assert_ne!(d1.check_digests["all-slots"], d2.check_digests["all-slots"]);
    }

    #[test]
    fn tier3_base_cache_key_is_stable_across_source_edits_but_tracks_env_and_blobs() {
        let toml = r#"
schema_version = 2
cas_epoch = 1

[repo]
slug = "google/anneal"
id = "1470611610"

[tcb]
owner_user_ids = [1001]

[envs.anneal-verify]
dockerfile = "envs/anneal-verify.Dockerfile"

[data_blobs.vendor-crates]
mount_path = "/opt/anneal-cargo-vendor"
input_paths = ["Cargo.lock", "Cargo.toml"]

[stage1.ws_bundle]
id = "ws-bundle"
env = "anneal-verify"
data_blobs = ["vendor-crates"]
max_total_bytes = 4294967296

[[stage1.ws_bundle.sub_sandboxes]]
id = "anneal-ws-nextest-archive-v1"
key_inputs = ["trusted/**"]
read_inputs = ["trusted/**"]
base_cache_slot = "anneal-ws-rust-target-base-v1"
max_artifact_bytes = 2147483648
disable_lean_elab = true
command = ["python3", "-I", "-B", "/work/ci/checks/ws_build.py", "--sub-sandbox", "anneal-ws-nextest-archive-v1"]

[[checks]]
id = "ws-test"
env = "anneal-verify"
needs_ws_bundle = true
input_paths = ["trusted/**"]
command = ["/bin/true"]
"#;
        let (manifest, dag) = ManifestV2::parse_and_validate(toml).unwrap();
        let ws = manifest.stage1.ws_bundle.as_ref().unwrap();
        let sub = &ws.sub_sandboxes[0];
        let mk_entry = |path: &str, oid_char: char| TreeEntry {
            mode: "100644".to_string(),
            obj_type: "blob".to_string(),
            oid: oid_char.to_string().repeat(40),
            path: path.to_string(),
        };
        let base_entries = vec![
            mk_entry("envs/anneal-verify.Dockerfile", '1'),
            mk_entry("Cargo.toml", '2'),
            mk_entry("Cargo.lock", '3'),
            mk_entry("trusted/lib.rs", 'a'),
        ];
        let src_edited_entries = vec![
            mk_entry("envs/anneal-verify.Dockerfile", '1'),
            mk_entry("Cargo.toml", '2'),
            mk_entry("Cargo.lock", '3'),
            mk_entry("trusted/lib.rs", 'b'),
        ];
        let lock_edited_entries = vec![
            mk_entry("envs/anneal-verify.Dockerfile", '1'),
            mk_entry("Cargo.toml", '2'),
            mk_entry("Cargo.lock", '9'),
            mk_entry("trusted/lib.rs", 'b'),
        ];

        let d_base = compute_dag_digests(&manifest, &dag, &base_entries).unwrap();
        let d_src = compute_dag_digests(&manifest, &dag, &src_edited_entries).unwrap();
        let d_lock = compute_dag_digests(&manifest, &dag, &lock_edited_entries).unwrap();

        let k_base = compute_tier3_base_cache_key(
            &manifest,
            ws,
            sub,
            "anneal-ws-rust-target-base-v1",
            &d_base.env_digests,
            &d_base.blob_digests,
        )
        .unwrap();
        let k_src = compute_tier3_base_cache_key(
            &manifest,
            ws,
            sub,
            "anneal-ws-rust-target-base-v1",
            &d_src.env_digests,
            &d_src.blob_digests,
        )
        .unwrap();
        let k_lock = compute_tier3_base_cache_key(
            &manifest,
            ws,
            sub,
            "anneal-ws-rust-target-base-v1",
            &d_lock.env_digests,
            &d_lock.blob_digests,
        )
        .unwrap();

        // Tier-2 exact key changes on source edit; Tier-3 key stays stable.
        assert_ne!(
            d_base.sub_sandbox_digests["anneal-ws-nextest-archive-v1"],
            d_src.sub_sandbox_digests["anneal-ws-nextest-archive-v1"]
        );
        assert_eq!(k_base, k_src);
        // Changing Cargo.lock invalidates vendor-crates and therefore Tier-3.
        assert_ne!(k_src, k_lock);
    }
}
