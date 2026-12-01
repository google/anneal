// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Multi-tier `L0`–`L3` claim verification cache (`ClaimCache`).

use std::{
    collections::BTreeMap,
    fs,
    io::Write,
    path::{Path, PathBuf},
};

use serde::{Deserialize, Serialize};

use super::config::ResolvedUnit;
use crate::{
    core::{Failure, sha256_bytes},
    sys_util::SafeFs,
};

const CACHE_SCHEMA_VERSION: u32 = 1;
const MAX_CACHE_ENTRY_BYTES: u64 = 16 * 1024 * 1024;

/// Verifier toolchain digests incorporated into `L3` cache keys.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ToolFingerprint {
    pub capture_sha256: String,
    pub lean_id: String,
    pub sysroot_id: Option<String>,
    pub prebuilt_id: Option<String>,
}

/// Hierarchical `L0`–`L3` digests binding a verification receipt.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClaimCacheKey {
    /// `L0`: unit identity, manifest digest, scope, and proof decl names.
    pub l0_unit: String,
    /// `L1`: normalized Cargo `rustc` invocation flags and env bindings.
    pub l1_invocation: String,
    /// `L2`: content SHA-256 of Rust and Lean inputs (`source_files`, specs,
    /// proofs, `spec_closure`).
    pub l2_inputs: String,
    /// `L3`: verifier tool binaries, prebuilt bundle, and unstable allowlist.
    pub l3_toolchain: String,
    /// Combined SHA-256 over `l0_unit`..`l3_toolchain`.
    pub composite: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
struct CachedClaimEntry {
    schema_version: u32,
    unit_name: String,
    key: ClaimCacheKey,
    receipt: serde_json::Value,
}

/// Disk-backed `L0`–`L3` claim cache rooted under a private directory.
#[derive(Debug, Clone)]
pub struct ClaimCache {
    root: PathBuf,
}

impl ClaimCache {
    /// Resolve default claim-cache root from environment variables.
    pub fn default_root(fallback_workspace: &Path) -> PathBuf {
        if let Some(dir) = std::env::var_os("ANNEAL_CLAIM_CACHE_DIR").filter(|v| !v.is_empty()) {
            return PathBuf::from(dir);
        }
        if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|v| !v.is_empty()) {
            return PathBuf::from(xdg).join("anneal").join("claim-cache");
        }
        if let Some(home) = std::env::var_os("HOME").filter(|v| !v.is_empty()) {
            return PathBuf::from(home).join(".cache").join("anneal").join("claim-cache");
        }
        fallback_workspace.join("target").join(".anneal-claim-cache")
    }

    pub fn new(root: PathBuf) -> Self {
        Self { root }
    }

    /// Look up a cached passing receipt; corrupt or mismatched entries miss.
    pub fn get(&self, unit_name: &str, key: &ClaimCacheKey) -> Option<serde_json::Value> {
        let path = self.entry_path(unit_name, &key.composite);
        let raw = SafeFs::read_regular_string_capped(&path, MAX_CACHE_ENTRY_BYTES, "cache").ok()?;
        let entry: CachedClaimEntry = serde_json::from_str(&raw).ok()?;
        if entry.schema_version != CACHE_SCHEMA_VERSION
            || entry.unit_name != unit_name
            || entry.key != *key
        {
            return None;
        }
        if entry.receipt.get("status").and_then(|v| v.as_str()) != Some("verified") {
            return None;
        }
        Some(entry.receipt)
    }

    /// Persist a passing verification receipt atomically under `0o700` dirs.
    pub fn put(
        &self,
        unit_name: &str,
        key: &ClaimCacheKey,
        receipt: &serde_json::Value,
    ) -> Result<(), Failure> {
        if receipt.get("status").and_then(|v| v.as_str()) != Some("verified") {
            return Ok(());
        }
        let dir = self.root.join("v1");
        SafeFs::create_dir_mode(&self.root, 0o700, "cache")?;
        SafeFs::create_dir_mode(&dir, 0o700, "cache")?;
        let dst = self.entry_path(unit_name, &key.composite);
        let entry = CachedClaimEntry {
            schema_version: CACHE_SCHEMA_VERSION,
            unit_name: unit_name.to_owned(),
            key: key.clone(),
            receipt: receipt.clone(),
        };
        let bytes = serde_json::to_vec_pretty(&entry).map_err(|e| {
            Failure::operational("cache", format!("cannot encode cache entry: {e}"))
        })?;
        let name = dst.file_name().and_then(|s| s.to_str()).unwrap_or("claim.json");
        let (guard, mut file) = SafeFs::create_unique_temp(&dir, name, "cache")?;
        file.write_all(&bytes).map_err(|e| {
            Failure::operational("cache", format!("cannot write {}: {e}", dst.display()))
        })?;
        file.flush().map_err(|e| {
            Failure::operational("cache", format!("cannot flush {}: {e}", dst.display()))
        })?;
        drop(file);
        fs::rename(guard.path(), &dst).map_err(|e| {
            Failure::operational("cache", format!("cannot commit {}: {e}", dst.display()))
        })?;
        guard.disarm();
        Ok(())
    }

    fn entry_path(&self, unit_name: &str, composite: &str) -> PathBuf {
        let unit_tag = &sha256_bytes(unit_name.as_bytes())[..16];
        self.root.join("v1").join(format!("{unit_tag}-{composite}.json"))
    }
}

/// Compute `L0`–`L3` composite cache key from unit inputs and tool fingerprint.
pub fn compute_claim_key(
    unit: &ResolvedUnit,
    manifest_sha256: Option<&str>,
    tools: &ToolFingerprint,
    extra_unstable: &[String],
) -> Result<ClaimCacheKey, Failure> {
    let l0_json = serde_json::json!({
        "unit": unit.name,
        "manifest_sha256": manifest_sha256,
        "scope": unit.request_json["scope"],
        "specification": unit.request_json["proof"]["specification"],
        "theorem": unit.request_json["proof"]["theorem"],
    });
    let l0_unit = sha256_bytes(l0_json.to_string().as_bytes());

    let inv = &unit.joined.invocation;
    let l1_json = serde_json::json!({
        "crate_name": inv.crate_name,
        "crate_types": inv.crate_types,
        "is_test": inv.is_test,
        "edition": unit.request_json["compilation"]["edition"],
        "target": unit.request_json["compilation"]["target"],
        "panic": unit.request_json["compilation"]["panic"],
        "overflow_checks": unit.request_json["compilation"]["overflow_checks"],
        "cfg": unit.request_json["compilation"]["cfg"],
        "env": unit.request_json["compilation"]["env"],
        "externs": inv.externs,
        "remap_path_prefixes": inv.remap_path_prefixes,
        "unstable_flags": inv.unstable_flags,
        "codegen_flags": inv.codegen_flags,
    });
    let l1_invocation = sha256_bytes(l1_json.to_string().as_bytes());

    let mut rust_digests = BTreeMap::new();
    let src_root = Path::new(
        unit.request_json["compilation"]["source_root"]
            .as_str()
            .ok_or_else(|| Failure::operational("cache", "missing compilation.source_root"))?,
    );
    let src_files = unit.request_json["compilation"]["source_files"]
        .as_array()
        .ok_or_else(|| Failure::operational("cache", "missing compilation.source_files"))?;
    for rel_val in src_files {
        let rel = rel_val
            .as_str()
            .ok_or_else(|| Failure::operational("cache", "non-string source_file entry"))?;
        let sha = SafeFs::sha256_file(&src_root.join(rel), "cache")?;
        rust_digests.insert(rel.to_owned(), sha);
    }

    let proof_root_raw = unit.request_json["proof"]["source_root"].as_str().unwrap_or(".");
    let proof_root = if Path::new(proof_root_raw).is_absolute() {
        PathBuf::from(proof_root_raw)
    } else {
        unit.base_dir.join(proof_root_raw)
    };
    let mut lean_digests = BTreeMap::new();
    if let Some(sources) = unit.request_json["proof"]["sources"].as_array() {
        for s in sources {
            let p = s["path"]
                .as_str()
                .ok_or_else(|| Failure::operational("cache", "missing proof source path"))?;
            let sha = SafeFs::sha256_file(&proof_root.join(p), "cache")?;
            lean_digests.insert(p.to_owned(), sha);
        }
    }
    let spec_closure_sha = if let Some(sc) = unit.request_json["proof"]["spec_closure"].as_str() {
        Some(SafeFs::sha256_file(&proof_root.join(sc), "cache")?)
    } else {
        None
    };

    let l2_json = serde_json::json!({
        "rust": rust_digests,
        "lean": lean_digests,
        "spec_closure": spec_closure_sha,
    });
    let l2_inputs = sha256_bytes(l2_json.to_string().as_bytes());

    let mut allowed: Vec<String> =
        unit.allow_unstable_features.iter().chain(extra_unstable.iter()).cloned().collect();
    allowed.sort();
    allowed.dedup();
    let l3_json = serde_json::json!({
        "tools": tools,
        "allow_unstable_features": allowed,
    });
    let l3_toolchain = sha256_bytes(l3_json.to_string().as_bytes());

    let composite_json = serde_json::json!({
        "l0": l0_unit,
        "l1": l1_invocation,
        "l2": l2_inputs,
        "l3": l3_toolchain,
    });
    let composite = sha256_bytes(composite_json.to_string().as_bytes());

    Ok(ClaimCacheKey { l0_unit, l1_invocation, l2_inputs, l3_toolchain, composite })
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::cargo_passthrough::{
        joiner::{CargoArtifact, CargoProfile, CargoTarget, JoinedTarget},
        recorder::{CargoRustcInvocation, RECORD_SCHEMA_ID, RECORD_SCHEMA_VERSION},
    };

    fn dummy_unit(dir: &Path) -> ResolvedUnit {
        fs::create_dir_all(dir.join("src")).unwrap();
        fs::write(dir.join("src/lib.rs"), "pub fn f() -> u8 { 1 }\n").unwrap();
        fs::write(dir.join("Spec.lean"), "-- spec\n").unwrap();
        let request_json = serde_json::json!({
            "schema_version": 1,
            "compilation": {
                "source_root": dir,
                "crate_root": "src/lib.rs",
                "crate_name": "demo",
                "crate_type": "lib",
                "panic": "unwind",
                "overflow_checks": true,
                "edition": "2024",
                "target": "x86_64-unknown-linux-gnu",
                "cfg": [],
                "env": {},
                "source_files": ["src/lib.rs"]
            },
            "scope": { "kind": "crate", "excluded_traits": [] },
            "proof": {
                "source_root": ".",
                "specification": "Spec.specs",
                "theorem": "Proof.verify",
                "sources": [{"module": "Spec", "path": "Spec.lean", "role": "specification"}]
            }
        });
        let inv = CargoRustcInvocation {
            schema: RECORD_SCHEMA_ID.to_owned(),
            schema_version: RECORD_SCHEMA_VERSION,
            rustc_path: PathBuf::from("rustc"),
            cwd: Some(dir.to_path_buf()),
            crate_name: "demo".to_owned(),
            crate_root: PathBuf::from("src/lib.rs"),
            crate_types: vec!["lib".to_owned()],
            is_test: false,
            edition: Some("2024".to_owned()),
            target: None,
            panic: None,
            overflow_checks: None,
            metadata_hash: None,
            extra_filename: None,
            out_dir: None,
            sysroot: None,
            emit: vec![],
            cfgs: vec![],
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
        };
        let art = CargoArtifact {
            package_id: "demo#0.1".to_owned(),
            manifest_path: dir.join("Cargo.toml"),
            target: CargoTarget {
                name: "demo".to_owned(),
                kind: vec!["lib".to_owned()],
                crate_types: vec!["lib".to_owned()],
                src_path: dir.join("src/lib.rs"),
                edition: "2024".to_owned(),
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
        ResolvedUnit {
            name: "demo".to_owned(),
            base_dir: dir.to_path_buf(),
            request_json,
            allow_unstable_features: vec![],
            joined: JoinedTarget { artifact: art, invocation: inv, build_script: None },
        }
    }

    #[test]
    fn cache_invalidates_on_lean_and_rust_edits() {
        let dir = tempfile::tempdir().unwrap();
        let cache = ClaimCache::new(dir.path().join("cache"));
        let unit = dummy_unit(dir.path());
        let tools = ToolFingerprint {
            capture_sha256: "cap".to_owned(),
            lean_id: "lean".to_owned(),
            sysroot_id: None,
            prebuilt_id: None,
        };
        let k1 = compute_claim_key(&unit, None, &tools, &[]).unwrap();
        let receipt = serde_json::json!({ "schema_version": 1, "status": "verified" });
        cache.put("demo", &k1, &receipt).unwrap();
        assert_eq!(cache.get("demo", &k1).unwrap()["status"], "verified");

        fs::write(dir.path().join("Spec.lean"), "-- changed spec\n").unwrap();
        let k2 = compute_claim_key(&unit, None, &tools, &[]).unwrap();
        assert_ne!(k1.l2_inputs, k2.l2_inputs);
        assert!(cache.get("demo", &k2).is_none());

        fs::write(dir.path().join("src/lib.rs"), "pub fn f() -> u8 { 2 }\n").unwrap();
        let k3 = compute_claim_key(&unit, None, &tools, &[]).unwrap();
        assert_ne!(k2.l2_inputs, k3.l2_inputs);
    }
}
