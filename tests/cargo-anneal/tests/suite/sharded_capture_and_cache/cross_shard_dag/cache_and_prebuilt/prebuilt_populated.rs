// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Step 7 (part 2) and standalone regression tests for populated
//! `--prebuilt-dir` bundles: read-only / cache-less execution, disk-cache
//! precedence, fail-closed integrity and metadata checks, and deterministic
//! selection of current-revision entries from
//! [`anneal_testkit::SharedOleanCache`].

use std::collections::BTreeSet;

use sha2::{Digest, Sha256};

use super::*;

/// Builds a real populated `--prebuilt-dir` bundle from `populated_cache`
/// and verifies zero bundled modules compile into a fresh cache.
pub(super) fn check_populated_prebuilt_bundle(
    staged: &anneal_testkit::StagedWorkspace,
    proof_dir: &Path,
    manifest_path: &Path,
    plan_path: &Path,
    populated_cache: &Path,
) {
    // Build a real populated `--prebuilt-dir` bundle containing the bundled
    // `Trusted.*`, `Anneal.*`, and inspector entries from `populated_cache`
    // (excluding crate-local `Captured`/`Proof` shards that have pre-edit and
    // post-edit versions), and verify against a fresh empty `--olean-cache-dir`
    // that none of the bundle's modules are recompiled or written to disk.
    let populated_bundle = staged.root_dir().join("prebuilt-populated");
    fs::create_dir_all(&populated_bundle).unwrap();
    let mut bundle_entries = Vec::new();
    let mut bundled_keys = std::collections::BTreeSet::new();
    let v2_root = populated_cache.join("v2");
    let mut entry_dirs: Vec<PathBuf> = fs::read_dir(&v2_root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.join("metadata.json").is_file())
        .collect();
    entry_dirs.sort();
    for entry_dir in entry_dirs {
        let key_name = entry_dir.file_name().unwrap().to_string_lossy().into_owned();
        let meta: serde_json::Value =
            serde_json::from_slice(&fs::read(entry_dir.join("metadata.json")).unwrap()).unwrap();
        let kind = meta["input"]["kind"].as_str().unwrap();
        let module = meta["input"]["module"].as_str().unwrap();
        let is_bundled = kind == "inspector"
            || module == "Trusted"
            || module.starts_with("Trusted.")
            || module == "Anneal"
            || module.starts_with("Anneal.");
        if !is_bundled {
            continue;
        }
        bundled_keys.insert(key_name.clone());
        let mut entry_obj = meta["input"].as_object().unwrap().clone();
        let mut new_parts = Vec::new();
        for part in meta["parts"].as_array().unwrap() {
            let rel_src = part["path"].as_str().unwrap();
            let rel_dst = format!("{key_name}/{rel_src}");
            let dst = populated_bundle.join(&rel_dst);
            fs::create_dir_all(dst.parent().unwrap()).unwrap();
            fs::copy(entry_dir.join(rel_src), &dst).unwrap();
            new_parts.push(json!({
                "suffix": part["suffix"],
                "path": rel_dst,
                "sha256": part["sha256"],
            }));
        }
        entry_obj.insert("parts".to_owned(), serde_json::Value::Array(new_parts));
        bundle_entries.push(serde_json::Value::Object(entry_obj));
    }
    assert!(
        bundle_entries.iter().any(|e| e["kind"] == "inspector"),
        "expected inspector entry in populated bundle: {bundle_entries:?}"
    );
    fs::write(
        populated_bundle.join("manifest.json"),
        serde_json::to_vec(&json!({
            "schema_version": 2,
            "entries": bundle_entries,
        }))
        .unwrap(),
    )
    .unwrap();
    let fresh_cache = staged.root_dir().join("fresh-olean-cache");
    let populated_inv = with_host_cargo_env(
        staged,
        verify_invocation(&[
            OsStr::new("--manifest-path"),
            manifest_path.as_os_str(),
            OsStr::new("--proof-dir"),
            proof_dir.as_os_str(),
            OsStr::new("--shard-min-bodies"),
            OsStr::new("2"),
            OsStr::new("--shard-max-bodies"),
            OsStr::new("2"),
            OsStr::new("--verify-shard-plan"),
            plan_path.as_os_str(),
            OsStr::new("--olean-cache-dir"),
            fresh_cache.as_os_str(),
            OsStr::new("--prebuilt-dir"),
            populated_bundle.as_os_str(),
        ]),
    );
    let populated_run = run_verify_inv(staged, &populated_inv);
    expect_verified(&populated_run, "crate_verified", true);
    let fresh_v2 = fresh_cache.join("v2");
    for key in &bundled_keys {
        assert!(
            !fresh_v2.join(key).exists(),
            "bundled entry {key} must hit --prebuilt-dir rather than compiling into fresh disk cache"
        );
    }
}
/// Canonical compiler flags encoded in `cargo-anneal verify` `Trusted.*`
/// and inspector `.olean` cache keys (`canonical_compile_flags(false)`).
const VERIFY_CACHE_FLAGS: &[&str] =
    &["-j1", "-t0", "-DElab.async=false", "-Ddebug.skipKernelTC=false"];

/// Canonical compiler flags encoded in `cargo-anneal verify` bundled `Anneal.*`
/// theory `.olean` cache keys (`canonical_compile_flags(true)`).
const VERIFY_THEORY_CACHE_FLAGS: &[&str] =
    &["-j1", "-t0", "-DElab.async=false", "-Ddebug.skipKernelTC=false", "-DwarningAsError=true"];

/// Extra `Anneal.*` theory root required by [`Pop::warm`]'s minimal crate
/// fixture (all embedded inspectors and `Trusted.*` modules are also included).
const POP_WARM_THEORY_ROOTS: &[(&str, &str)] = &[("module", "Anneal.MirWp.Core")];

/// Returns `true` iff `name` is a completed 64-lowercase-hex `v2` cache-key
/// directory name, skipping in-progress `.tmp-*` staging directories and
/// `*.lock` flock files.
fn is_v2_cache_key_dir(name: &str) -> bool {
    name.len() == 64 && name.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

/// Returns `true` iff `module` belongs to the bundled `Trusted.*` or
/// `Anneal.*` library namespaces.
fn is_bundled_module(module: &str) -> bool {
    matches!(module, "Trusted" | "Anneal")
        || module.starts_with("Trusted.")
        || module.starts_with("Anneal.")
}

/// Maps every embedded inspector and bundled Lean module `(kind, module)` in
/// the current `cargo-anneal` binary to its `(source_sha256, is_module)`.
fn expected_bundled_sources() -> BTreeMap<(String, String), (String, bool)> {
    let mut out = BTreeMap::new();
    for &(rel, src) in cargo_anneal::EMBEDDED_BUNDLE_SOURCES {
        let slot = if rel == "trusted/audit/TrustedBoundary.lean" {
            Some(("inspector".to_owned(), "TrustedBoundary".to_owned()))
        } else if let Some(sub) = rel
            .strip_prefix("trusted/audit/TrustedBoundary/")
            .and_then(|s| s.strip_suffix(".lean"))
        {
            Some(("inspector".to_owned(), format!("TrustedBoundary.{sub}")))
        } else if rel == "trusted/audit/SpecPreflight.lean" {
            Some(("inspector".to_owned(), "SpecPreflight".to_owned()))
        } else {
            rel.strip_prefix("trusted/lean/")
                .and_then(|s| s.strip_suffix(".lean"))
                .map(|s| ("module".to_owned(), s.replace('/', ".")))
        };
        if let Some(slot) = slot {
            let bytes = src.as_bytes();
            out.insert(
                slot,
                (
                    cargo_anneal::sha256_bytes(bytes),
                    cargo_anneal::source_starts_with_module_keyword(bytes),
                ),
            );
        }
    }
    let theory =
        cargo_anneal::bundle::embedded_theory_bundle().expect("embedded theory bundle must verify");
    for m in theory.modules {
        if let Some(rest) = m.path.strip_prefix("theory/").and_then(|s| s.strip_suffix(".lean")) {
            let bytes = m.content.as_bytes();
            out.insert(
                ("module".to_owned(), rest.replace('/', ".")),
                (
                    m.sha256.to_ascii_lowercase(),
                    cargo_anneal::source_starts_with_module_keyword(bytes),
                ),
            );
        }
    }
    out
}

/// Returns lowercase SHA-256 digests of an entry's `parts` ordered by
/// `cargo_anneal::OLEAN_PARTS` (`olean`, `olean.server`, `olean.private`).
fn ordered_part_sha256s(meta: &Value) -> Option<Vec<String>> {
    let mut by_suffix = BTreeMap::new();
    for part in meta.get("parts")?.as_array()? {
        let suffix = part.get("suffix")?.as_str()?;
        let sha = part.get("sha256")?.as_str()?.to_ascii_lowercase();
        by_suffix.insert(suffix, sha);
    }
    if !by_suffix.contains_key("olean") {
        return None;
    }
    Some(
        cargo_anneal::OLEAN_PARTS
            .iter()
            .filter_map(|suffix| by_suffix.get(*suffix).cloned())
            .collect(),
    )
}

/// Mirrors `OleanCache`'s bottom-up transitive import-DAG Merkle digest
/// (`anneal-olean-transitive-v1\0`) from a cache entry's own part digests and
/// recorded direct import bindings.
fn compute_entry_transitive_sha256(part_shas: &[String], imports: &[Value]) -> Option<String> {
    let mut edges = Vec::with_capacity(imports.len());
    for imp in imports {
        edges.push((
            imp.get("module")?.as_str()?,
            imp.get("is_exported")?.as_bool()?,
            imp.get("import_all")?.as_bool()?,
            imp.get("is_meta")?.as_bool()?,
            imp.get("transitive_sha256")?.as_str()?.to_ascii_lowercase(),
        ));
    }
    edges.sort_by(|a, b| a.0.cmp(b.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)).then(a.3.cmp(&b.3)));

    let mut h = Sha256::new();
    h.update(b"anneal-olean-transitive-v1\0");
    h.update((part_shas.len() as u64).to_le_bytes());
    for sha in part_shas {
        h.update((sha.len() as u64).to_le_bytes());
        h.update(sha.as_bytes());
    }
    h.update((edges.len() as u64).to_le_bytes());
    for (module, is_exported, import_all, is_meta, dep_transitive) in &edges {
        h.update((module.len() as u64).to_le_bytes());
        h.update(module.as_bytes());
        h.update([u8::from(*is_exported), u8::from(*import_all), u8::from(*is_meta)]);
        h.update((dep_transitive.len() as u64).to_le_bytes());
        h.update(dep_transitive.as_bytes());
    }
    Some(format!("{:x}", h.finalize()))
}

struct WarmEntry {
    key: String,
    dir: PathBuf,
    raw: Vec<u8>,
    meta: Value,
    part_shas: Vec<String>,
    transitive_sha: String,
}

/// Selects the exact current-revision bundled cache entries under `v2_dir`
/// matching `lean_sha`, `sysroot_sha`, `expected_flags`, `expected_sources`,
/// and transitive bundled import digests, ignoring `.tmp-*` staging folders,
/// lockfiles, symlinks, and stale entries from other revisions or flags.
fn select_warm_entries(
    v2_dir: &Path,
    lean_sha: &str,
    sysroot_sha: &str,
    expected_flags: &[&str],
    expected_sources: &BTreeMap<(String, String), (String, bool)>,
    roots: &[(&str, &str)],
) -> Vec<WarmEntry> {
    struct Candidate {
        key: String,
        slot: (String, String),
        dir: PathBuf,
        raw: Vec<u8>,
        meta: Value,
        part_shas: Vec<String>,
    }

    let mut pending = Vec::new();
    for entry in fs::read_dir(v2_dir).unwrap().flatten() {
        let name = entry.file_name();
        let Some(key) = name.to_str() else { continue };
        if !is_v2_cache_key_dir(key) {
            continue;
        }
        let dir = entry.path();
        let Ok(dir_meta) = fs::symlink_metadata(&dir) else { continue };
        if dir_meta.file_type().is_symlink() || !dir_meta.is_dir() {
            continue;
        }
        let Ok(raw) = fs::read(dir.join("metadata.json")) else { continue };
        let Ok(meta) = serde_json::from_slice::<Value>(&raw) else { continue };
        if meta.get("schema_version").and_then(Value::as_u64) != Some(2)
            || meta.get("cache_key").and_then(Value::as_str) != Some(key)
        {
            continue;
        }
        let Some(input) = meta.get("input") else { continue };
        if !input
            .get("lean_sha256")
            .and_then(Value::as_str)
            .is_some_and(|s| s.eq_ignore_ascii_case(lean_sha))
            || !input
                .get("sysroot_manifest_sha256")
                .and_then(Value::as_str)
                .is_some_and(|s| s.eq_ignore_ascii_case(sysroot_sha))
        {
            continue;
        }
        let (Some(kind), Some(md)) = (
            input.get("kind").and_then(Value::as_str),
            input.get("module").and_then(Value::as_str),
        ) else {
            continue;
        };
        let mod_expected_flags =
            if kind == "module" && (md == "Anneal" || md.starts_with("Anneal.")) {
                VERIFY_THEORY_CACHE_FLAGS
            } else {
                expected_flags
            };
        let flags_match = input.get("flags").and_then(Value::as_array).is_some_and(|fs| {
            fs.len() == mod_expected_flags.len()
                && fs
                    .iter()
                    .zip(mod_expected_flags)
                    .all(|(v, expected)| v.as_str() == Some(*expected))
        });
        if !flags_match {
            continue;
        }
        let slot = (kind.to_owned(), md.to_owned());
        let Some((expected_src_sha, expected_is_module)) = expected_sources.get(&slot) else {
            continue;
        };
        if !input
            .get("source_sha256")
            .and_then(Value::as_str)
            .is_some_and(|s| s.eq_ignore_ascii_case(expected_src_sha))
            || input.get("is_module").and_then(Value::as_bool) != Some(*expected_is_module)
        {
            continue;
        }
        let Some(part_shas) = ordered_part_sha256s(&meta) else { continue };
        if !input.get("imports").is_some_and(Value::is_array) {
            continue;
        }
        pending.push(Candidate { key: key.to_owned(), slot, dir, raw, meta, part_shas });
    }
    pending.sort_by(|a, b| a.key.cmp(&b.key));

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum ImportStatus {
        Ready,
        Pending,
        Stale,
    }

    let mut resolved: BTreeMap<(String, String), WarmEntry> = BTreeMap::new();
    loop {
        let mut progress = false;
        let mut next_pending = Vec::new();
        for cand in pending {
            let imports = cand.meta["input"]["imports"].as_array().unwrap();
            let mut status = ImportStatus::Ready;
            for imp in imports {
                let Some(imp_mod) = imp.get("module").and_then(Value::as_str) else {
                    status = ImportStatus::Stale;
                    break;
                };
                let dep_kind = if is_bundled_module(imp_mod) {
                    "module"
                } else if cand.slot.0 == "inspector" && imp_mod.starts_with("TrustedBoundary.") {
                    "inspector"
                } else {
                    continue;
                };
                let Some(dep) = resolved.get(&(dep_kind.to_owned(), imp_mod.to_owned())) else {
                    status = ImportStatus::Pending;
                    continue;
                };
                let parts_ok =
                    imp.get("part_sha256s").and_then(Value::as_array).is_some_and(|shas| {
                        shas.len() == dep.part_shas.len()
                            && shas
                                .iter()
                                .zip(&dep.part_shas)
                                .all(|(a, b)| a.as_str().is_some_and(|s| s.eq_ignore_ascii_case(b)))
                    });
                let transitive_ok = imp
                    .get("transitive_sha256")
                    .and_then(Value::as_str)
                    .is_some_and(|s| s.eq_ignore_ascii_case(&dep.transitive_sha));
                if !parts_ok || !transitive_ok {
                    status = ImportStatus::Stale;
                    break;
                }
            }
            match status {
                ImportStatus::Stale => {}
                ImportStatus::Pending => next_pending.push(cand),
                ImportStatus::Ready => {
                    let Some(transitive_sha) =
                        compute_entry_transitive_sha256(&cand.part_shas, imports)
                    else {
                        continue;
                    };
                    if let Some(prev) = resolved.get(&cand.slot) {
                        assert_eq!(
                            prev.key, cand.key,
                            "ambiguous cache entries matched exact inputs for {:?}",
                            cand.slot
                        );
                    } else {
                        resolved.insert(
                            cand.slot,
                            WarmEntry {
                                key: cand.key,
                                dir: cand.dir,
                                raw: cand.raw,
                                meta: cand.meta,
                                part_shas: cand.part_shas,
                                transitive_sha,
                            },
                        );
                        progress = true;
                    }
                }
            }
        }
        pending = next_pending;
        if !progress {
            break;
        }
    }

    let mut reachable = BTreeSet::new();
    let mut stack: Vec<(String, String)> =
        roots.iter().map(|&(k, m)| (k.to_owned(), m.to_owned())).collect();
    while let Some(slot) = stack.pop() {
        if !reachable.insert(slot.clone()) {
            continue;
        }
        let entry = resolved.get(&slot).unwrap_or_else(|| {
            panic!("missing current-revision cache entry for {slot:?} in {}", v2_dir.display())
        });
        for imp in entry.meta["input"]["imports"].as_array().unwrap() {
            let imp_mod = imp["module"].as_str().unwrap();
            if is_bundled_module(imp_mod) {
                stack.push(("module".to_owned(), imp_mod.to_owned()));
            } else if slot.0 == "inspector" && imp_mod.starts_with("TrustedBoundary.") {
                stack.push(("inspector".to_owned(), imp_mod.to_owned()));
            }
        }
    }

    reachable.into_iter().map(|slot| resolved.remove(&slot).unwrap()).collect()
}

/// Isolated per-test workspace, verification request, disk cache, and prebuilt
/// bundle constructed by [`Pop::warm`].
///
/// Warming compiles or reuses bundled `.olean` artifacts through
/// [`anneal_testkit::SharedOleanCache::shared`] so concurrent `cargo-nextest`
/// processes avoid repeated cold compiles, then copies only the current
/// revision's DAG-verified entries into private `warm_cache` and
/// `prebuilt_dir` trees so poisoning and read-only `chmod` checks never mutate
/// the shared cache.
struct Pop {
    /// Staged temporary workspace owning the crate, proof, and cache roots.
    staged: anneal_testkit::StagedWorkspace,
    /// Path to the staged `request.json` fed to `cargo-anneal verify`.
    request_path: PathBuf,
    /// Per-test disk cache populated with the matched bundled entries.
    warm_cache: PathBuf,
    /// Per-test `--prebuilt-dir` bundle populated with the matched entries.
    prebuilt_dir: PathBuf,
}

impl Pop {
    /// Stages a minimal verified crate, warms bundled `.olean` artifacts via
    /// the shared test cache, and materializes isolated `warm_cache` and
    /// `prebuilt_dir` copies for the current revision's exact dependency DAG.
    fn warm(prefix: &str) -> (Self, Vec<Value>) {
        Self::warm_inner(prefix, true)
    }

    /// Like [`Pop::warm`], but skips populating `warm_cache` when the ambient
    /// workspace prebuilt bundle already contains `Anneal.MirWp.Core`.
    fn warm_prebuilt(prefix: &str) -> (Self, Vec<Value>) {
        Self::warm_inner(prefix, false)
    }

    fn warm_inner(prefix: &str, need_warm_cache: bool) -> (Self, Vec<Value>) {
        let st = anneal_testkit::WorkspaceBuilder::new(prefix, std::time::Duration::from_secs(600))
            .unwrap()
            .stage()
            .unwrap();
        let (cr, pd, r) = (st.work_dir().join("c"), st.work_dir().join("p"), st.root_dir());
        let (warm, pb, ep, req) =
            (r.join("warm"), r.join("pb"), r.join("ep"), st.work_dir().join("request.json"));
        for d in [&cr, &pd, &ep, &pb] {
            fs::create_dir_all(d).unwrap();
        }
        fs::write(ep.join("manifest.json"), br#"{"schema_version":2,"entries":[]}"#).unwrap();
        fs::write(cr.join("lib.rs"), "pub fn f() -> u64 { 0 }\n").unwrap();
        let sp = "@[expose] public section\nnamespace Spec\nopen Trusted.MirAst Trusted.MirSemantics\ndef specs : Specs where\n  safety := fun _ _ => True\n  property := fun _ => True\nend Spec\nend";
        let pr = "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics Anneal.MirWp\nprivate theorem wf (h : execProg (entryProgForBody Captured.program 0) 2 { args := [] } (fun _ => True)) : WellFormed (entryProgForBody Captured.program 0) { args := [] } := (wellFormed_and_spec_of_wp_base _ _ 2 _ (wpProg_of_execProg h)).1.1\npublic theorem verify : Expected.claim := by\n  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, True.intro⟩\n  intro id body found\n  match id with\n  | 0 => have h := Option.some.inj found; subst body; refine ⟨found, rfl, fun a v _ => ?_⟩; cases a with | nil => exact wf trivial | cons _ _ => cases v\n  | _ + 1 => cases found\nend Proof";
        let s = lean_module_source("public import Trusted.MirSemantics", sp);
        let p = lean_module_source("public import Expected\nimport Anneal.MirWp.Core", pr);
        fs::write(pd.join("Spec.lean"), s)
            .and_then(|()| fs::write(pd.join("Proof.lean"), p))
            .unwrap();
        let req_json = json!({
            "schema_version": 1,
            "compilation": {
                "source_root": cr,
                "crate_root": "lib.rs",
                "crate_name": "p",
                "edition": "2024",
                "cfg": [],
                "source_files": ["lib.rs"]
            },
            "scope": { "kind": "crate" },
            "proof": {
                "source_root": pd,
                "sources": [
                    { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                    { "module": "Proof", "path": "Proof.lean", "role": "proof" }
                ]
            }
        });
        fs::write(&req, serde_json::to_vec(&req_json).unwrap()).unwrap();
        let ctx = Self {
            staged: st,
            request_path: req,
            warm_cache: warm.clone(),
            prebuilt_dir: pb.clone(),
        };
        // Fast path under CI / installed bundles: seed bundled entries except
        // `Anneal.MirWp.Core` directly from `workspace_tools().prebuilt_dir`,
        // then compile only `Anneal.MirWp.Core` into the private `warm` disk
        // cache so its real Merkle-keyed disk entry exists for poisoning checks
        // without cold-compiling the entire `Trusted.*` / inspector DAG.
        if let Some(sys_pb) = &workspace_tools().prebuilt_dir
            && let Ok(raw_manifest) = fs::read(sys_pb.join("manifest.json"))
            && let Ok(parsed) = serde_json::from_slice::<Value>(&raw_manifest)
            && let Some(sys_entries) = parsed.get("entries").and_then(Value::as_array)
            && sys_entries.iter().any(|e| e["module"] == "Trusted.MirSemantics")
        {
            if !need_warm_cache && sys_entries.iter().any(|e| e["module"] == "Anneal.MirWp.Core") {
                for entry in sys_entries {
                    for pt in entry["parts"].as_array().unwrap() {
                        let rel = pt["path"].as_str().unwrap();
                        let dst = pb.join(rel);
                        if let Some(parent) = dst.parent() {
                            fs::create_dir_all(parent).unwrap();
                        }
                        fs::copy(sys_pb.join(rel), &dst).unwrap();
                    }
                }
                ctx.write(sys_entries);
                return (ctx, sys_entries.clone());
            }
            let seed_pb = ctx.staged.root_dir().join("seed-pb");
            fs::create_dir_all(&seed_pb).unwrap();
            let mut entries = Vec::new();
            for entry in sys_entries {
                if entry["module"] == "Anneal.MirWp.Core" {
                    continue;
                }
                for pt in entry["parts"].as_array().unwrap() {
                    let rel = pt["path"].as_str().unwrap();
                    let src = sys_pb.join(rel);
                    for dst_root in [&seed_pb, &pb] {
                        let dst = dst_root.join(rel);
                        if let Some(parent) = dst.parent() {
                            fs::create_dir_all(parent).unwrap();
                        }
                        fs::copy(&src, &dst).unwrap();
                    }
                }
                entries.push(entry.clone());
            }
            fs::write(
                seed_pb.join("manifest.json"),
                serde_json::to_vec(&json!({"schema_version": 2, "entries": entries})).unwrap(),
            )
            .unwrap();
            ctx.ok(Some(&warm), Some(&seed_pb), false);
            let mut mir_wp_core: Option<Value> = None;
            for dir_ent in fs::read_dir(warm.join("v2")).unwrap() {
                let dir_ent = dir_ent.unwrap();
                if !dir_ent.file_type().unwrap().is_dir() {
                    continue;
                }
                let meta_path = dir_ent.path().join("metadata.json");
                let Ok(raw) = fs::read(&meta_path) else {
                    continue;
                };
                let meta: Value = serde_json::from_slice(&raw).unwrap();
                if meta["input"]["module"] != "Anneal.MirWp.Core" {
                    continue;
                }
                let key = dir_ent.file_name().to_string_lossy().into_owned();
                fs::create_dir_all(pb.join(&key)).unwrap();
                let mut parts = Vec::new();
                for pt in meta["parts"].as_array().unwrap() {
                    let s = pt["path"].as_str().unwrap();
                    let dst = format!("{key}/{s}");
                    fs::copy(dir_ent.path().join(s), pb.join(&dst)).unwrap();
                    parts.push(json!({"suffix": pt["suffix"], "path": dst, "sha256": pt["sha256"]}));
                }
                let mut e = meta["input"].as_object().unwrap().clone();
                e.insert("parts".into(), Value::Array(parts));
                mir_wp_core = Some(Value::Object(e));
                break;
            }
            entries.push(
                mir_wp_core.expect("warming with seed_pb must compile Anneal.MirWp.Core into warm"),
            );
            ctx.write(&entries);
            return (ctx, entries);
        }

        let shared = anneal_testkit::SharedOleanCache::shared().ok();
        let warm_src = shared.as_ref().map(|c| c.olean_cache_dir()).unwrap_or(&warm);
        ctx.ok(Some(warm_src), Some(&ep), false);
        let lean_sha = anneal_testkit::sha256_hex(&fs::read(&workspace_tools().lean).unwrap());
        let expected_sources = expected_bundled_sources();
        let mut roots: Vec<(&str, &str)> = expected_sources
            .keys()
            .filter(|(kind, md)| {
                kind == "inspector" || md == "Trusted" || md.starts_with("Trusted.")
            })
            .map(|(kind, md)| (kind.as_str(), md.as_str()))
            .collect();
        roots.extend_from_slice(POP_WARM_THEORY_ROOTS);
        let matched = select_warm_entries(
            &warm_src.join("v2"),
            &lean_sha,
            cargo_anneal::LOCKED_SYSROOT_FOUNDATION_MANIFEST_SHA256,
            VERIFY_CACHE_FLAGS,
            &expected_sources,
            &roots,
        );
        let mut entries = Vec::new();
        for WarmEntry { key, dir, raw, meta, .. } in matched {
            fs::create_dir_all(pb.join(&key)).unwrap();
            let warm_entry = warm.join("v2").join(&key);
            if warm_src != warm.as_path() {
                fs::create_dir_all(&warm_entry).unwrap();
                fs::write(warm_entry.join("metadata.json"), &raw).unwrap();
            }
            let mut parts = Vec::new();
            for pt in meta["parts"].as_array().unwrap() {
                let s = pt["path"].as_str().unwrap();
                let dst = format!("{key}/{s}");
                fs::copy(dir.join(s), pb.join(&dst)).unwrap();
                if warm_src != warm.as_path() {
                    let wp = warm_entry.join(s);
                    fs::create_dir_all(wp.parent().unwrap()).unwrap();
                    fs::copy(dir.join(s), wp).unwrap();
                }
                parts.push(json!({"suffix": pt["suffix"], "path": dst, "sha256": pt["sha256"]}));
            }
            let mut e = meta["input"].as_object().unwrap().clone();
            e.insert("parts".into(), Value::Array(parts));
            entries.push(Value::Object(e));
        }
        ctx.write(&entries);
        (ctx, entries)
    }

    /// Overwrites `prebuilt_dir/manifest.json` with `entries`.
    fn write(&self, entries: &[Value]) {
        let b = serde_json::to_vec(&json!({"schema_version": 2, "entries": entries})).unwrap();
        fs::write(self.prebuilt_dir.join("manifest.json"), b).unwrap();
    }

    /// Builds a `cargo-anneal verify --request` invocation targeting `pb` (or
    /// `self.prebuilt_dir`) and optional disk `cache` (clearing `HOME` and
    /// `XDG_CACHE_HOME` when `None` to test cache-less execution).
    fn inv(&self, cache: Option<&Path>, pb: Option<&Path>, nr: bool) -> Invocation {
        let mut inv = verify_invocation(&[])
            .arg("--request")
            .arg(&self.request_path)
            .arg("--prebuilt-dir")
            .arg(pb.unwrap_or(&self.prebuilt_dir));
        if nr {
            inv = inv.arg("--no-rebuild-bundled");
        }
        if let Some(c) = cache {
            inv = inv.arg("--olean-cache-dir").arg(c);
        } else {
            inv = inv.env("HOME", "").env("XDG_CACHE_HOME", "");
        }
        inv
    }

    /// Runs `verify` and asserts the crate verifies cleanly.
    fn ok(&self, cache: Option<&Path>, pb: Option<&Path>, nr: bool) {
        let r = run_verify_inv(&self.staged, &self.inv(cache, pb, nr));
        expect_verified(&r, "crate_verified", true);
    }

    /// Runs `verify` against `self.prebuilt_dir` and asserts an audit failure
    /// containing `msg`.
    fn fail(&self, cache: &Path, nr: bool, msg: &str) {
        let r = run_verify_inv(&self.staged, &self.inv(Some(cache), None, nr));
        expect_failed(&r, 2, "tool_failed", Some("audit"), msg);
    }
}

fn chmod(p: &Path, m: &str) {
    assert!(std::process::Command::new("chmod").args(["-R", m]).arg(p).status().unwrap().success());
}

#[test]
fn select_warm_entries_ignores_tmp_dirs_and_newer_stale_revisions() {
    let dir = tempfile::tempdir().unwrap();
    let v2 = dir.path().join("v2");
    fs::create_dir_all(&v2).unwrap();

    let lean_sha = "1".repeat(64);
    let sysroot_sha = "2".repeat(64);
    let leaf_src_good = "a".repeat(64);
    let leaf_src_stale = "b".repeat(64);
    let top_src_good = "c".repeat(64);
    let leaf_part_good = "d".repeat(64);
    let leaf_part_stale = "e".repeat(64);
    let top_part_good = "f".repeat(64);
    let top_part_stale = "0".repeat(64);

    let mut expected = BTreeMap::new();
    expected
        .insert(("module".to_owned(), "Trusted.Leaf".to_owned()), (leaf_src_good.clone(), true));
    expected.insert(("module".to_owned(), "Trusted.Top".to_owned()), (top_src_good.clone(), true));

    let write_entry = |folder: &str, key: &str, input: Value, part_sha: &str| {
        let entry_dir = v2.join(folder);
        fs::create_dir_all(&entry_dir).unwrap();
        let meta = json!({
            "schema_version": 2,
            "cache_key": key,
            "input": input,
            "parts": [{"suffix": "olean", "path": "module.olean", "sha256": part_sha}],
        });
        fs::write(entry_dir.join("metadata.json"), serde_json::to_vec(&meta).unwrap()).unwrap();
    };

    let leaf_good_key = "11".repeat(32);
    let leaf_good_input = json!({
        "kind": "module",
        "module": "Trusted.Leaf",
        "lean_sha256": lean_sha,
        "sysroot_manifest_sha256": sysroot_sha,
        "source_sha256": leaf_src_good,
        "is_module": true,
        "flags": VERIFY_CACHE_FLAGS,
        "imports": [],
    });
    write_entry(&leaf_good_key, &leaf_good_key, leaf_good_input.clone(), &leaf_part_good);
    let leaf_good_trans =
        compute_entry_transitive_sha256(std::slice::from_ref(&leaf_part_good), &[]).unwrap();

    let top_good_key = "22".repeat(32);
    let top_good_input = json!({
        "kind": "module",
        "module": "Trusted.Top",
        "lean_sha256": lean_sha,
        "sysroot_manifest_sha256": sysroot_sha,
        "source_sha256": top_src_good,
        "is_module": true,
        "flags": VERIFY_CACHE_FLAGS,
        "imports": [{
            "module": "Trusted.Leaf",
            "is_exported": true,
            "import_all": false,
            "is_meta": false,
            "part_sha256s": [leaf_part_good],
            "transitive_sha256": leaf_good_trans,
        }],
    });
    write_entry(&top_good_key, &top_good_key, top_good_input, &top_part_good);

    // Newer decoys: in-progress `.tmp-*` staging dir, lockfile, stale source,
    // extra `-DwarningAsError=true` flag, different sysroot, and a
    // `Trusted.Top` compiled against a stale `Trusted.Leaf`.
    write_entry(".tmp-inflight", &leaf_good_key, leaf_good_input, &leaf_part_stale);
    fs::write(v2.join(format!("{leaf_good_key}.lock")), b"").unwrap();

    let leaf_stale_key = "33".repeat(32);
    write_entry(
        &leaf_stale_key,
        &leaf_stale_key,
        json!({
            "kind": "module",
            "module": "Trusted.Leaf",
            "lean_sha256": lean_sha,
            "sysroot_manifest_sha256": sysroot_sha,
            "source_sha256": leaf_src_stale,
            "is_module": true,
            "flags": VERIFY_CACHE_FLAGS,
            "imports": [],
        }),
        &leaf_part_stale,
    );
    let leaf_stale_trans =
        compute_entry_transitive_sha256(std::slice::from_ref(&leaf_part_stale), &[]).unwrap();

    let leaf_flags_key = "44".repeat(32);
    let mut warn_flags = VERIFY_CACHE_FLAGS.to_vec();
    warn_flags.push("-DwarningAsError=true");
    write_entry(
        &leaf_flags_key,
        &leaf_flags_key,
        json!({
            "kind": "module",
            "module": "Trusted.Leaf",
            "lean_sha256": lean_sha,
            "sysroot_manifest_sha256": sysroot_sha,
            "source_sha256": leaf_src_good,
            "is_module": true,
            "flags": warn_flags,
            "imports": [],
        }),
        &leaf_part_stale,
    );

    let leaf_sysroot_key = "55".repeat(32);
    write_entry(
        &leaf_sysroot_key,
        &leaf_sysroot_key,
        json!({
            "kind": "module",
            "module": "Trusted.Leaf",
            "lean_sha256": lean_sha,
            "sysroot_manifest_sha256": "9".repeat(64),
            "source_sha256": leaf_src_good,
            "is_module": true,
            "flags": VERIFY_CACHE_FLAGS,
            "imports": [],
        }),
        &leaf_part_stale,
    );

    let top_stale_dep_key = "66".repeat(32);
    write_entry(
        &top_stale_dep_key,
        &top_stale_dep_key,
        json!({
            "kind": "module",
            "module": "Trusted.Top",
            "lean_sha256": lean_sha,
            "sysroot_manifest_sha256": sysroot_sha,
            "source_sha256": top_src_good,
            "is_module": true,
            "flags": VERIFY_CACHE_FLAGS,
            "imports": [{
                "module": "Trusted.Leaf",
                "is_exported": true,
                "import_all": false,
                "is_meta": false,
                "part_sha256s": [leaf_part_stale],
                "transitive_sha256": leaf_stale_trans,
            }],
        }),
        &top_part_stale,
    );

    let selected = select_warm_entries(
        &v2,
        &lean_sha,
        &sysroot_sha,
        VERIFY_CACHE_FLAGS,
        &expected,
        &[("module", "Trusted.Top")],
    );
    let keys: Vec<&str> = selected.iter().map(|e| e.key.as_str()).collect();
    assert_eq!(keys, vec![leaf_good_key.as_str(), top_good_key.as_str()]);
}

#[test]
#[allow(non_snake_case)]
fn populated_prebuilt_supports_readonly_no_cache_and_precedes_disk__part1() {
    let (ctx, entries) = Pop::warm_prebuilt("anneal-pop-ro-p1-");
    chmod(&ctx.prebuilt_dir, "a-w");
    ctx.ok(None, None, true);
    chmod(&ctx.prebuilt_dir, "u+w");
    ctx.write(
        &entries.into_iter().filter(|e| e["module"] != "Anneal.MirWp.Core").collect::<Vec<_>>(),
    );
    ctx.fail(&ctx.staged.root_dir().join("empty"), true, "--no-rebuild-bundled");
}

#[test]
#[allow(non_snake_case)]
fn populated_prebuilt_supports_readonly_no_cache_and_precedes_disk__part2() {
    let (ctx, entries) = Pop::warm("anneal-pop-ro-p2-");
    let mir =
        entries.iter().find(|e| e["module"] == "Anneal.MirWp.Core").unwrap()["parts"][0]["path"]
            .as_str()
            .unwrap();
    let p = ctx.warm_cache.join("v2").join(mir);
    fs::remove_file(&p).and_then(|()| fs::write(&p, b"poison")).unwrap();
    ctx.ok(Some(&ctx.warm_cache), None, true);
}

#[test]
#[allow(non_snake_case)]
fn populated_prebuilt_supports_readonly_no_cache_and_precedes_disk__part3() {
    let (ctx, entries) = Pop::warm_prebuilt("anneal-pop-ro-p3-");
    ctx.write(
        &entries.into_iter().filter(|e| e["module"] != "Anneal.MirWp.Core").collect::<Vec<_>>(),
    );

    // Pre-existing `0o500` cache root and `0o500` `v2` dir degrade cleanly on
    // store without failing verification with exit code 2.
    #[cfg(unix)]
    if unsafe { libc::geteuid() } != 0 {
        let ro_root = ctx.staged.root_dir().join("ro-cache-root");
        fs::create_dir_all(&ro_root).unwrap();
        chmod(&ro_root, "500");
        ctx.ok(Some(&ro_root), None, false);
        chmod(&ro_root, "700");

        let ro_v2 = ctx.staged.root_dir().join("ro-cache-v2");
        fs::create_dir_all(ro_v2.join("v2")).unwrap();
        chmod(&ro_v2.join("v2"), "500");
        ctx.ok(Some(&ro_v2), None, false);
        chmod(&ro_v2.join("v2"), "700");
    }
}

#[test]
fn rejects_corrupt_or_symlinked_bundled_modules_in_populated_prebuilt() {
    let (ctx, orig) = Pop::warm("anneal-pop-corrupt-");
    let fresh = ctx.staged.root_dir().join("fresh");
    let idx = orig.iter().position(|e| e["module"] == "Trusted.MirSemantics").unwrap();
    let rel = orig[idx]["parts"][0]["path"].as_str().unwrap().to_owned();
    let abs = ctx.prebuilt_dir.join(&rel);
    let saved = fs::read(&abs).unwrap();
    fs::remove_file(&abs).unwrap();
    ctx.fail(&fresh, false, "missing cached file");
    fs::write(&abs, b"corrupt-bundled").unwrap();
    ctx.fail(&fresh, false, "SHA-256 mismatch");
    let mut eh = orig.clone();
    eh[idx]["parts"][0]["sha256"] = json!(anneal_testkit::sha256_hex(b"corrupt-bundled"));
    ctx.write(&eh);
    ctx.fail(&fresh, false, "expected v2 magic");
    fs::write(&abs, &saved).unwrap();
    std::os::unix::fs::symlink(abs.parent().unwrap(), ctx.prebuilt_dir.join("symdir")).unwrap();
    let mut esym = orig.clone();
    esym[idx]["parts"][0]["path"] = json!(format!("symdir/{}", rel.rsplit('/').next().unwrap()));
    ctx.write(&esym);
    ctx.fail(&fresh, false, "refusing symlink in cache path");
}

#[test]
fn rejects_mismatched_or_duplicate_bundled_entries_in_populated_prebuilt() {
    let (ctx, orig) = Pop::warm("anneal-pop-meta-");
    let fresh = ctx.staged.root_dir().join("fresh");
    let idx = orig.iter().position(|e| e["module"] == "Trusted.MirSemantics").unwrap();
    for tweak in [
        (|e: &mut Value| e["flags"].as_array_mut().unwrap().push(json!("--extra")))
            as fn(&mut Value),
        |e| e["imports"].as_array_mut().unwrap().clear(),
        |e| e["is_module"] = json!(!e["is_module"].as_bool().unwrap()),
    ] {
        let mut es = orig.clone();
        tweak(&mut es[idx]);
        ctx.write(&es);
        ctx.fail(&fresh, false, "different inputs");
    }
    let mut dup = orig.clone();
    let mut bad = orig[idx].clone();
    bad["flags"].as_array_mut().unwrap().push(json!("--dup"));
    dup.push(bad);
    ctx.write(&dup);
    ctx.fail(&fresh, false, "duplicate prebuilt olean entry");
}
