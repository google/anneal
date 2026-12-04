// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Explicit `ImportArtifacts` map construction and normative `rglob`
//! suffix-module ownership partitioning for Lean 4 `module`-mode suffix
//! exports.

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
};

use serde::{Serialize, Serializer};

use crate::error::MergeError;

/// Validate a Lean dot-separated module identifier: non-empty, with every
/// segment matching ASCII `[A-Za-z_][A-Za-z0-9_]*` (rejecting empty segments,
/// leading digits, flag-like `-...` values, and path separators).
pub(crate) fn is_valid_lean_module_name(module: &str) -> bool {
    if module.is_empty() {
        return false;
    }
    for seg in module.split('.') {
        let mut bytes = seg.bytes();
        let Some(first) = bytes.next() else {
            return false;
        };
        if !(first.is_ascii_alphabetic() || first == b'_') {
            return false;
        }
        if !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return false;
        }
    }
    true
}

/// One module's on-disk artifact paths in the `SpecPreflight` /
/// `TrustedBoundary` tuple-array `ImportArtifacts` schema.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ImportArtifactsEntry {
    pub module: String,
    pub olean_parts: Vec<PathBuf>,
    pub ir_parts: Vec<PathBuf>,
}

impl Serialize for ImportArtifactsEntry {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        // `SpecPreflight` / `TrustedBoundary` tuple entry:
        // `["Mod.Name", [["...olean", ...], ["...ir.sig", ...]]]`.
        let olean_strs: Vec<String> =
            self.olean_parts.iter().map(|p| p.to_string_lossy().into_owned()).collect();
        let ir_strs: Vec<String> =
            self.ir_parts.iter().map(|p| p.to_string_lossy().into_owned()).collect();
        (&self.module, (olean_strs, ir_strs)).serialize(serializer)
    }
}

/// Recursively collect every regular `*.olean` path beneath `root`, sorted
/// deterministically by relative POSIX path and failing closed on symlinks,
/// non-UTF-8 components, or invalid Lean module identifiers.
fn collect_olean_rel_bases(root: &Path) -> Result<Vec<(String, String)>, MergeError> {
    let root_meta = fs::symlink_metadata(root)
        .map_err(|e| MergeError::Io(format!("cannot stat directory `{}`: {e}", root.display())))?;
    if root_meta.file_type().is_symlink() || !root_meta.is_dir() {
        return Err(MergeError::SealPolicy(format!(
            "`{}` must be a regular directory (symlinks are disallowed)",
            root.display()
        )));
    }

    let mut stack = vec![root.to_path_buf()];
    let mut found = Vec::new();
    while let Some(dir) = stack.pop() {
        let mut entries: Vec<_> = fs::read_dir(&dir)
            .map_err(|e| MergeError::Io(format!("cannot read directory `{}`: {e}", dir.display())))?
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| {
                MergeError::Io(format!("error iterating directory `{}`: {e}", dir.display()))
            })?;
        entries.sort_by_key(|e| e.file_name());
        for entry in entries {
            let path = entry.path();
            let md = fs::symlink_metadata(&path)
                .map_err(|e| MergeError::Io(format!("cannot stat `{}`: {e}", path.display())))?;
            if md.file_type().is_symlink() {
                return Err(MergeError::SealPolicy(format!(
                    "disallowed symlink under `{}`: `{}`",
                    root.display(),
                    path.display()
                )));
            }
            if md.is_dir() {
                stack.push(path);
                continue;
            }
            if !md.is_file() {
                continue;
            }
            let rel = path
                .strip_prefix(root)
                .map_err(|e| MergeError::Io(format!("strip_prefix failed: {e}")))?;
            let mut comps = Vec::new();
            for c in rel.components() {
                let s = c.as_os_str().to_str().ok_or_else(|| {
                    MergeError::SealPolicy(format!(
                        "non-UTF-8 path component under `{}`: `{}`",
                        root.display(),
                        path.display()
                    ))
                })?;
                comps.push(s);
            }
            let rel_posix = comps.join("/");
            if let Some(stem_rel) = rel_posix.strip_suffix(".olean") {
                if stem_rel.is_empty()
                    || stem_rel.split('/').any(|seg| seg.is_empty() || seg.contains('.'))
                {
                    return Err(MergeError::SealPolicy(format!(
                        "invalid Lean module path `{rel_posix}` under `{}`",
                        root.display()
                    )));
                }
                let module = stem_rel.replace('/', ".");
                if !is_valid_lean_module_name(&module) {
                    return Err(MergeError::SealPolicy(format!(
                        "invalid Lean module identifier `{module}` from `{rel_posix}` under `{}`",
                        root.display()
                    )));
                }
                found.push((stem_rel.to_owned(), module));
            }
        }
    }
    found.sort_by(|a, b| a.1.cmp(&b.1));
    Ok(found)
}

/// Check whether `path` is an existing regular file (rejecting symlinks).
fn existing_regular_part(path: PathBuf) -> Result<Option<PathBuf>, MergeError> {
    match fs::symlink_metadata(&path) {
        Ok(md) => {
            if md.file_type().is_symlink() {
                return Err(MergeError::SealPolicy(format!(
                    "disallowed symlink artifact part `{}`",
                    path.display()
                )));
            }
            if md.is_file() { Ok(Some(path)) } else { Ok(None) }
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(MergeError::Io(format!("cannot stat `{}`: {e}", path.display()))),
    }
}

/// Build an explicit `SpecPreflight` / `TrustedBoundary` tuple-array
/// `ImportArtifacts` list across ordered search roots (e.g.,
/// `[unit_out_dir, compile_sdk_dir, stdlib_dir]`).
///
/// For each module (first-seen root wins), only parts that actually exist on
/// disk among `.olean`, `.olean.server`, `.olean.private`, and `.ir.sig`, `.ir`
/// are recorded, while enforcing Lean's positional prefix invariants (`.olean`
/// is required; `.olean.private` requires `.olean.server`; `.ir` requires
/// `.ir.sig`). Missing trailing `.olean.private` parts are omitted rather than
/// causing Lean's default loader to fail.
pub fn build_import_artifacts_map(
    search_dirs: &[PathBuf],
) -> Result<Vec<ImportArtifactsEntry>, MergeError> {
    if search_dirs.is_empty() {
        return Err(MergeError::Usage("at least one `--dir` search root is required".into()));
    }
    let mut seen = BTreeSet::new();
    let mut entries = Vec::new();
    for root in search_dirs {
        for (stem_rel, module) in collect_olean_rel_bases(root)? {
            if !seen.insert(module.clone()) {
                continue;
            }
            let olean = existing_regular_part(root.join(format!("{stem_rel}.olean")))?;
            let olean_server =
                existing_regular_part(root.join(format!("{stem_rel}.olean.server")))?;
            let olean_private =
                existing_regular_part(root.join(format!("{stem_rel}.olean.private")))?;
            let Some(olean_path) = olean else {
                return Err(MergeError::Io(format!(
                    "missing primary `.olean` for module `{module}` under `{}`",
                    root.display()
                )));
            };
            if olean_private.is_some() && olean_server.is_none() {
                return Err(MergeError::SealPolicy(format!(
                    "orphaned `.olean.private` without `.olean.server` for module `{module}` under `{}`",
                    root.display()
                )));
            }
            let mut olean_parts = Vec::with_capacity(3);
            olean_parts.push(olean_path);
            if let Some(p) = olean_server {
                olean_parts.push(p);
            }
            if let Some(p) = olean_private {
                olean_parts.push(p);
            }

            let ir_sig = existing_regular_part(root.join(format!("{stem_rel}.ir.sig")))?;
            let ir = existing_regular_part(root.join(format!("{stem_rel}.ir")))?;
            if ir.is_some() && ir_sig.is_none() {
                return Err(MergeError::SealPolicy(format!(
                    "orphaned `.ir` without `.ir.sig` for module `{module}` under `{}`",
                    root.display()
                )));
            }
            let mut ir_parts = Vec::with_capacity(2);
            if let Some(p) = ir_sig {
                ir_parts.push(p);
            }
            if let Some(p) = ir {
                ir_parts.push(p);
            }
            entries.push(ImportArtifactsEntry { module, olean_parts, ir_parts });
        }
    }
    Ok(entries)
}

/// Normative `rglob` module-ownership partition over a unit's staged output
/// directory (`*.olean`), including nested shards such as `Captured.Shard_000`
/// and `Proof.IdTree`.
pub fn discover_suffix_modules(out_dir: &Path) -> Result<Vec<String>, MergeError> {
    let items = collect_olean_rel_bases(out_dir)?;
    let mut mods: Vec<String> = items.into_iter().map(|(_, m)| m).collect();
    mods.sort();
    mods.dedup();
    Ok(mods)
}
