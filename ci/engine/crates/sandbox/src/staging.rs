// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Isolated source-tree staging (`read_inputs == key_inputs`,
//! `omit_root_cargo_toml`,
//! and symlink-escape rejection) prior to sandbox launch.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};

use anneal_ci_git_bare::path_matches_selector;
use tempfile::TempDir;

use crate::{SandboxError, SandboxSpec};

/// Materialized read-only source staging directory plus optional scratch
/// `Cargo.lock`.
pub struct StagedWorkspace {
    /// Host path to bind read-only at `spec.work_mount` (`/work`).
    pub work_dir: PathBuf,
    /// Optional writable `Cargo.lock` staged inside `spec.scratch_dir` when
    /// `omit_root_cargo_toml` is set.
    pub scratch_cargo_lock: Option<PathBuf>,
    /// Keeps the staging TempDir alive for the lifetime of the sandbox run.
    _tempdir: Option<TempDir>,
}

/// Enforce `read_inputs == key_inputs` (sorted set equality) when subset
/// staging is configured.
pub fn validate_subset_inputs(
    key_inputs: Option<&[String]>,
    read_inputs: Option<&[String]>,
) -> Result<Option<Vec<String>>, SandboxError> {
    match (key_inputs, read_inputs) {
        (None, None) => Ok(None),
        (Some(keys), None) => Ok(Some(keys.to_vec())),
        (None, Some(_)) => Err(SandboxError::InputIsolationViolation(
            "read_inputs declared without matching key_inputs".to_string(),
        )),
        (Some(keys), Some(reads)) => {
            let key_set: BTreeSet<&str> = keys.iter().map(String::as_str).collect();
            let read_set: BTreeSet<&str> = reads.iter().map(String::as_str).collect();
            if key_set != read_set {
                return Err(SandboxError::InputIsolationViolation(format!(
                    "read_inputs ({read_set:?}) does not strictly equal key_inputs ({key_set:?})"
                )));
            }
            Ok(Some(keys.to_vec()))
        }
    }
}

/// Stage `spec.source_dir` into a clean read-only staging directory applying:
/// - Strict `read_inputs == key_inputs` subset filtering (if configured);
/// - `omit_root_cargo_toml = true` (omits `/work/Cargo.toml` and stages
///   writable `Cargo.lock` into scratch);
/// - Rejection of any symlink inside `source_dir` escaping `source_dir`.
pub fn stage_source_tree(spec: &SandboxSpec) -> Result<StagedWorkspace, SandboxError> {
    let subset = validate_subset_inputs(
        spec.key_inputs.as_deref(),
        spec.read_inputs.as_deref(),
    )?;

    fs::create_dir_all(&spec.scratch_dir).map_err(|source| SandboxError::Io {
        path: Some(spec.scratch_dir.clone()),
        source,
    })?;

    // If neither subset filtering nor omit_root_cargo_toml is requested, we
    // still verify no
    // escaping symlinks exist in source_dir; when staging is needed we
    // materialize into a fresh TempDir.
    let needs_staging = subset.is_some() || spec.omit_root_cargo_toml;
    if !needs_staging {
        verify_tree_no_escaping_symlinks(&spec.source_dir)?;
        return Ok(StagedWorkspace {
            work_dir: spec.source_dir.clone(),
            scratch_cargo_lock: None,
            _tempdir: None,
        });
    }

    let tempdir = tempfile::Builder::new()
        .prefix("anneal-work-stage-")
        .tempdir()
        .map_err(|source| SandboxError::Io { path: None, source })?;
    let stage_root = tempdir.path().to_path_buf();

    copy_filtered_tree(
        &spec.source_dir,
        &spec.source_dir,
        &stage_root,
        subset.as_deref(),
        spec.omit_root_cargo_toml,
    )?;

    let mut scratch_cargo_lock = None;
    if spec.omit_root_cargo_toml {
        let src_lock = spec.source_dir.join("Cargo.lock");
        if src_lock.exists() {
            let meta = fs::symlink_metadata(&src_lock).map_err(|source| SandboxError::Io {
                path: Some(src_lock.clone()),
                source,
            })?;
            if meta.file_type().is_symlink() || !meta.file_type().is_file() {
                return Err(SandboxError::UnsafePath {
                    path: src_lock,
                    reason: "root Cargo.lock must be a regular file".to_string(),
                });
            }
            let dst_lock = spec.scratch_dir.join("Cargo.lock");
            fs::copy(&src_lock, &dst_lock).map_err(|source| SandboxError::Io {
                path: Some(dst_lock.clone()),
                source,
            })?;
            scratch_cargo_lock = Some(dst_lock);
        }
    }

    Ok(StagedWorkspace {
        work_dir: stage_root,
        scratch_cargo_lock,
        _tempdir: Some(tempdir),
    })
}

fn verify_tree_no_escaping_symlinks(root: &Path) -> Result<(), SandboxError> {
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let rd = fs::read_dir(&dir).map_err(|source| SandboxError::Io {
            path: Some(dir.clone()),
            source,
        })?;
        for entry_res in rd {
            let entry = entry_res.map_err(|source| SandboxError::Io {
                path: Some(dir.clone()),
                source,
            })?;
            let path = entry.path();
            if entry.file_name() == ".git" {
                continue;
            }
            let meta = fs::symlink_metadata(&path).map_err(|source| SandboxError::Io {
                path: Some(path.clone()),
                source,
            })?;
            if meta.file_type().is_symlink() {
                let target = fs::read_link(&path).map_err(|source| SandboxError::Io {
                    path: Some(path.clone()),
                    source,
                })?;
                let rel = path.strip_prefix(root).unwrap_or(&path);
                validate_in_root_symlink(rel, &target, &path)?;
            } else if meta.file_type().is_dir() {
                stack.push(path);
            }
        }
    }
    Ok(())
}

fn copy_filtered_tree(
    root: &Path,
    cur_src: &Path,
    stage_root: &Path,
    selectors: Option<&[String]>,
    omit_root_cargo_toml: bool,
) -> Result<(), SandboxError> {
    let rd = fs::read_dir(cur_src).map_err(|source| SandboxError::Io {
        path: Some(cur_src.to_path_buf()),
        source,
    })?;
    for entry_res in rd {
        let entry = entry_res.map_err(|source| SandboxError::Io {
            path: Some(cur_src.to_path_buf()),
            source,
        })?;
        let name = entry.file_name();
        if name == ".git" {
            continue;
        }
        let src_path = entry.path();
        let rel = src_path
            .strip_prefix(root)
            .map_err(|_| SandboxError::UnsafePath {
                path: src_path.clone(),
                reason: "failed to compute relative path inside source_dir".to_string(),
            })?;
        let rel_str = rel.to_string_lossy().replace('\\', "/");

        if omit_root_cargo_toml && rel_str == "Cargo.toml" {
            continue;
        }

        let meta = fs::symlink_metadata(&src_path).map_err(|source| SandboxError::Io {
            path: Some(src_path.clone()),
            source,
        })?;

        if meta.file_type().is_dir() {
            copy_filtered_tree(root, &src_path, stage_root, selectors, omit_root_cargo_toml)?;
            continue;
        }

        let included = match selectors {
            None => true,
            Some(sels) => sels
                .iter()
                .any(|sel| path_matches_selector(&rel_str, sel)),
        };
        if !included {
            continue;
        }

        let dst_path = stage_root.join(rel);
        if let Some(parent) = dst_path.parent() {
            fs::create_dir_all(parent).map_err(|source| SandboxError::Io {
                path: Some(parent.to_path_buf()),
                source,
            })?;
        }

        if meta.file_type().is_symlink() {
            let target = fs::read_link(&src_path).map_err(|source| SandboxError::Io {
                path: Some(src_path.clone()),
                source,
            })?;
            validate_in_root_symlink(rel, &target, &src_path)?;
            #[cfg(unix)]
            {
                std::os::unix::fs::symlink(&target, &dst_path).map_err(|source| {
                    SandboxError::Io {
                        path: Some(dst_path),
                        source,
                    }
                })?;
            }
        } else if meta.file_type().is_file() {
            fs::copy(&src_path, &dst_path).map_err(|source| SandboxError::Io {
                path: Some(dst_path.clone()),
                source,
            })?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt as _;
                let mode = meta.permissions().mode() & 0o0777;
                fs::set_permissions(&dst_path, fs::Permissions::from_mode(mode)).map_err(
                    |source| SandboxError::Io {
                        path: Some(dst_path),
                        source,
                    },
                )?;
            }
        }
    }
    Ok(())
}

fn validate_in_root_symlink(
    rel_link: &Path,
    target: &Path,
    full_path: &Path,
) -> Result<(), SandboxError> {
    if target.is_absolute() {
        return Err(SandboxError::UnsafePath {
            path: full_path.to_path_buf(),
            reason: format!(
                "absolute symlink target `{}` escapes source tree",
                target.display()
            ),
        });
    }
    let parent_depth = rel_link
        .parent()
        .map(|p| {
            p.components()
                .filter(|c| matches!(c, Component::Normal(_)))
                .count()
        })
        .unwrap_or(0);
    let mut depth = parent_depth as isize;
    for comp in target.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(_) => depth += 1,
            Component::ParentDir => {
                depth -= 1;
                if depth < 0 {
                    return Err(SandboxError::UnsafePath {
                        path: full_path.to_path_buf(),
                        reason: format!(
                            "relative symlink target `{}` escapes source tree",
                            target.display()
                        ),
                    });
                }
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(SandboxError::UnsafePath {
                    path: full_path.to_path_buf(),
                    reason: format!("symlink target `{}` is absolute/prefixed", target.display()),
                });
            }
        }
    }
    Ok(())
}
