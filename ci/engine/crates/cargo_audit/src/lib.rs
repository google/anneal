// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure static Cargo lockfile/manifest auditor and symlink-safe `CARGO_HOME`
//! verifier.
//!
//! Zero `cargo` subprocess invocations:
//! - `audit_cargo_lock_str`: statically audits `Cargo.lock` v3/v4 (`registry+`
//!   64-hex SHA-256
//!   checksums, pinned HTTPS `git+` rev==fragment sources, no escaping path
//!   sources).
//! - `audit_cargo_toml_path_deps`: statically rejects `path = "..."`
//!   dependencies escaping
//!   the workspace root.
//! - `require_inert_cargo_home`: walks a hydrated `CARGO_HOME` or vendor tree
//!   without
//!   following symlinks and fails closed on symlinks, `.cargo/config(.toml)`,
//!   `credentials*`,
//!   or `bin/` entries.

use std::fs;
use std::path::{Path, PathBuf};

use anneal_ci_model::is_lower_hex;
use serde::Deserialize;
use thiserror::Error;

/// Canonical crates.io registry source string in `Cargo.lock` (v3/v4).
pub const CRATES_IO_REGISTRY_SOURCE: &str = "registry+https://github.com/rust-lang/crates.io-index";

#[derive(Debug, Error)]
pub enum CargoAuditError {
    #[error("failed to parse Cargo TOML: {0}")]
    TomlParse(String),

    #[error("unsupported Cargo.lock version: expected 3 or 4, got {0:?}")]
    UnsupportedLockVersion(Option<u32>),

    #[error("Cargo.lock package `{package}` ({version}) audit failed: {reason}")]
    PackageViolation {
        package: String,
        version: String,
        reason: String,
    },

    #[error("Cargo.toml escaping path dependency `{dep}` -> `{path}`: {reason}")]
    EscapingPathDependency {
        dep: String,
        path: String,
        reason: String,
    },

    #[error("I/O error inspecting `{path}`: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },

    #[error("non-inert CARGO_HOME entry `{path}`: {reason}")]
    NonInertCargoHome { path: PathBuf, reason: String },
}

/// Summary produced after statically auditing a `Cargo.lock` document.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CargoLockReport {
    pub version: u32,
    pub total_packages: usize,
    pub registry_packages: usize,
    pub git_packages: usize,
    pub workspace_packages: usize,
}

#[derive(Debug, Deserialize)]
struct CargoLockDoc {
    version: Option<u32>,
    #[serde(default)]
    package: Vec<LockPackage>,
}

#[derive(Debug, Deserialize)]
struct LockPackage {
    name: String,
    version: String,
    source: Option<String>,
    checksum: Option<String>,
}

/// Statically parse and audit a `Cargo.lock` (v3 or v4) document without
/// invoking `cargo`.
pub fn audit_cargo_lock_str(src: &str) -> Result<CargoLockReport, CargoAuditError> {
    let doc: CargoLockDoc =
        toml::from_str(src).map_err(|e| CargoAuditError::TomlParse(e.to_string()))?;

    let version = match doc.version {
        Some(3) | Some(4) => doc.version.unwrap_or(0),
        other => return Err(CargoAuditError::UnsupportedLockVersion(other)),
    };

    let mut registry_packages = 0usize;
    let mut git_packages = 0usize;
    let mut workspace_packages = 0usize;

    for pkg in &doc.package {
        if pkg.name.is_empty() || pkg.version.is_empty() {
            return Err(CargoAuditError::PackageViolation {
                package: pkg.name.clone(),
                version: pkg.version.clone(),
                reason: "package name and version must be non-empty".to_string(),
            });
        }

        let Some(source) = &pkg.source else {
            workspace_packages += 1;
            continue;
        };

        if source == CRATES_IO_REGISTRY_SOURCE {
            registry_packages += 1;
            let Some(checksum) = &pkg.checksum else {
                return Err(CargoAuditError::PackageViolation {
                    package: pkg.name.clone(),
                    version: pkg.version.clone(),
                    reason: "registry package is missing SHA-256 `checksum`".to_string(),
                });
            };
            if !is_lower_hex(checksum, 64) {
                return Err(CargoAuditError::PackageViolation {
                    package: pkg.name.clone(),
                    version: pkg.version.clone(),
                    reason: format!(
                        "invalid SHA-256 checksum `{checksum}` (must be 64 lowercase hex chars)"
                    ),
                });
            }
        } else if let Some(git_url) = source.strip_prefix("git+") {
            git_packages += 1;
            validate_pinned_git_source(&pkg.name, &pkg.version, git_url)?;
        } else if let Some(path_spec) = source.strip_prefix("path+") {
            validate_lock_path_source(&pkg.name, &pkg.version, path_spec)?;
        } else {
            return Err(CargoAuditError::PackageViolation {
                package: pkg.name.clone(),
                version: pkg.version.clone(),
                reason: format!("unsupported or untrusted package source `{source}`"),
            });
        }
    }

    Ok(CargoLockReport {
        version,
        total_packages: doc.package.len(),
        registry_packages,
        git_packages,
        workspace_packages,
    })
}

fn validate_pinned_git_source(
    package: &str,
    version: &str,
    git_url: &str,
) -> Result<(), CargoAuditError> {
    if !git_url.starts_with("https://") {
        return Err(CargoAuditError::PackageViolation {
            package: package.to_string(),
            version: version.to_string(),
            reason: format!("git source `{git_url}` must use `https://`"),
        });
    }

    let Some((before_frag, fragment)) = git_url.split_once('#') else {
        return Err(CargoAuditError::PackageViolation {
            package: package.to_string(),
            version: version.to_string(),
            reason: format!("git source `{git_url}` is missing locked `#<40-hex>` commit fragment"),
        });
    };

    if !is_lower_hex(fragment, 40) {
        return Err(CargoAuditError::PackageViolation {
            package: package.to_string(),
            version: version.to_string(),
            reason: format!(
                "git source `{git_url}` commit fragment `{fragment}` must be 40 lowercase hex chars"
            ),
        });
    }

    let Some((_, query)) = before_frag.split_once('?') else {
        return Err(CargoAuditError::PackageViolation {
            package: package.to_string(),
            version: version.to_string(),
            reason: format!(
                "unpinned git source `{git_url}` lacks explicit `?rev=<40-hex>` pinning"
            ),
        });
    };

    let mut pinned_rev: Option<&str> = None;
    for pair in query.split('&') {
        if let Some((k, v)) = pair.split_once('=') {
            match k {
                "branch" | "tag" => {
                    return Err(CargoAuditError::PackageViolation {
                        package: package.to_string(),
                        version: version.to_string(),
                        reason: format!(
                            "unpinned git source `{git_url}` uses mutable `{k}` selector"
                        ),
                    });
                }
                "rev" => {
                    if pinned_rev.is_some() {
                        return Err(CargoAuditError::PackageViolation {
                            package: package.to_string(),
                            version: version.to_string(),
                            reason: format!("duplicate `rev` parameter in git source `{git_url}`"),
                        });
                    }
                    pinned_rev = Some(v);
                }
                _ => {}
            }
        }
    }

    let Some(rev) = pinned_rev else {
        return Err(CargoAuditError::PackageViolation {
            package: package.to_string(),
            version: version.to_string(),
            reason: format!("unpinned git source `{git_url}` missing `rev=<40-hex>`"),
        });
    };

    if !is_lower_hex(rev, 40) || rev != fragment {
        return Err(CargoAuditError::PackageViolation {
            package: package.to_string(),
            version: version.to_string(),
            reason: format!(
                "git source `{git_url}` `rev={rev}` must be 40 lowercase hex chars matching `#{fragment}`"
            ),
        });
    }

    Ok(())
}

fn validate_lock_path_source(
    package: &str,
    version: &str,
    path_spec: &str,
) -> Result<(), CargoAuditError> {
    if path_spec.starts_with('/')
        || path_spec.starts_with("file://")
        || path_spec.split('/').any(|seg| seg == "..")
    {
        return Err(CargoAuditError::PackageViolation {
            package: package.to_string(),
            version: version.to_string(),
            reason: format!("escaping or absolute path source `path+{path_spec}` is forbidden"),
        });
    }
    Ok(())
}

/// Statically audit a `Cargo.toml` string to ensure no `path = "..."`
/// dependency
/// escapes the workspace root when resolved from `crate_rel_dir` (e.g.
/// `"trusted/audit"` or `""`).
pub fn audit_cargo_toml_path_deps(
    cargo_toml_str: &str,
    crate_rel_dir: &str,
) -> Result<(), CargoAuditError> {
    let doc: toml::Value =
        toml::from_str(cargo_toml_str).map_err(|e| CargoAuditError::TomlParse(e.to_string()))?;
    let Some(root) = doc.as_table() else {
        return Ok(());
    };

    let base_depth = crate_rel_dir
        .split('/')
        .filter(|s| !s.is_empty() && *s != ".")
        .count();

    for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
        if let Some(table) = root.get(section).and_then(toml::Value::as_table) {
            check_dep_table(table, base_depth)?;
        }
    }

    if let Some(ws) = root.get("workspace").and_then(toml::Value::as_table)
        && let Some(deps) = ws.get("dependencies").and_then(toml::Value::as_table)
    {
        check_dep_table(deps, 0)?;
    }

    if let Some(targets) = root.get("target").and_then(toml::Value::as_table) {
        for (_, target_cfg) in targets {
            if let Some(tmap) = target_cfg.as_table() {
                for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
                    if let Some(table) = tmap.get(section).and_then(toml::Value::as_table) {
                        check_dep_table(table, base_depth)?;
                    }
                }
            }
        }
    }

    if let Some(patches) = root.get("patch").and_then(toml::Value::as_table) {
        for (_, patch_registry) in patches {
            if let Some(pmap) = patch_registry.as_table() {
                check_dep_table(pmap, base_depth)?;
            }
        }
    }

    Ok(())
}

fn check_dep_table(
    table: &toml::map::Map<String, toml::Value>,
    base_depth: usize,
) -> Result<(), CargoAuditError> {
    for (dep_name, dep_val) in table {
        let Some(dep_tbl) = dep_val.as_table() else {
            continue;
        };
        if let Some(path_str) = dep_tbl.get("path").and_then(toml::Value::as_str) {
            validate_relative_dep_path(dep_name, path_str, base_depth)?;
        }
    }
    Ok(())
}

fn validate_relative_dep_path(
    dep_name: &str,
    dep_path: &str,
    base_depth: usize,
) -> Result<(), CargoAuditError> {
    if dep_path.is_empty() {
        return Err(CargoAuditError::EscapingPathDependency {
            dep: dep_name.to_string(),
            path: dep_path.to_string(),
            reason: "empty dependency path".to_string(),
        });
    }
    if dep_path.starts_with('/') {
        return Err(CargoAuditError::EscapingPathDependency {
            dep: dep_name.to_string(),
            path: dep_path.to_string(),
            reason: "absolute path dependency is forbidden".to_string(),
        });
    }
    let mut depth: isize = base_depth as isize;
    for seg in dep_path.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            depth -= 1;
            if depth < 0 {
                return Err(CargoAuditError::EscapingPathDependency {
                    dep: dep_name.to_string(),
                    path: dep_path.to_string(),
                    reason: "path dependency escapes workspace root".to_string(),
                });
            }
        } else {
            depth += 1;
        }
    }
    Ok(())
}

/// Summary produced after verifying a hydrated `CARGO_HOME` / vendor directory
/// is inert.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InertCargoHomeReport {
    pub files_checked: usize,
    pub dirs_checked: usize,
}

/// Walk `dir` without following symlinks and fail closed if ANY symlink,
/// special file,
/// `.cargo/config(.toml)`, `credentials*`, or `bin/` entry exists.
pub fn require_inert_cargo_home(dir: &Path) -> Result<InertCargoHomeReport, CargoAuditError> {
    let root_meta = fs::symlink_metadata(dir).map_err(|source| CargoAuditError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    if root_meta.file_type().is_symlink() {
        return Err(CargoAuditError::NonInertCargoHome {
            path: dir.to_path_buf(),
            reason: "root directory itself is a symlink".to_string(),
        });
    }
    if !root_meta.is_dir() {
        return Err(CargoAuditError::NonInertCargoHome {
            path: dir.to_path_buf(),
            reason: "target path is not a directory".to_string(),
        });
    }

    let mut stack: Vec<(PathBuf, Vec<String>)> = vec![(dir.to_path_buf(), Vec::new())];
    let mut files_checked = 0usize;
    let mut dirs_checked = 1usize;

    while let Some((current_dir, rel_components)) = stack.pop() {
        let entries = fs::read_dir(&current_dir).map_err(|source| CargoAuditError::Io {
            path: current_dir.clone(),
            source,
        })?;

        for entry_res in entries {
            let entry = entry_res.map_err(|source| CargoAuditError::Io {
                path: current_dir.clone(),
                source,
            })?;
            let path = entry.path();
            let meta = fs::symlink_metadata(&path).map_err(|source| CargoAuditError::Io {
                path: path.clone(),
                source,
            })?;
            let ft = meta.file_type();

            if ft.is_symlink() {
                return Err(CargoAuditError::NonInertCargoHome {
                    path,
                    reason: "symlinks are forbidden inside hydrated CARGO_HOME".to_string(),
                });
            }
            if !ft.is_file() && !ft.is_dir() {
                return Err(CargoAuditError::NonInertCargoHome {
                    path,
                    reason: "non-regular special filesystem entry is forbidden".to_string(),
                });
            }

            let name = entry.file_name().to_string_lossy().into_owned();
            let mut child_rel = rel_components.clone();
            child_rel.push(name);

            check_inert_relative_path(&path, &child_rel, ft.is_dir())?;

            if ft.is_dir() {
                dirs_checked += 1;
                stack.push((path, child_rel));
            } else {
                files_checked += 1;
            }
        }
    }

    Ok(InertCargoHomeReport {
        files_checked,
        dirs_checked,
    })
}

fn check_inert_relative_path(
    full_path: &Path,
    rel: &[String],
    is_dir: bool,
) -> Result<(), CargoAuditError> {
    let Some(last) = rel.last().map(String::as_str) else {
        return Ok(());
    };
    let parent = rel
        .len()
        .checked_sub(2)
        .and_then(|i| rel.get(i))
        .map(String::as_str);

    let is_root_level = rel.len() == 1;
    let is_direct_under_dot_cargo = parent == Some(".cargo");

    // Reject `.cargo/config.toml`, `.cargo/config`, and top-level
    // `config.toml`/`config`.
    if (is_root_level || is_direct_under_dot_cargo) && (last == "config.toml" || last == "config") {
        return Err(CargoAuditError::NonInertCargoHome {
            path: full_path.to_path_buf(),
            reason: format!("Cargo configuration file `{}` is forbidden", rel.join("/")),
        });
    }

    // Reject `credentials*` at root level or under `.cargo/` (and any
    // `credentials.toml` anywhere).
    if ((is_root_level || is_direct_under_dot_cargo) && last.starts_with("credentials"))
        || last == "credentials"
        || last == "credentials.toml"
    {
        return Err(CargoAuditError::NonInertCargoHome {
            path: full_path.to_path_buf(),
            reason: format!("Cargo credentials entry `{}` is forbidden", rel.join("/")),
        });
    }

    // Reject `bin/` (or `bin` file) at root level or directly under `.cargo/`.
    if (is_root_level || is_direct_under_dot_cargo) && last == "bin" {
        return Err(CargoAuditError::NonInertCargoHome {
            path: full_path.to_path_buf(),
            reason: format!("Cargo executable directory `{}` is forbidden", rel.join("/")),
        });
    }

    // Reject any regular `.cargo` file or any other entry nested under
    // `.cargo/` (allowing the
    // `.cargo` directory itself to be descended so `.cargo/credentials.toml`
    // reports as credentials).
    if (!is_dir && last == ".cargo") || (rel.len() >= 2 && rel.iter().any(|c| c == ".cargo")) {
        return Err(CargoAuditError::NonInertCargoHome {
            path: full_path.to_path_buf(),
            reason: format!("Cargo configuration path `{}` is forbidden", rel.join("/")),
        });
    }

    Ok(())
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;

    #[test]
    fn valid_v3_and_v4_cargo_lock_pass() {
        let sha = "a".repeat(64);
        let rev = "b".repeat(40);
        let lock_v4 = format!(
            r#"
version = 4

[[package]]
name = "my-workspace-crate"
version = "0.1.0"

[[package]]
name = "serde"
version = "1.0.215"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "{sha}"

[[package]]
name = "pinned-git-dep"
version = "0.2.0"
source = "git+https://github.com/org/repo?rev={rev}#{rev}"
"#
        );
        let report = audit_cargo_lock_str(&lock_v4).unwrap();
        assert_eq!(report.version, 4);
        assert_eq!(report.workspace_packages, 1);
        assert_eq!(report.registry_packages, 1);
        assert_eq!(report.git_packages, 1);

        let lock_v3 = lock_v4.replace("version = 4", "version = 3");
        assert_eq!(audit_cargo_lock_str(&lock_v3).unwrap().version, 3);
    }

    #[test]
    fn audits_own_workspace_cargo_lock_cleanly() {
        let own_lock = include_str!("../../../Cargo.lock");
        let report = audit_cargo_lock_str(own_lock).unwrap();
        assert!(report.version == 3 || report.version == 4);
        assert!(report.registry_packages > 0);
        assert_eq!(report.git_packages, 0);
    }

    #[test]
    fn rejects_missing_or_invalid_registry_checksum() {
        let missing = r#"
version = 4
[[package]]
name = "evil"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
"#;
        assert!(matches!(
            audit_cargo_lock_str(missing),
            Err(CargoAuditError::PackageViolation { .. })
        ));

        let short_hex = r#"
version = 4
[[package]]
name = "evil"
version = "1.0.0"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "deadbeef"
"#;
        assert!(matches!(
            audit_cargo_lock_str(short_hex),
            Err(CargoAuditError::PackageViolation { .. })
        ));

        let untrusted_registry = format!(
            r#"
version = 4
[[package]]
name = "evil"
version = "1.0.0"
source = "registry+https://evil.example/index"
checksum = "{}"
"#,
            "a".repeat(64)
        );
        assert!(matches!(
            audit_cargo_lock_str(&untrusted_registry),
            Err(CargoAuditError::PackageViolation { .. })
        ));
    }

    #[test]
    fn rejects_unpinned_git_and_escaping_path_sources() {
        let rev = "c".repeat(40);
        let unpinned_branch = format!(
            r#"
version = 4
[[package]]
name = "foo"
version = "0.1.0"
source = "git+https://github.com/org/repo?branch=main#{rev}"
"#
        );
        assert!(audit_cargo_lock_str(&unpinned_branch).is_err());

        let unpinned_default = format!(
            r#"
version = 4
[[package]]
name = "foo"
version = "0.1.0"
source = "git+https://github.com/org/repo#{rev}"
"#
        );
        assert!(audit_cargo_lock_str(&unpinned_default).is_err());

        let escaping_path = r#"
version = 4
[[package]]
name = "foo"
version = "0.1.0"
source = "path+../../outside"
"#;
        assert!(audit_cargo_lock_str(escaping_path).is_err());

        // Cargo.toml escaping path dep check
        let toml_ok = r#"
[dependencies]
core = { path = "../core" }
"#;
        assert!(audit_cargo_toml_path_deps(toml_ok, "trusted/audit").is_ok());

        let toml_escape = r#"
[dependencies]
outside = { path = "../../../etc" }
"#;
        assert!(audit_cargo_toml_path_deps(toml_escape, "trusted/audit").is_err());
    }

    #[test]
    fn require_inert_cargo_home_passes_clean_vendor_and_rejects_hazards() {
        let tmp = tempfile::tempdir().unwrap();
        let vendor_crate = tmp.path().join("vendor/mycrate/src/bin");
        fs::create_dir_all(&vendor_crate).unwrap();
        fs::write(vendor_crate.join("tool.rs"), b"fn main() {}").unwrap();
        fs::write(
            tmp.path().join("vendor/mycrate/src/credentials.rs"),
            b"pub struct Cred;",
        )
        .unwrap();

        let report = require_inert_cargo_home(tmp.path()).unwrap();
        assert_eq!(report.files_checked, 2);

        // Reject .cargo/config.toml
        let bad_cfg = tempfile::tempdir().unwrap();
        fs::create_dir_all(bad_cfg.path().join(".cargo")).unwrap();
        fs::write(bad_cfg.path().join(".cargo/config.toml"), b"[build]\n").unwrap();
        assert!(matches!(
            require_inert_cargo_home(bad_cfg.path()),
            Err(CargoAuditError::NonInertCargoHome { .. })
        ));

        // Reject .cargo/config
        let bad_cfg2 = tempfile::tempdir().unwrap();
        fs::create_dir_all(bad_cfg2.path().join(".cargo")).unwrap();
        fs::write(bad_cfg2.path().join(".cargo/config"), b"[build]\n").unwrap();
        assert!(require_inert_cargo_home(bad_cfg2.path()).is_err());

        // Reject credentials*
        let bad_cred = tempfile::tempdir().unwrap();
        fs::write(bad_cred.path().join("credentials.toml"), b"token = \"x\"").unwrap();
        assert!(require_inert_cargo_home(bad_cred.path()).is_err());

        // Reject top-level bin/
        let bad_bin = tempfile::tempdir().unwrap();
        fs::create_dir_all(bad_bin.path().join("bin")).unwrap();
        fs::write(bad_bin.path().join("bin/rustc"), b"#!/bin/sh").unwrap();
        assert!(require_inert_cargo_home(bad_bin.path()).is_err());

        // Reject symlink anywhere inside hydrated directory
        #[cfg(unix)]
        {
            let bad_sym = tempfile::tempdir().unwrap();
            fs::create_dir_all(bad_sym.path().join("vendor/a")).unwrap();
            std::os::unix::fs::symlink("/etc/passwd", bad_sym.path().join("vendor/a/link"))
                .unwrap();
            assert!(matches!(
                require_inert_cargo_home(bad_sym.path()),
                Err(CargoAuditError::NonInertCargoHome { .. })
            ));
        }
    }
}
