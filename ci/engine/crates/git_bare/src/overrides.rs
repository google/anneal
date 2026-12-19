// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Global Forbidden-Override Scanner over bare Git tree objects (zero
//! checkout).
//!
//! Rejects any commit tree introducing:
//! - Case-insensitive `.cargo` or `.cargo/**` (at root or any nested directory)
//! - `.gitmodules`
//! - Case-insensitive `rust-toolchain` or `rust-toolchain.*` (at root or any
//!   nested directory)
//! - `**/__pycache__/**`
//! - `**/*.pyc`
//! - Case-colliding `experimental` directory/entry names (any casing other than
//!   exact `experimental`)
//! - Any symlink anywhere under `trusted/` (even in-tree relative symlinks)
//! - Absolute symlinks or symlinks (direct or chained) escaping `/work` (or
//!   symlink loops)

use std::collections::{BTreeMap, BTreeSet};

use crate::GitBareError;
use crate::merkle::TreeEntry;

/// Maximum symlink chain hops before failing closed on a potential symlink
/// cycle.
const MAX_SYMLINK_HOPS: usize = 40;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ForbiddenKind {
    CargoConfigOverride,
    Gitmodules,
    GitSubmodule,
    RustToolchainOverride,
    PythonBytecode,
    CaseCollidingExperimental,
    SymlinkEscapeOrAbsolute,
    TrustedSymlink,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForbiddenOverride {
    pub path: String,
    pub kind: ForbiddenKind,
    pub detail: String,
}

/// Scan `entries` for all forbidden override paths and escaping/absolute
/// symlinks.
pub fn scan_tree_entries<F>(
    entries: &[TreeEntry],
    mut read_symlink_blob: F,
) -> Result<Vec<ForbiddenOverride>, GitBareError>
where
    F: FnMut(&str) -> Result<Vec<u8>, GitBareError>,
{
    let mut violations = Vec::new();
    let mut symlinks: BTreeMap<String, String> = BTreeMap::new();

    for entry in entries {
        check_path_rules(&entry.path, &mut violations);

        if entry.mode == "160000" || entry.obj_type == "commit" {
            violations.push(ForbiddenOverride {
                path: entry.path.clone(),
                kind: ForbiddenKind::GitSubmodule,
                detail: "gitlink submodule tree entry (mode 160000) is forbidden".to_string(),
            });
            continue;
        }

        if entry.mode == "120000" {
            if entry
                .path
                .split('/')
                .next()
                .is_some_and(|first| first.eq_ignore_ascii_case("trusted"))
            {
                violations.push(ForbiddenOverride {
                    path: entry.path.clone(),
                    kind: ForbiddenKind::TrustedSymlink,
                    detail: "symlinks are forbidden anywhere under `trusted/`".to_string(),
                });
            }

            let raw_target = read_symlink_blob(&entry.oid)?;
            if raw_target.is_empty() || raw_target.contains(&0u8) {
                violations.push(ForbiddenOverride {
                    path: entry.path.clone(),
                    kind: ForbiddenKind::SymlinkEscapeOrAbsolute,
                    detail: "empty or NUL-containing symlink target".to_string(),
                });
                continue;
            }
            let Ok(target) = std::str::from_utf8(&raw_target) else {
                violations.push(ForbiddenOverride {
                    path: entry.path.clone(),
                    kind: ForbiddenKind::SymlinkEscapeOrAbsolute,
                    detail: "non-UTF-8 symlink target".to_string(),
                });
                continue;
            };
            if target.starts_with('/') {
                violations.push(ForbiddenOverride {
                    path: entry.path.clone(),
                    kind: ForbiddenKind::SymlinkEscapeOrAbsolute,
                    detail: format!("absolute symlink target `{target}` is forbidden"),
                });
                continue;
            }
            symlinks.insert(entry.path.clone(), target.to_string());
        }
    }

    // Validate direct AND chained relative symlink targets remain strictly
    // inside `/work`.
    for link_path in symlinks.keys() {
        if let Err(reason) = resolve_symlink_within_work(link_path, &symlinks) {
            violations.push(ForbiddenOverride {
                path: link_path.clone(),
                kind: ForbiddenKind::SymlinkEscapeOrAbsolute,
                detail: reason,
            });
        }
    }

    Ok(violations)
}

fn check_path_rules(path: &str, violations: &mut Vec<ForbiddenOverride>) {
    let components: Vec<&str> = path.split('/').collect();
    let file_name = components.last().copied().unwrap_or("");

    // Case-insensitive `.cargo` or `.cargo/**` (root or nested)
    if components.iter().any(|c| c.eq_ignore_ascii_case(".cargo")) {
        violations.push(ForbiddenOverride {
            path: path.to_string(),
            kind: ForbiddenKind::CargoConfigOverride,
            detail: "`.cargo` path override is forbidden".to_string(),
        });
    }

    // `.gitmodules`
    if components
        .iter()
        .any(|c| c.eq_ignore_ascii_case(".gitmodules"))
    {
        violations.push(ForbiddenOverride {
            path: path.to_string(),
            kind: ForbiddenKind::Gitmodules,
            detail: "`.gitmodules` is forbidden".to_string(),
        });
    }

    // Case-insensitive `rust-toolchain` or `rust-toolchain.*` (root or nested)
    if let Some(offending) = components.iter().copied().find(|c| {
        let lower = c.to_ascii_lowercase();
        lower == "rust-toolchain" || lower.starts_with("rust-toolchain.")
    }) {
        violations.push(ForbiddenOverride {
            path: path.to_string(),
            kind: ForbiddenKind::RustToolchainOverride,
            detail: format!("`{offending}` override is forbidden"),
        });
    }

    // `**/__pycache__/**` or `**/*.pyc`
    if components.contains(&"__pycache__") || file_name.ends_with(".pyc") {
        violations.push(ForbiddenOverride {
            path: path.to_string(),
            kind: ForbiddenKind::PythonBytecode,
            detail: "Python bytecode / `__pycache__` artifact is forbidden".to_string(),
        });
    }

    // Case-colliding `experimental` directory/entry names (any casing other
    // than exact `experimental`)
    for comp in &components {
        if comp.eq_ignore_ascii_case("experimental") && *comp != "experimental" {
            violations.push(ForbiddenOverride {
                path: path.to_string(),
                kind: ForbiddenKind::CaseCollidingExperimental,
                detail: format!(
                    "case-colliding directory/entry `{comp}` conflicts with `experimental`"
                ),
            });
            break;
        }
    }
}

/// Resolve a relative symlink (including intermediate symlink components)
/// lexically inside `/work`.
fn resolve_symlink_within_work(
    start_link: &str,
    symlinks: &BTreeMap<String, String>,
) -> Result<String, String> {
    let mut current = start_link.to_string();
    let mut visited = BTreeSet::new();

    for _hop in 0..MAX_SYMLINK_HOPS {
        if !visited.insert(current.clone()) {
            return Err(format!("symlink cycle detected involving `{current}`"));
        }
        let Some(target) = symlinks.get(&current) else {
            return Ok(current);
        };
        if target.starts_with('/') {
            return Err(format!("absolute symlink target `{target}` is forbidden"));
        }

        // Base directory is the parent directory of `current`.
        let mut stack: Vec<String> = match current.rsplit_once('/') {
            Some((parent, _)) => parent.split('/').map(ToString::to_string).collect(),
            None => Vec::new(),
        };

        let mut remaining: Vec<&str> = target.split('/').collect();
        let mut idx = 0;
        let mut jumped = false;

        while idx < remaining.len() {
            let seg = remaining[idx];
            idx += 1;
            if seg.is_empty() || seg == "." {
                continue;
            }
            if seg == ".." {
                if stack.pop().is_none() {
                    return Err(format!(
                        "symlink `{start_link}` -> `{target}` escapes `/work` root"
                    ));
                }
                continue;
            }
            stack.push(seg.to_string());
            let candidate = stack.join("/");
            if symlinks.contains_key(&candidate) {
                // If there are remaining path segments after a symlink dir,
                // append them on next hop.
                if idx < remaining.len() {
                    let Some(next_target) = symlinks.get(&candidate) else {
                        break;
                    };
                    if next_target.starts_with('/') {
                        return Err(format!(
                            "chained symlink `{candidate}` has absolute target `{next_target}`"
                        ));
                    }
                    // Pop the symlink itself to resolve relative to its parent.
                    stack.pop();
                    let mut expanded: Vec<&str> = next_target.split('/').collect();
                    expanded.extend_from_slice(&remaining[idx..]);
                    remaining = expanded;
                    idx = 0;
                    if !visited.insert(candidate) {
                        return Err("symlink cycle detected during directory traversal".to_string());
                    }
                } else {
                    current = candidate;
                    jumped = true;
                    break;
                }
            }
        }

        if !jumped {
            return Ok(stack.join("/"));
        }
    }

    Err(format!(
        "symlink `{start_link}` exceeded maximum hop depth ({MAX_SYMLINK_HOPS})"
    ))
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use crate::BareRepo;
    use crate::test_helpers::{SyntheticEntry, create_commit};

    #[test]
    fn clean_tree_with_internal_symlink_and_exact_experimental_passes() {
        let dir = tempfile::tempdir().unwrap();
        let repo = BareRepo::init_bare(dir.path()).unwrap();
        let commit = create_commit(
            &repo,
            &[],
            &[
                SyntheticEntry {
                    mode: "100644",
                    path: concat!("experimental", "/prototype.rs"),
                    content: b"fn main() {}",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "trusted/lib.rs",
                    content: b"pub fn ok() {}",
                },
                SyntheticEntry {
                    mode: "100644",
                    path: "docs/v1.md",
                    content: b"# docs\n",
                },
                SyntheticEntry {
                    mode: "120000",
                    path: "docs/latest.md",
                    content: b"./v1.md",
                },
            ],
            "clean",
        );
        repo.scan_forbidden_overrides(&commit).unwrap();
    }

    #[test]
    fn rejects_all_forbidden_override_classes() {
        let dir = tempfile::tempdir().unwrap();
        let repo = BareRepo::init_bare(dir.path()).unwrap();

        let bad_cases: &[(&str, &str, &[u8], ForbiddenKind)] = &[
            (
                "100644",
                ".cargo/config.toml",
                b"[build]\n",
                ForbiddenKind::CargoConfigOverride,
            ),
            (
                "100644",
                ".cargo",
                b"override",
                ForbiddenKind::CargoConfigOverride,
            ),
            (
                "100644",
                ".gitmodules",
                b"[submodule \"x\"]\n",
                ForbiddenKind::Gitmodules,
            ),
            (
                "100644",
                "rust-toolchain",
                b"nightly\n",
                ForbiddenKind::RustToolchainOverride,
            ),
            (
                "100644",
                "rust-toolchain.toml",
                b"[toolchain]\n",
                ForbiddenKind::RustToolchainOverride,
            ),
            (
                "100644",
                "ci/__pycache__/foo.cpython-312.pyc",
                b"pyc",
                ForbiddenKind::PythonBytecode,
            ),
            (
                "100644",
                "scripts/evil.pyc",
                b"pyc",
                ForbiddenKind::PythonBytecode,
            ),
            (
                "100644",
                concat!("Experimental", "/sneaky.rs"),
                b"fn main() {}",
                ForbiddenKind::CaseCollidingExperimental,
            ),
            (
                "100644",
                concat!("EXPERIMENTAL", "/sneaky.rs"),
                b"fn main() {}",
                ForbiddenKind::CaseCollidingExperimental,
            ),
            (
                "100644",
                ".CARGO/config.toml",
                b"[build]\n",
                ForbiddenKind::CargoConfigOverride,
            ),
            (
                "100644",
                "crates/sub/.Cargo/config",
                b"[build]\n",
                ForbiddenKind::CargoConfigOverride,
            ),
            (
                "100644",
                ".CARGO",
                b"override",
                ForbiddenKind::CargoConfigOverride,
            ),
            (
                "100644",
                "Rust-Toolchain",
                b"nightly\n",
                ForbiddenKind::RustToolchainOverride,
            ),
            (
                "100644",
                "RUST-TOOLCHAIN.TOML",
                b"[toolchain]\n",
                ForbiddenKind::RustToolchainOverride,
            ),
            (
                "100644",
                "rust-toolchain.bak",
                b"nightly\n",
                ForbiddenKind::RustToolchainOverride,
            ),
            (
                "100644",
                "tools/sub/Rust-Toolchain.override",
                b"nightly\n",
                ForbiddenKind::RustToolchainOverride,
            ),
            (
                "120000",
                "trusted/link.rs",
                b"lib.rs",
                ForbiddenKind::TrustedSymlink,
            ),
            (
                "120000",
                "trusted/audit/src/in_tree_link.rs",
                b"../Cargo.toml",
                ForbiddenKind::TrustedSymlink,
            ),
            (
                "120000",
                "trusted",
                b"other_dir",
                ForbiddenKind::TrustedSymlink,
            ),
            (
                "120000",
                "a/escape_rel",
                b"../../etc/passwd",
                ForbiddenKind::SymlinkEscapeOrAbsolute,
            ),
            (
                "120000",
                "a/escape_abs",
                b"/etc/passwd",
                ForbiddenKind::SymlinkEscapeOrAbsolute,
            ),
        ];

        for (idx, (mode, path, content, expected_kind)) in bad_cases.iter().enumerate() {
            let commit = create_commit(
                &repo,
                &[],
                &[SyntheticEntry {
                    mode,
                    path,
                    content,
                }],
                &format!("bad-{idx}"),
            );
            let violations = repo.find_forbidden_overrides(&commit).unwrap();
            assert!(
                violations.iter().any(|v| v.kind == *expected_kind),
                "expected {:?} for path `{path}`, got {violations:?}",
                expected_kind
            );
        }
    }

    #[test]
    fn rejects_chained_symlink_escape() {
        let dir = tempfile::tempdir().unwrap();
        let repo = BareRepo::init_bare(dir.path()).unwrap();
        let commit = create_commit(
            &repo,
            &[],
            &[
                SyntheticEntry {
                    mode: "120000",
                    path: "dir/hop1",
                    content: b"../hop2",
                },
                SyntheticEntry {
                    mode: "120000",
                    path: "hop2",
                    content: b"../outside",
                },
            ],
            "chained escape",
        );
        let violations = repo.find_forbidden_overrides(&commit).unwrap();
        assert!(
            violations
                .iter()
                .any(|v| v.kind == ForbiddenKind::SymlinkEscapeOrAbsolute)
        );
    }

    #[test]
    fn rejects_symlink_loop() {
        let dir = tempfile::tempdir().unwrap();
        let repo = BareRepo::init_bare(dir.path()).unwrap();
        let commit = create_commit(
            &repo,
            &[],
            &[
                SyntheticEntry {
                    mode: "120000",
                    path: "a",
                    content: b"b",
                },
                SyntheticEntry {
                    mode: "120000",
                    path: "b",
                    content: b"a",
                },
            ],
            "loop",
        );
        let violations = repo.find_forbidden_overrides(&commit).unwrap();
        assert!(
            violations
                .iter()
                .any(|v| v.kind == ForbiddenKind::SymlinkEscapeOrAbsolute)
        );
    }

    #[test]
    fn rejects_gitlink_submodule_mode_160000() {
        let entries = vec![TreeEntry {
            mode: "160000".to_string(),
            obj_type: "commit".to_string(),
            oid: "a".repeat(40),
            path: "vendor/evil-submod".to_string(),
        }];
        let violations = scan_tree_entries(&entries, |_| Ok(Vec::new())).unwrap();
        assert_eq!(violations.len(), 1);
        assert_eq!(violations[0].kind, ForbiddenKind::GitSubmodule);
        assert_eq!(violations[0].path, "vendor/evil-submod");
    }
}
