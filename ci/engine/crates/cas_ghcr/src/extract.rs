// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Streaming SHA-256 verified safe `tar` and `tar+zstd` rootfs/artifact
//! extractor.
//!
//! Security invariants enforced fail-closed on every tar entry:
//! - Rejects `..` path components, absolute paths, Windows prefixes, and NUL
//!   bytes.
//! - Rejects setuid (`0o4000`) and setgid (`0o2000`) mode bits.
//! - Rejects character devices, block devices, FIFOs, and unknown special entry
//!   types.
//! - Rejects hardlinks escaping the extraction root or referencing
//!   symlinks/missing files.
//! - Rejects symlinks with absolute targets or relative targets escaping the
//!   extraction root.
//! - Verifies no ancestor path component inside the extraction root is a
//!   symlink and opens
//!   extracted regular files with `O_NOFOLLOW` on Unix to defeat
//!   symlink-following writes.
//! - Streams into a private staging directory and verifies the exact
//!   byte-for-byte
//!   `sha256:<64hex>` digest before committing to the destination directory.

use std::collections::BTreeMap;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read};
use std::path::{Component, Path, PathBuf};

use anneal_ci_model::{hex_encode, is_lower_hex};
use ruzstd::decoding::StreamingDecoder;
use sha2::{Digest as _, Sha256};
use tar::{Archive, EntryType};

use crate::CasError;

/// Compression framing for verified archive extraction.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArchiveCompression {
    /// Raw uncompressed `.tar` stream.
    None,
    /// Zstandard-compressed `.tar.zst` stream (decoded in pure Rust via
    /// `ruzstd`).
    Zstd,
}

/// Canonical sidecar filename storing extracted OCI image `config.Env`
/// alongside a rootfs.
pub const OCI_ENV_SIDECAR_FILENAME: &str = "oci-env.json";

/// Summary returned after safe extraction succeeds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractReport {
    pub files_extracted: usize,
    pub dirs_extracted: usize,
    pub symlinks_extracted: usize,
    pub hardlinks_extracted: usize,
    pub bytes_extracted: u64,
    pub verified_sha256: Option<String>,
    pub oci_env: BTreeMap<String, String>,
}

/// Parse OCI image configuration environment variables (`config.Env` array,
/// `Env` array,
/// raw `["KEY=VAL", ...]` array, or `{"KEY": "VAL"}` object) into a
/// deterministic map.
pub fn parse_oci_config_env(bytes: &[u8]) -> Result<BTreeMap<String, String>, CasError> {
    let val: serde_json::Value = serde_json::from_slice(bytes)
        .map_err(|e| CasError::Protocol(format!("invalid OCI config/env JSON: {e}")))?;

    let mut out = BTreeMap::new();
    match val {
        serde_json::Value::Array(arr) => {
            parse_env_kv_array(&arr, &mut out)?;
        }
        serde_json::Value::Object(map) => {
            if let Some(cfg_val) = map.get("config") {
                if let Some(cfg_obj) = cfg_val.as_object()
                    && let Some(env_val) = cfg_obj.get("Env").or_else(|| cfg_obj.get("env"))
                    && !env_val.is_null()
                {
                    let arr = env_val.as_array().ok_or_else(|| {
                        CasError::Protocol("OCI `config.Env` must be a JSON array".to_string())
                    })?;
                    parse_env_kv_array(arr, &mut out)?;
                }
            } else if let Some(env_val) = map.get("Env").or_else(|| map.get("env")) {
                if !env_val.is_null() {
                    let arr = env_val.as_array().ok_or_else(|| {
                        CasError::Protocol("OCI `Env` field must be a JSON array".to_string())
                    })?;
                    parse_env_kv_array(arr, &mut out)?;
                }
            } else {
                for (k, v) in map {
                    let Some(s) = v.as_str() else {
                        return Err(CasError::Protocol(format!(
                            "OCI env entry `{k}` must have a string value"
                        )));
                    };
                    if !k.is_empty() {
                        out.insert(k, s.to_string());
                    }
                }
            }
        }
        _ => {
            return Err(CasError::Protocol(
                "OCI config/env JSON must be an object or array".to_string(),
            ));
        }
    }
    Ok(out)
}

fn parse_env_kv_array(
    arr: &[serde_json::Value],
    out: &mut BTreeMap<String, String>,
) -> Result<(), CasError> {
    for entry in arr {
        let Some(s) = entry.as_str() else {
            return Err(CasError::Protocol(
                "OCI `Env` entries must be `KEY=VALUE` strings".to_string(),
            ));
        };
        if let Some((k, v)) = s.split_once('=')
            && !k.is_empty()
        {
            out.insert(k.to_string(), v.to_string());
        }
    }
    Ok(())
}

/// Canonical sidecar path written alongside `rootfs_dir` by
/// [`crate::OciClient::extract_rootfs_from_manifest`].
///
/// When `rootfs_dir` is named `rootfs` (e.g. `<cache>/env/rootfs`), writes
/// `<cache>/env/oci-env.json`;
/// otherwise writes `<rootfs_dir>.oci-env.json` so sibling extracted rootfs
/// directories never collide.
pub fn oci_env_sidecar_path(rootfs_dir: &Path) -> PathBuf {
    if rootfs_dir.file_name().is_some_and(|n| n == "rootfs")
        && let Some(parent) = rootfs_dir.parent()
        && !parent.as_os_str().is_empty()
    {
        return parent.join(OCI_ENV_SIDECAR_FILENAME);
    }
    if let Some(name) = rootfs_dir.file_name() {
        let mut suffixed = name.to_os_string();
        suffixed.push(".oci-env.json");
        return rootfs_dir.with_file_name(suffixed);
    }
    rootfs_dir.join(OCI_ENV_SIDECAR_FILENAME)
}

/// Ordered candidate locations checked when loading optional OCI image
/// `config.Env` for `rootfs_dir`.
pub fn oci_env_sidecar_candidates(rootfs_dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    if let Some(name) = rootfs_dir.file_name() {
        let mut suffixed = name.to_os_string();
        suffixed.push(".oci-env.json");
        out.push(rootfs_dir.with_file_name(suffixed));
    }
    out.push(rootfs_dir.join(OCI_ENV_SIDECAR_FILENAME));
    if let Some(parent) = rootfs_dir.parent()
        && !parent.as_os_str().is_empty()
    {
        out.push(parent.join(OCI_ENV_SIDECAR_FILENAME));
        out.push(parent.join("oci-config.json"));
    }
    out
}

/// Write extracted OCI image `config.Env` sidecar JSON alongside `rootfs_dir`.
pub fn write_oci_env_for_rootfs(
    rootfs_dir: &Path,
    env: &BTreeMap<String, String>,
) -> Result<PathBuf, CasError> {
    let path = oci_env_sidecar_path(rootfs_dir);
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|source| CasError::Io {
            path: Some(parent.to_path_buf()),
            source,
        })?;
    }
    let bytes = serde_json::to_vec_pretty(env)
        .map_err(|e| CasError::Protocol(format!("failed to serialize OCI env sidecar: {e}")))?;
    fs::write(&path, bytes).map_err(|source| CasError::Io {
        path: Some(path.clone()),
        source,
    })?;
    Ok(path)
}

/// Load optional OCI image `config.Env` sidecar JSON associated with
/// `rootfs_dir` (refusing symlinks).
pub fn load_oci_env_for_rootfs(rootfs_dir: &Path) -> Result<BTreeMap<String, String>, CasError> {
    for cand in oci_env_sidecar_candidates(rootfs_dir) {
        match fs::symlink_metadata(&cand) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(source) => {
                return Err(CasError::Io {
                    path: Some(cand),
                    source,
                });
            }
            Ok(_) => {
                let file = open_regular_nofollow(&cand)?;
                let mut bytes = Vec::new();
                file.take(1024 * 1024)
                    .read_to_end(&mut bytes)
                    .map_err(|source| CasError::Io {
                        path: Some(cand),
                        source,
                    })?;
                return parse_oci_config_env(&bytes);
            }
        }
    }
    Ok(BTreeMap::new())
}

/// Wraps any `Read` stream and computes an incremental SHA-256 digest over
/// every byte read.
pub struct HashingReader<R> {
    inner: R,
    hasher: Sha256,
    bytes_read: u64,
}

impl<R: Read> HashingReader<R> {
    pub fn new(inner: R) -> Self {
        Self {
            inner,
            hasher: Sha256::new(),
            bytes_read: 0,
        }
    }

    pub fn bytes_read(&self) -> u64 {
        self.bytes_read
    }

    /// Consume any unread trailing bytes (e.g. tar zero-block padding after
    /// EOF) so the
    /// computed SHA-256 reflects the complete underlying stream, then return
    /// `sha256:<64hex>`.
    pub fn finish_and_drain(mut self) -> Result<(String, u64), io::Error> {
        let mut sink = [0u8; 8192];
        loop {
            let n = self.read(&mut sink)?;
            if n == 0 {
                break;
            }
        }
        let hex = hex_encode(&self.hasher.finalize());
        Ok((format!("sha256:{hex}"), self.bytes_read))
    }
}

impl<R: Read> Read for HashingReader<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.inner.read(buf)?;
        if n > 0 {
            self.hasher.update(&buf[..n]);
            self.bytes_read = self.bytes_read.saturating_add(n as u64);
        }
        Ok(n)
    }
}

/// Normalize and validate an expected SHA-256 digest string (`sha256:<64hex>`
/// or `<64hex>`).
pub fn normalize_sha256_digest(expected: &str) -> Result<String, CasError> {
    let hex = expected.strip_prefix("sha256:").unwrap_or(expected);
    if !is_lower_hex(hex, 64) {
        return Err(CasError::InvalidDigest(expected.to_string()));
    }
    Ok(format!("sha256:{hex}"))
}

/// Compute `sha256:<64hex>` over an in-memory byte slice.
pub fn sha256_digest_prefixed(bytes: &[u8]) -> String {
    format!("sha256:{}", hex_encode(&Sha256::digest(bytes)))
}

/// Verify an in-memory byte slice matches `expected` (`sha256:<64hex>` or
/// `<64hex>`).
pub fn verify_sha256_bytes(bytes: &[u8], expected: &str) -> Result<String, CasError> {
    let norm = normalize_sha256_digest(expected)?;
    let actual = sha256_digest_prefixed(bytes);
    if actual != norm {
        return Err(CasError::DigestMismatch {
            expected: norm,
            actual,
        });
    }
    Ok(actual)
}

/// Open a regular file on Unix with `O_NOFOLLOW`, rejecting symlinks,
/// directories, and special files.
pub fn open_regular_nofollow(path: &Path) -> Result<File, CasError> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        // O_NOFOLLOW = 0x20000 on x86_64/aarch64 Linux; use libc constant?
        // Wait: we don't depend on libc directly,
        // so check symlink_metadata AND pass platform O_NOFOLLOW via
        // custom_flags only where standard or check both.
        // Note: on Linux x86_64 O_NOFOLLOW is 0o400000 (0x20000); on aarch64
        // Linux O_NOFOLLOW is 0o100000 (0x10000)!
        // Let's use exact cfg(target_arch) constants AND lstat + fstat
        // verification!
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
        const O_NOFOLLOW_FLAG: i32 = 0o400000;
        #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
        const O_NOFOLLOW_FLAG: i32 = 0o100000;
        #[cfg(target_os = "macos")]
        const O_NOFOLLOW_FLAG: i32 = 0x0100;
        #[cfg(any(
            all(
                target_os = "linux",
                any(
                    target_arch = "x86_64",
                    target_arch = "x86",
                    target_arch = "aarch64",
                    target_arch = "arm"
                )
            ),
            target_os = "macos"
        ))]
        opts.custom_flags(O_NOFOLLOW_FLAG);
    }

    let lmeta = fs::symlink_metadata(path).map_err(|source| CasError::Io {
        path: Some(path.to_path_buf()),
        source,
    })?;
    if lmeta.file_type().is_symlink() {
        return Err(CasError::UnsafeExtraction {
            entry: path.display().to_string(),
            reason: "refusing to open symlink (O_NOFOLLOW)".to_string(),
        });
    }
    if !lmeta.file_type().is_file() {
        return Err(CasError::UnsafeExtraction {
            entry: path.display().to_string(),
            reason: "target is not a regular file (S_ISREG)".to_string(),
        });
    }

    let file = opts.open(path).map_err(|source| CasError::Io {
        path: Some(path.to_path_buf()),
        source,
    })?;
    let fmeta = file.metadata().map_err(|source| CasError::Io {
        path: Some(path.to_path_buf()),
        source,
    })?;
    if !fmeta.file_type().is_file() {
        return Err(CasError::UnsafeExtraction {
            entry: path.display().to_string(),
            reason: "opened descriptor is not a regular file (S_ISREG)".to_string(),
        });
    }
    Ok(file)
}

/// Stream-verify a compressed or uncompressed archive (`tar` or `tar+zstd`)
/// against
/// `expected_sha256` and extract safely into `dest_dir` via a private staging
/// directory.
///
/// If either tar entry validation OR the streaming SHA-256 check fails, staging
/// is cleaned up
/// and `dest_dir` is left completely untouched.
pub fn extract_verified_archive_stream<R: Read>(
    reader: R,
    expected_sha256: &str,
    compression: ArchiveCompression,
    dest_dir: &Path,
) -> Result<ExtractReport, CasError> {
    let expected = normalize_sha256_digest(expected_sha256)?;

    // Ensure parent exists so we can create an atomic-rename-compatible sibling
    // staging dir.
    let parent = dest_dir.parent().unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent).map_err(|source| CasError::Io {
        path: Some(parent.to_path_buf()),
        source,
    })?;
    let staging = tempfile::Builder::new()
        .prefix(".anneal-extract-stage-")
        .tempdir_in(parent)
        .map_err(|source| CasError::Io {
            path: Some(parent.to_path_buf()),
            source,
        })?;

    let mut hashing = HashingReader::new(reader);
    let mut report = match compression {
        ArchiveCompression::None => extract_safe_tar_stream(&mut hashing, staging.path())?,
        ArchiveCompression::Zstd => {
            let mut zstd_reader =
                StreamingDecoder::new(&mut hashing).map_err(|e| CasError::Decompression(e.to_string()))?;
            extract_safe_tar_stream(&mut zstd_reader, staging.path())?
        }
    };

    let (actual_digest, _total_bytes) = hashing.finish_and_drain().map_err(|source| CasError::Io {
        path: None,
        source,
    })?;
    if actual_digest != expected {
        return Err(CasError::DigestMismatch {
            expected,
            actual: actual_digest,
        });
    }
    report.verified_sha256 = Some(actual_digest);

    commit_staging_dir(staging.path(), dest_dir)?;
    Ok(report)
}

/// Extract a verified `.tar.zst` (or `.tar`) file from disk using `O_NOFOLLOW`
/// + `S_ISREG`.
pub fn extract_verified_archive_file(
    archive_path: &Path,
    expected_sha256: &str,
    compression: ArchiveCompression,
    dest_dir: &Path,
) -> Result<ExtractReport, CasError> {
    let file = open_regular_nofollow(archive_path)?;
    extract_verified_archive_stream(file, expected_sha256, compression, dest_dir)
}

/// Extract an uncompressed tar stream directly into `dest_dir`, enforcing all
/// safety invariants.
pub fn extract_safe_tar_stream<R: Read>(
    reader: R,
    dest_dir: &Path,
) -> Result<ExtractReport, CasError> {
    fs::create_dir_all(dest_dir).map_err(|source| CasError::Io {
        path: Some(dest_dir.to_path_buf()),
        source,
    })?;

    let mut archive = Archive::new(reader);
    let entries = archive.entries().map_err(|source| CasError::Io {
        path: Some(dest_dir.to_path_buf()),
        source,
    })?;

    let mut report = ExtractReport {
        files_extracted: 0,
        dirs_extracted: 0,
        symlinks_extracted: 0,
        hardlinks_extracted: 0,
        bytes_extracted: 0,
        verified_sha256: None,
        oci_env: BTreeMap::new(),
    };

    for entry_res in entries {
        let mut entry = entry_res.map_err(|source| CasError::Io {
            path: Some(dest_dir.to_path_buf()),
            source,
        })?;

        let raw_path = entry
            .path()
            .map_err(|source| CasError::Io {
                path: Some(dest_dir.to_path_buf()),
                source,
            })?
            .into_owned();
        let entry_display = raw_path.display().to_string();

        // 1. Validate mode bits (reject setuid 0o4000 and setgid 0o2000).
        let mode = entry.header().mode().map_err(|source| CasError::Io {
            path: Some(raw_path.clone()),
            source,
        })?;
        if (mode & 0o6000) != 0 {
            return Err(CasError::UnsafeExtraction {
                entry: entry_display,
                reason: format!("setuid/setgid bits are forbidden (mode 0o{mode:o})"),
            });
        }

        let entry_type = entry.header().entry_type();

        // 2. Reject devices, FIFOs, and unknown special nodes immediately.
        match entry_type {
            EntryType::Char | EntryType::Block => {
                return Err(CasError::UnsafeExtraction {
                    entry: entry_display,
                    reason: "character/block device nodes are forbidden".to_string(),
                });
            }
            EntryType::Fifo => {
                return Err(CasError::UnsafeExtraction {
                    entry: entry_display,
                    reason: "FIFO special nodes are forbidden".to_string(),
                });
            }
            EntryType::Regular
            | EntryType::Continuous
            | EntryType::Directory
            | EntryType::Symlink
            | EntryType::Link => {}
            other => {
                return Err(CasError::UnsafeExtraction {
                    entry: entry_display,
                    reason: format!("unsupported or hazardous tar entry type `{other:?}`"),
                });
            }
        }

        // 3. Validate entry path (reject absolute, `..`, prefixes, NUL bytes).
        let rel_components = sanitize_tar_rel_path(&raw_path, &entry_display)?;
        if rel_components.is_empty() {
            // Root directory `.` entry is harmless if it's a directory.
            if entry_type == EntryType::Directory {
                continue;
            }
            return Err(CasError::UnsafeExtraction {
                entry: entry_display,
                reason: "non-directory entry cannot target archive root".to_string(),
            });
        }

        let target_path = join_components(dest_dir, &rel_components);

        // 4. Reject any symlink along ancestor components inside `dest_dir`.
        ensure_safe_parent_dirs(dest_dir, &rel_components[..rel_components.len() - 1], &entry_display)?;

        // Also check the target itself if it already exists: never overwrite
        // through a symlink!
        if let Ok(existing) = fs::symlink_metadata(&target_path)
            && existing.file_type().is_symlink()
        {
            return Err(CasError::UnsafeExtraction {
                entry: entry_display,
                reason: "refusing to overwrite or traverse pre-existing symlink".to_string(),
            });
        }

        match entry_type {
            EntryType::Directory => {
                if let Ok(existing) = fs::symlink_metadata(&target_path) {
                    if !existing.is_dir() {
                        return Err(CasError::UnsafeExtraction {
                            entry: entry_display,
                            reason: "directory entry conflicts with existing non-directory"
                                .to_string(),
                        });
                    }
                } else {
                    fs::create_dir(&target_path).map_err(|source| CasError::Io {
                        path: Some(target_path.clone()),
                        source,
                    })?;
                }
                set_safe_permissions(&target_path, mode | 0o700)?;
                report.dirs_extracted += 1;
            }
            EntryType::Regular | EntryType::Continuous => {
                let mut file = create_regular_nofollow(&target_path)?;
                let written = io::copy(&mut entry, &mut file).map_err(|source| CasError::Io {
                    path: Some(target_path.clone()),
                    source,
                })?;
                set_safe_permissions(&target_path, mode & 0o0777)?;
                report.files_extracted += 1;
                report.bytes_extracted = report.bytes_extracted.saturating_add(written);
            }
            EntryType::Symlink => {
                let link_target = entry
                    .link_name()
                    .map_err(|source| CasError::Io {
                        path: Some(raw_path.clone()),
                        source,
                    })?
                    .ok_or_else(|| CasError::UnsafeExtraction {
                        entry: entry_display.clone(),
                        reason: "symlink entry missing link target".to_string(),
                    })?;
                validate_symlink_target(&rel_components, &link_target, &entry_display)?;
                #[cfg(unix)]
                {
                    std::os::unix::fs::symlink(link_target.as_ref(), &target_path).map_err(
                        |source| CasError::Io {
                            path: Some(target_path.clone()),
                            source,
                        },
                    )?;
                }
                #[cfg(not(unix))]
                {
                    return Err(CasError::UnsafeExtraction {
                        entry: entry_display,
                        reason: "symlink extraction requires Unix platform".to_string(),
                    });
                }
                report.symlinks_extracted += 1;
            }
            EntryType::Link => {
                let link_target = entry
                    .link_name()
                    .map_err(|source| CasError::Io {
                        path: Some(raw_path.clone()),
                        source,
                    })?
                    .ok_or_else(|| CasError::UnsafeExtraction {
                        entry: entry_display.clone(),
                        reason: "hardlink entry missing link target".to_string(),
                    })?;
                let target_comps = sanitize_tar_rel_path(link_target.as_ref(), &entry_display)?;
                if target_comps.is_empty() {
                    return Err(CasError::UnsafeExtraction {
                        entry: entry_display,
                        reason: "hardlink target cannot be empty".to_string(),
                    });
                }
                // Verify every component of the hardlink target stays strictly
                // inside `dest_dir`
                // and has zero symlink ancestors or symlink target!
                verify_no_symlink_components(dest_dir, &target_comps, &entry_display)?;
                let existing_target = join_components(dest_dir, &target_comps);
                let target_meta =
                    fs::symlink_metadata(&existing_target).map_err(|_| CasError::UnsafeExtraction {
                        entry: entry_display.clone(),
                        reason: format!(
                            "hardlink target `{}` does not exist inside extraction root",
                            link_target.display()
                        ),
                    })?;
                if !target_meta.file_type().is_file() {
                    return Err(CasError::UnsafeExtraction {
                        entry: entry_display,
                        reason: "hardlink target must be a regular file inside extraction root"
                            .to_string(),
                    });
                }
                fs::hard_link(&existing_target, &target_path).map_err(|source| CasError::Io {
                    path: Some(target_path.clone()),
                    source,
                })?;
                report.hardlinks_extracted += 1;
            }
            _ => unreachable!(),
        }
    }

    Ok(report)
}

/// Sanitize a tar archive path into clean `Normal` components, rejecting
/// absolute paths,
/// `..` parent traversal, Windows prefixes, and NUL bytes.
fn sanitize_tar_rel_path(path: &Path, entry_display: &str) -> Result<Vec<String>, CasError> {
    let raw_str = path.to_string_lossy();
    if raw_str.contains('\0') {
        return Err(CasError::UnsafeExtraction {
            entry: entry_display.to_string(),
            reason: "path contains NUL byte".to_string(),
        });
    }
    if raw_str.starts_with('/') || raw_str.starts_with('\\') {
        return Err(CasError::UnsafeExtraction {
            entry: entry_display.to_string(),
            reason: "absolute path is forbidden".to_string(),
        });
    }

    let mut out = Vec::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(seg) => {
                let s = seg.to_string_lossy().into_owned();
                if s.is_empty() || s == "." || s == ".." {
                    return Err(CasError::UnsafeExtraction {
                        entry: entry_display.to_string(),
                        reason: format!("invalid path component `{s}`"),
                    });
                }
                out.push(s);
            }
            Component::ParentDir => {
                return Err(CasError::UnsafeExtraction {
                    entry: entry_display.to_string(),
                    reason: "parent directory traversal `..` is forbidden".to_string(),
                });
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(CasError::UnsafeExtraction {
                    entry: entry_display.to_string(),
                    reason: "absolute or prefixed path is forbidden".to_string(),
                });
            }
        }
    }
    Ok(out)
}

/// Validate that a symlink target is relative and resolves strictly inside the
/// extraction root.
fn validate_symlink_target(
    link_components: &[String],
    target: &Path,
    entry_display: &str,
) -> Result<(), CasError> {
    let target_str = target.to_string_lossy();
    if target_str.is_empty() || target_str.contains('\0') {
        return Err(CasError::UnsafeExtraction {
            entry: entry_display.to_string(),
            reason: "symlink target is empty or contains NUL".to_string(),
        });
    }
    if target.is_absolute() || target_str.starts_with('/') || target_str.starts_with('\\') {
        return Err(CasError::UnsafeExtraction {
            entry: entry_display.to_string(),
            reason: format!("absolute symlink target `{target_str}` escapes extraction root"),
        });
    }

    // Starting directory depth is parent of the symlink (e.g. `a/b/link` ->
    // depth 2).
    let mut depth: isize = link_components.len().saturating_sub(1) as isize;
    for comp in target.components() {
        match comp {
            Component::CurDir => {}
            Component::Normal(_) => depth += 1,
            Component::ParentDir => {
                depth -= 1;
                if depth < 0 {
                    return Err(CasError::UnsafeExtraction {
                        entry: entry_display.to_string(),
                        reason: format!(
                            "relative symlink target `{target_str}` escapes extraction root"
                        ),
                    });
                }
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(CasError::UnsafeExtraction {
                    entry: entry_display.to_string(),
                    reason: format!("symlink target `{target_str}` is absolute/prefixed"),
                });
            }
        }
    }
    Ok(())
}

fn join_components(root: &Path, components: &[String]) -> PathBuf {
    let mut p = root.to_path_buf();
    for c in components {
        p.push(c);
    }
    p
}

/// Create parent directories step-by-step while rejecting any symlink component
/// along the path.
fn ensure_safe_parent_dirs(
    root: &Path,
    parents: &[String],
    entry_display: &str,
) -> Result<(), CasError> {
    let mut cur = root.to_path_buf();
    for seg in parents {
        cur.push(seg);
        match fs::symlink_metadata(&cur) {
            Ok(meta) => {
                if meta.file_type().is_symlink() {
                    return Err(CasError::UnsafeExtraction {
                        entry: entry_display.to_string(),
                        reason: format!(
                            "refusing to traverse symlink directory component `{seg}`"
                        ),
                    });
                }
                if !meta.is_dir() {
                    return Err(CasError::UnsafeExtraction {
                        entry: entry_display.to_string(),
                        reason: format!("parent path component `{seg}` is not a directory"),
                    });
                }
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                fs::create_dir(&cur).map_err(|source| CasError::Io {
                    path: Some(cur.clone()),
                    source,
                })?;
            }
            Err(source) => {
                return Err(CasError::Io {
                    path: Some(cur),
                    source,
                });
            }
        }
    }
    Ok(())
}

/// Ensure none of the components under `root` is a symlink.
fn verify_no_symlink_components(
    root: &Path,
    components: &[String],
    entry_display: &str,
) -> Result<(), CasError> {
    let mut cur = root.to_path_buf();
    for seg in components {
        cur.push(seg);
        let meta = fs::symlink_metadata(&cur).map_err(|_| CasError::UnsafeExtraction {
            entry: entry_display.to_string(),
            reason: format!("path component `{seg}` does not exist inside extraction root"),
        })?;
        if meta.file_type().is_symlink() {
            return Err(CasError::UnsafeExtraction {
                entry: entry_display.to_string(),
                reason: format!("refusing to follow symlink component `{seg}`"),
            });
        }
    }
    Ok(())
}

fn create_regular_nofollow(path: &Path) -> Result<File, CasError> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt as _;
        #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
        const O_NOFOLLOW_FLAG: i32 = 0o400000;
        #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
        const O_NOFOLLOW_FLAG: i32 = 0o100000;
        #[cfg(target_os = "macos")]
        const O_NOFOLLOW_FLAG: i32 = 0x0100;
        #[cfg(any(
            all(
                target_os = "linux",
                any(
                    target_arch = "x86_64",
                    target_arch = "x86",
                    target_arch = "aarch64",
                    target_arch = "arm"
                )
            ),
            target_os = "macos"
        ))]
        opts.custom_flags(O_NOFOLLOW_FLAG);
    }
    opts.open(path).map_err(|source| CasError::Io {
        path: Some(path.to_path_buf()),
        source,
    })
}

fn set_safe_permissions(path: &Path, mode: u32) -> Result<(), CasError> {
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let safe_mode = mode & 0o0777;
        fs::set_permissions(path, fs::Permissions::from_mode(safe_mode)).map_err(|source| {
            CasError::Io {
                path: Some(path.to_path_buf()),
                source,
            }
        })?;
    }
    #[cfg(not(unix))]
    let _ = (path, mode);
    Ok(())
}

/// Commit extracted contents from `staging` into `dest_dir` (merging safely if
/// `dest_dir`
/// already exists, or renaming atomically if `dest_dir` does not yet exist).
fn commit_staging_dir(staging: &Path, dest_dir: &Path) -> Result<(), CasError> {
    if !dest_dir.exists() {
        fs::rename(staging, dest_dir).map_err(|source| CasError::Io {
            path: Some(dest_dir.to_path_buf()),
            source,
        })?;
        return Ok(());
    }
    merge_dir_contents(staging, dest_dir)
}

fn merge_dir_contents(src: &Path, dst: &Path) -> Result<(), CasError> {
    fs::create_dir_all(dst).map_err(|source| CasError::Io {
        path: Some(dst.to_path_buf()),
        source,
    })?;
    for entry_res in fs::read_dir(src).map_err(|source| CasError::Io {
        path: Some(src.to_path_buf()),
        source,
    })? {
        let entry = entry_res.map_err(|source| CasError::Io {
            path: Some(src.to_path_buf()),
            source,
        })?;
        let src_path = entry.path();
        let dst_path = dst.join(entry.file_name());
        let meta = fs::symlink_metadata(&src_path).map_err(|source| CasError::Io {
            path: Some(src_path.clone()),
            source,
        })?;
        if meta.file_type().is_dir() {
            if let Ok(dst_meta) = fs::symlink_metadata(&dst_path) {
                if dst_meta.file_type().is_dir() {
                    merge_dir_contents(&src_path, &dst_path)?;
                    continue;
                }
                fs::remove_file(&dst_path).map_err(|source| CasError::Io {
                    path: Some(dst_path.clone()),
                    source,
                })?;
            }
            fs::rename(&src_path, &dst_path).map_err(|source| CasError::Io {
                path: Some(dst_path),
                source,
            })?;
        } else {
            if let Ok(dst_meta) = fs::symlink_metadata(&dst_path) {
                if dst_meta.file_type().is_dir() {
                    fs::remove_dir_all(&dst_path).map_err(|source| CasError::Io {
                        path: Some(dst_path.clone()),
                        source,
                    })?;
                } else {
                    fs::remove_file(&dst_path).map_err(|source| CasError::Io {
                        path: Some(dst_path.clone()),
                        source,
                    })?;
                }
            }
            fs::rename(&src_path, &dst_path).map_err(|source| CasError::Io {
                path: Some(dst_path),
                source,
            })?;
        }
    }
    Ok(())
}

#[cfg(test)]
#[allow(clippy::unwrap_used, clippy::expect_used, clippy::panic)]
mod tests {
    use super::*;
    use std::io::Write as _;
    use tar::{Builder, Header};

    fn make_raw_tar_entry(
        path_bytes: &[u8],
        mode: u32,
        entry_type: EntryType,
        link_bytes: Option<&[u8]>,
        data: &[u8],
    ) -> Vec<u8> {
        let mut header = Header::new_ustar();
        header.set_mode(mode);
        header.set_size(data.len() as u64);
        header.set_entry_type(entry_type);
        // Write raw path directly into header bytes to bypass `tar::Builder`
        // safety checks
        // when constructing adversarial test archives.
        let raw = header.as_mut_bytes();
        raw[0..100].fill(0);
        let name_len = path_bytes.len().min(100);
        raw[..name_len].copy_from_slice(&path_bytes[..name_len]);
        if let Some(link) = link_bytes {
            raw[157..257].fill(0);
            let link_len = link.len().min(100);
            raw[157..157 + link_len].copy_from_slice(&link[..link_len]);
        }
        header.set_cksum();

        let mut buf = Vec::new();
        buf.extend_from_slice(header.as_bytes());
        buf.extend_from_slice(data);
        let rem = data.len() % 512;
        if rem != 0 {
            buf.resize(buf.len() + (512 - rem), 0);
        }
        // Two 512-byte zero EOF blocks.
        buf.resize(buf.len() + 1024, 0);
        buf
    }

    #[test]
    fn extracts_valid_tar_with_safe_relative_symlink_and_hardlink() {
        let mut tar_bytes = Vec::new();
        {
            let mut b = Builder::new(&mut tar_bytes);

            let mut dir_h = Header::new_gnu();
            dir_h.set_entry_type(EntryType::Directory);
            dir_h.set_mode(0o755);
            dir_h.set_size(0);
            dir_h.set_cksum();
            b.append_data(&mut dir_h, "sub", io::empty()).unwrap();

            let data = b"hello safe world\n";
            let mut file_h = Header::new_gnu();
            file_h.set_entry_type(EntryType::Regular);
            file_h.set_mode(0o644);
            file_h.set_size(data.len() as u64);
            file_h.set_cksum();
            b.append_data(&mut file_h, "sub/file.txt", &data[..]).unwrap();

            let mut sym_h = Header::new_gnu();
            sym_h.set_entry_type(EntryType::Symlink);
            sym_h.set_mode(0o777);
            sym_h.set_size(0);
            sym_h.set_cksum();
            b.append_link(&mut sym_h, "sub/sym.txt", "file.txt").unwrap();

            let mut hl_h = Header::new_gnu();
            hl_h.set_entry_type(EntryType::Link);
            hl_h.set_mode(0o644);
            hl_h.set_size(0);
            hl_h.set_cksum();
            b.append_link(&mut hl_h, "sub/hard.txt", "sub/file.txt")
                .unwrap();

            b.finish().unwrap();
        }

        let digest = sha256_digest_prefixed(&tar_bytes);
        let tmp = tempfile::tempdir().unwrap();
        let dest = tmp.path().join("rootfs");
        let report = extract_verified_archive_stream(
            &tar_bytes[..],
            &digest,
            ArchiveCompression::None,
            &dest,
        )
        .unwrap();
        assert_eq!(report.files_extracted, 1);
        assert_eq!(report.symlinks_extracted, 1);
        assert_eq!(report.hardlinks_extracted, 1);
        assert_eq!(
            fs::read_to_string(dest.join("sub/file.txt")).unwrap(),
            "hello safe world\n"
        );
        assert_eq!(
            fs::read_to_string(dest.join("sub/hard.txt")).unwrap(),
            "hello safe world\n"
        );
    }

    #[test]
    fn rejects_dotdot_absolute_setuid_setgid_device_fifo_and_escaping_links() {
        let attacks: Vec<(&str, Vec<u8>)> = vec![
            (
                "dotdot path traversal",
                make_raw_tar_entry(b"../escape.txt", 0o644, EntryType::Regular, None, b"evil"),
            ),
            (
                "nested dotdot traversal",
                make_raw_tar_entry(b"a/../../escape.txt", 0o644, EntryType::Regular, None, b"evil"),
            ),
            (
                "absolute path",
                make_raw_tar_entry(b"/etc/evil", 0o644, EntryType::Regular, None, b"evil"),
            ),
            (
                "setuid bit",
                make_raw_tar_entry(b"bin/suid", 0o4755, EntryType::Regular, None, b"evil"),
            ),
            (
                "setgid bit",
                make_raw_tar_entry(b"bin/sgid", 0o2755, EntryType::Regular, None, b"evil"),
            ),
            (
                "char device node",
                make_raw_tar_entry(b"dev/null", 0o666, EntryType::Char, None, b""),
            ),
            (
                "block device node",
                make_raw_tar_entry(b"dev/sda", 0o660, EntryType::Block, None, b""),
            ),
            (
                "fifo node",
                make_raw_tar_entry(b"tmp/pipe", 0o644, EntryType::Fifo, None, b""),
            ),
            (
                "absolute symlink escape",
                make_raw_tar_entry(
                    b"a/link",
                    0o777,
                    EntryType::Symlink,
                    Some(b"/etc/passwd"),
                    b"",
                ),
            ),
            (
                "relative symlink escape",
                make_raw_tar_entry(
                    b"a/link",
                    0o777,
                    EntryType::Symlink,
                    Some(b"../../etc/passwd"),
                    b"",
                ),
            ),
            (
                "hardlink escape dotdot",
                make_raw_tar_entry(
                    b"a/hard",
                    0o644,
                    EntryType::Link,
                    Some(b"../../etc/passwd"),
                    b"",
                ),
            ),
            (
                "hardlink absolute target",
                make_raw_tar_entry(
                    b"a/hard",
                    0o644,
                    EntryType::Link,
                    Some(b"/etc/passwd"),
                    b"",
                ),
            ),
        ];

        for (label, archive_bytes) in attacks {
            let tmp = tempfile::tempdir().unwrap();
            let err = extract_safe_tar_stream(&archive_bytes[..], tmp.path()).unwrap_err();
            assert!(
                matches!(err, CasError::UnsafeExtraction { .. }),
                "attack `{label}` expected UnsafeExtraction, got {err:?}"
            );
        }
    }

    #[test]
    fn rejects_symlink_following_two_entry_write_attack() {
        // Entry 1 plants an intra-root symlink `sub -> real`; Entry 2 tries to
        // write `sub/pwn.txt`
        // through the symlink. Must fail closed!
        let mut tar_bytes = Vec::new();
        {
            let mut b = Builder::new(&mut tar_bytes);
            let mut dir_h = Header::new_gnu();
            dir_h.set_entry_type(EntryType::Directory);
            dir_h.set_mode(0o755);
            dir_h.set_size(0);
            dir_h.set_cksum();
            b.append_data(&mut dir_h, "real", io::empty()).unwrap();

            let mut sym_h = Header::new_gnu();
            sym_h.set_entry_type(EntryType::Symlink);
            sym_h.set_mode(0o777);
            sym_h.set_size(0);
            sym_h.set_cksum();
            b.append_link(&mut sym_h, "sub", "real").unwrap();

            let mut file_h = Header::new_gnu();
            file_h.set_entry_type(EntryType::Regular);
            file_h.set_mode(0o644);
            file_h.set_size(3);
            file_h.set_cksum();
            b.append_data(&mut file_h, "sub/pwn.txt", &b"pwn"[..])
                .unwrap();

            b.finish().unwrap();
        }
        let tmp = tempfile::tempdir().unwrap();
        let err = extract_safe_tar_stream(&tar_bytes[..], tmp.path()).unwrap_err();
        assert!(matches!(err, CasError::UnsafeExtraction { .. }));
    }

    #[test]
    fn digest_mismatch_leaves_destination_uncommitted() {
        let mut tar_bytes = Vec::new();
        {
            let mut b = Builder::new(&mut tar_bytes);
            let mut h = Header::new_gnu();
            h.set_entry_type(EntryType::Regular);
            h.set_mode(0o644);
            h.set_size(4);
            h.set_cksum();
            b.append_data(&mut h, "ok.txt", &b"data"[..]).unwrap();
            b.finish().unwrap();
        }
        let wrong_digest = format!("sha256:{}", "0".repeat(64));
        let tmp = tempfile::tempdir().unwrap();
        let dest = tmp.path().join("never-created");
        let err = extract_verified_archive_stream(
            &tar_bytes[..],
            &wrong_digest,
            ArchiveCompression::None,
            &dest,
        )
        .unwrap_err();
        assert!(matches!(err, CasError::DigestMismatch { .. }));
        assert!(
            !dest.exists(),
            "dest_dir must not be committed when SHA-256 verification fails"
        );
    }

    #[test]
    fn extracts_verified_zstd_tar_archive_with_host_zstd_compressor() {
        let mut tar_bytes = Vec::new();
        {
            let mut b = Builder::new(&mut tar_bytes);
            let mut h = Header::new_gnu();
            h.set_entry_type(EntryType::Regular);
            h.set_mode(0o755);
            h.set_size(12);
            h.set_cksum();
            b.append_data(&mut h, "bin/hello", &b"#!/bin/sh\ne\n"[..])
                .unwrap();
            b.finish().unwrap();
        }
        // Compress using `zstd` CLI (verified pure-Rust decompression via
        // `ruzstd`).
        let mut child = std::process::Command::new("zstd")
            .args(["-q", "-c", "-"])
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        child.stdin.as_mut().unwrap().write_all(&tar_bytes).unwrap();
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success());
        let zst_bytes = out.stdout;

        let digest = sha256_digest_prefixed(&zst_bytes);
        let tmp = tempfile::tempdir().unwrap();
        let dest = tmp.path().join("zst-rootfs");
        let report = extract_verified_archive_stream(
            &zst_bytes[..],
            &digest,
            ArchiveCompression::Zstd,
            &dest,
        )
        .unwrap();
        assert_eq!(report.files_extracted, 1);
        assert_eq!(report.verified_sha256.as_deref(), Some(digest.as_str()));
        assert_eq!(fs::read(dest.join("bin/hello")).unwrap(), b"#!/bin/sh\ne\n");
    }

    #[test]
    fn parses_and_roundtrips_oci_config_env_sidecar_formats() {
        let oci_cfg = br#"{
            "architecture": "amd64",
            "os": "linux",
            "config": {
                "Env": [
                    "PATH=/opt/anneal-lean/bin:/opt/cargo/bin:/usr/bin:/bin",
                    "RUSTUP_HOME=/opt/rustup",
                    "CARGO_HOME=/opt/cargo",
                    "NIX_CONFIG=experimental-features = nix-command flakes"
                ]
            }
        }"#;
        let parsed = parse_oci_config_env(oci_cfg).unwrap();
        assert_eq!(
            parsed.get("PATH").map(String::as_str),
            Some("/opt/anneal-lean/bin:/opt/cargo/bin:/usr/bin:/bin")
        );
        assert_eq!(parsed.get("RUSTUP_HOME").map(String::as_str), Some("/opt/rustup"));
        assert_eq!(parsed.get("CARGO_HOME").map(String::as_str), Some("/opt/cargo"));
        assert_eq!(
            parsed.get("NIX_CONFIG").map(String::as_str),
            Some("experimental-features = nix-command flakes")
        );

        let arr_parsed = parse_oci_config_env(br#"["FOO=bar=baz","EMPTY="]"#).unwrap();
        assert_eq!(arr_parsed.get("FOO").map(String::as_str), Some("bar=baz"));
        assert_eq!(arr_parsed.get("EMPTY").map(String::as_str), Some(""));

        let tmp = tempfile::tempdir().unwrap();
        let rootfs = tmp.path().join("rootfs");
        fs::create_dir_all(&rootfs).unwrap();
        let sidecar = write_oci_env_for_rootfs(&rootfs, &parsed).unwrap();
        assert_eq!(sidecar, tmp.path().join("oci-env.json"));
        let loaded = load_oci_env_for_rootfs(&rootfs).unwrap();
        assert_eq!(loaded, parsed);

        // Symlinked oci-env.json sidecar MUST fail closed (O_NOFOLLOW).
        #[cfg(unix)]
        {
            let sym_root = tmp.path().join("sym-env");
            let sym_rootfs = sym_root.join("rootfs");
            fs::create_dir_all(&sym_rootfs).unwrap();
            std::os::unix::fs::symlink(&sidecar, sym_root.join("oci-env.json")).unwrap();
            let err = load_oci_env_for_rootfs(&sym_rootfs).unwrap_err();
            assert!(matches!(err, CasError::UnsafeExtraction { .. }));
        }
    }
}
