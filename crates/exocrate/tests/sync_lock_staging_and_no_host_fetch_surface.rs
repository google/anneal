// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `exocrate` lockfile symlink rejection, long version
//! slugs, staging cleanup resilience, and `--no-default-features` pure APIs.

#![forbid(unsafe_code)]

use std::io::ErrorKind;
#[cfg(feature = "host-fetch")]
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use exocrate::{
    Config, DynamicConfig, RemoteArchive, VerifiedArchiveEntry, check_path_component, macro_util,
    verify_and_read_tar_zst_entries, verify_sha256_bytes,
};
#[cfg(feature = "host-fetch")]
use exocrate::{Location, ResolvedOrInstalled, Source, VerifiedLocalArchive};
use sha2::Digest as _;

#[cfg(feature = "host-fetch")]
static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

#[cfg(feature = "host-fetch")]
struct TempDir {
    path: PathBuf,
}

#[cfg(feature = "host-fetch")]
impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
        let raw = std::env::temp_dir()
            .join(format!("exocrate-sync-test-{prefix}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&raw);
        fs::create_dir_all(&raw).unwrap();
        let path = fs::canonicalize(&raw).unwrap();
        Self { path }
    }
}

#[cfg(feature = "host-fetch")]
impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn wrap_raw_zstd_frame(payload: &[u8]) -> Vec<u8> {
    const MAX_RAW_BLOCK: usize = 128 * 1024;
    let mut out = Vec::new();
    // Zstandard frame magic + single-segment FHD with 4-byte FCS.
    out.extend_from_slice(&0xFD2F_B528u32.to_le_bytes());
    out.push(0xA0);
    out.extend_from_slice(&(payload.len() as u32).to_le_bytes());
    let mut offset = 0;
    while offset < payload.len() {
        let end = (offset + MAX_RAW_BLOCK).min(payload.len());
        let chunk = &payload[offset..end];
        let is_last = end == payload.len();
        let header = ((chunk.len() as u32) << 3) | u32::from(is_last);
        out.extend_from_slice(&header.to_le_bytes()[..3]);
        out.extend_from_slice(chunk);
        offset = end;
    }
    out
}

fn build_tar_zst_single_file(rel_path: &str, data: &[u8]) -> (Vec<u8>, [u8; 32]) {
    let mut tar_bytes = Vec::new();
    {
        let mut builder = tar::Builder::new(&mut tar_bytes);
        let mut header = tar::Header::new_gnu();
        header.set_entry_type(tar::EntryType::Regular);
        header.set_size(data.len() as u64);
        header.set_mode(0o644);
        header.set_cksum();
        builder.append_data(&mut header, rel_path, data).unwrap();
        builder.finish().unwrap();
    }
    let archive = wrap_raw_zstd_frame(&tar_bytes);
    let sha: [u8; 32] = sha2::Sha256::digest(&archive).into();
    (archive, sha)
}

#[cfg(feature = "host-fetch")]
fn write_archive_fixture(
    dir: &Path,
    name: &str,
    rel_path: &str,
    data: &[u8],
) -> (PathBuf, [u8; 32]) {
    let (bytes, sha) = build_tar_zst_single_file(rel_path, data);
    let path = dir.join(name);
    fs::write(&path, &bytes).unwrap();
    (path, sha)
}

#[cfg(all(feature = "host-fetch", unix))]
#[test]
fn symlink_lockfile_fails_closed_without_touching_target_or_dst() {
    let tmp = TempDir::new("symlock");
    let custom = tmp.path.join("cache");
    let exo_dir = custom.join("exo");
    fs::create_dir_all(&exo_dir).unwrap();
    let dst = exo_dir.join("v1");
    let lock_path = exo_dir.join("v1.lock");
    let outside = tmp.path.join("outside_secret.txt");
    fs::write(&outside, b"untouched").unwrap();
    std::os::unix::fs::symlink(&outside, &lock_path).unwrap();

    let (archive_path, _) = write_archive_fixture(&tmp.path, "ok.tar.zst", "bin/tool", b"ok");
    let cfg = Config::new(&["exo"], "v1");
    let err = cfg
        .resolve_installation_dir_or_install(Location::Custom(custom), Source::Local(archive_path))
        .unwrap_err();
    assert_eq!(err.kind(), ErrorKind::InvalidInput, "{err}");
    assert!(err.to_string().contains("Lock path exists and is not a regular file"), "{err}");
    assert_eq!(fs::read(&outside).unwrap(), b"untouched");
    assert!(!dst.exists());
}

#[cfg(feature = "host-fetch")]
#[test]
fn long_version_slug_200_bytes_installs_and_resolves_cleanly() {
    let tmp = TempDir::new("longslug");
    let custom = tmp.path.join("cache");
    let (archive_path, sha) =
        write_archive_fixture(&tmp.path, "long.tar.zst", "bin/exo", b"payload-200");

    let long_slug = "v".repeat(200);
    let cfg = DynamicConfig::try_new(["exo"], &long_slug).unwrap();
    assert_eq!(cfg.version_slug().len(), 200);

    let (installed_dir, state1) = cfg
        .resolve_installation_dir_or_install(
            Location::Custom(custom.clone()),
            Source::VerifiedLocal(VerifiedLocalArchive { path: archive_path.clone(), sha256: sha }),
        )
        .unwrap();
    assert_eq!(state1, ResolvedOrInstalled::NewlyInstalled);
    assert_eq!(fs::read(installed_dir.join("bin/exo")).unwrap(), b"payload-200");

    let (resolved_dir, state2) = cfg
        .resolve_installation_dir_or_install(
            Location::Custom(custom.clone()),
            Source::VerifiedLocal(VerifiedLocalArchive { path: archive_path, sha256: sha }),
        )
        .unwrap();
    assert_eq!(state2, ResolvedOrInstalled::ResolvedExisting);
    assert_eq!(resolved_dir, installed_dir);
    assert_eq!(cfg.resolve_installation_dir(Location::Custom(custom)).unwrap(), installed_dir);
}

#[cfg(feature = "host-fetch")]
#[test]
fn legacy_staging_file_does_not_block_and_corrupt_archive_cleans_residue() {
    let tmp = TempDir::new("staging");
    let custom = tmp.path.join("cache");
    let exo_dir = custom.join("exo");
    fs::create_dir_all(&exo_dir).unwrap();

    // Legacy `<dst>.staging` regular file must never block installation.
    let ok_dst = exo_dir.join("good");
    fs::write(exo_dir.join("good.staging"), b"legacy-file").unwrap();
    let (ok_arch, ok_sha) =
        write_archive_fixture(&tmp.path, "good.tar.zst", "bin/ok", b"clean-extract");
    let ok_cfg = DynamicConfig::try_new(["exo"], "good").unwrap();
    let (dir, state) = ok_cfg
        .resolve_installation_dir_or_install(
            Location::Custom(custom.clone()),
            Source::VerifiedLocal(VerifiedLocalArchive { path: ok_arch, sha256: ok_sha }),
        )
        .unwrap();
    assert_eq!(state, ResolvedOrInstalled::NewlyInstalled);
    assert_eq!(dir, ok_dst);
    assert_eq!(fs::read(dir.join("bin/ok")).unwrap(), b"clean-extract");

    // Corrupt archive whose SHA matches its corrupt bytes fails extraction and
    // leaves zero `.staging-*` residue or target directory behind.
    let bad_dst = exo_dir.join("bad");
    fs::write(exo_dir.join("bad.staging"), b"legacy-bad-file").unwrap();
    let corrupt_bytes = b"not-a-valid-zstd-tar-stream";
    let corrupt_sha: [u8; 32] = sha2::Sha256::digest(corrupt_bytes).into();
    let bad_arch = tmp.path.join("bad.tar.zst");
    fs::write(&bad_arch, corrupt_bytes).unwrap();
    let bad_cfg = DynamicConfig::try_new(["exo"], "bad").unwrap();
    let err = bad_cfg
        .resolve_installation_dir_or_install(
            Location::Custom(custom),
            Source::VerifiedLocal(VerifiedLocalArchive { path: bad_arch, sha256: corrupt_sha }),
        )
        .unwrap_err();
    assert!(
        matches!(err.kind(), ErrorKind::InvalidData | ErrorKind::Other),
        "unexpected error kind: {err}"
    );
    assert!(
        !err.to_string().contains("SHA-256"),
        "expected extraction failure after SHA match: {err}"
    );
    assert!(!bad_dst.exists());

    let leftover_staging: Vec<String> = fs::read_dir(&exo_dir)
        .unwrap()
        .flatten()
        .filter_map(|e| {
            let name = e.file_name().to_string_lossy().into_owned();
            name.starts_with(".staging-").then_some(name)
        })
        .collect();
    assert!(leftover_staging.is_empty(), "leftover staging dirs: {leftover_staging:?}");
}

#[test]
fn pure_rust_archive_and_macro_util_surface() {
    assert_eq!(macro_util::encode_hex::<0, 0>(&[]), []);
    assert_eq!(macro_util::encode_hex::<4, 8>(&[0x01, 0x23, 0xab, 0xef]), *b"0123abef");
    assert_ne!(macro_util::pack("linux"), macro_util::pack("macos"));
    assert_eq!(macro_util::decode_hex(&"aa".repeat(32)), Some([0xaa; 32]));
    assert!(macro_util::decode_hex("short").is_none());

    let const_hash = macro_util::Sha256::new().update(b"abc").finalize();
    assert_eq!(
        macro_util::encode_hex::<32, 64>(&const_hash),
        *b"ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );

    const CFG: Config = Config::new(&["exo"], "v1");
    assert_eq!(CFG.rel_dir_path(), &["exo"]);
    assert_eq!(CFG.version_slug(), "v1");
    let dyn_cfg = DynamicConfig::try_new(["exo", "sub"], "v2").unwrap();
    assert_eq!(dyn_cfg.rel_dir_path(), &["exo".to_owned(), "sub".to_owned()]);
    assert_eq!(dyn_cfg.version_slug(), "v2");

    let _remote = RemoteArchive { url: "https://example.invalid/a.tar.zst", sha256: [0x11; 32] };
    assert!(check_path_component("valid-component_1").is_ok());
    assert!(check_path_component("..").is_err());

    let (archive_bytes, archive_sha) = build_tar_zst_single_file("bin/pure", b"pure-bytes");
    assert!(verify_sha256_bytes(&archive_bytes, &archive_sha).is_ok());
    let wrong_sha = [0xff; 32];
    let sha_err = verify_sha256_bytes(&archive_bytes, &wrong_sha).unwrap_err();
    assert_eq!(sha_err.kind(), ErrorKind::InvalidData);

    let entries = verify_and_read_tar_zst_entries(archive_bytes.as_slice(), Some(archive_sha))
        .expect("pure-Rust tar.zst verification must succeed without host-fetch");
    assert_eq!(
        entries,
        vec![VerifiedArchiveEntry { path: "bin/pure".to_owned(), bytes: b"pure-bytes".to_vec() }]
    );
}
