// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `exocrate` covering `Source::from_remote_or_mirror`
//! URL parsing edges, `Location::UserGlobal` environment resolution, and
//! non-blocking FIFO rejection on `Source::Local`.

#![forbid(unsafe_code)]

#[cfg(all(feature = "host-fetch", target_os = "linux"))]
use std::path::PathBuf;
#[cfg(feature = "host-fetch")]
use std::{io::ErrorKind, path::Path};

#[cfg(all(feature = "host-fetch", target_os = "linux"))]
use exocrate::ResolvedOrInstalled;
#[cfg(all(feature = "host-fetch", unix))]
use exocrate::{DynamicConfig, Location};
#[cfg(feature = "host-fetch")]
use exocrate::{RemoteArchive, Source, VerifiedLocalArchive};

#[cfg(all(feature = "host-fetch", target_os = "linux"))]
fn write_sample_tar_zst(path: &Path) {
    let mut tar_bytes = Vec::new();
    {
        let mut builder = tar::Builder::new(&mut tar_bytes);
        let payload = b"ok";
        let mut header = tar::Header::new_gnu();
        header.set_size(payload.len() as u64);
        header.set_mode(0o644);
        header.set_cksum();
        builder.append_data(&mut header, "bin/hello.txt", &payload[..]).expect("append entry");
        builder.finish().expect("finish tar");
    }
    let compressed = zstd::stream::encode_all(&tar_bytes[..], 1).expect("zstd encode");
    std::fs::write(path, compressed).expect("write tar.zst");
}

#[cfg(feature = "host-fetch")]
#[test]
fn mirror_url_parsing_edge_matrix() {
    let mirror_dir = Path::new("/tmp/exocrate-mirror");
    let sha = [0x5Au8; 32];

    for bad_url in [
        "https://example.invalid/releases/",
        "https://example.invalid/releases/.",
        "https://example.invalid/releases/..",
        "https://example.invalid/CON.tar.zst",
        "https://example.invalid/CON .tar.zst",
        "https://example.invalid/tool ",
        "https://example.invalid/a.",
        "https://example.invalid?a/b.tar.zst",
        "https://example.invalid#a/b.tar.zst",
    ] {
        let remote = RemoteArchive { url: bad_url, sha256: sha };
        let Err(err) = Source::from_remote_or_mirror(remote, Some(mirror_dir)) else {
            panic!("invalid mirror URL `{bad_url}` must fail");
        };
        assert_eq!(err.kind(), ErrorKind::InvalidInput, "url={bad_url}: {err}");
    }

    for (good_url, expected_file) in [
        ("mirror.invalid/sub/tool.tar.zst", "tool.tar.zst"),
        ("https://example.invalid/a/b/c.tar.zst?x=1&y=2#frag", "c.tar.zst"),
    ] {
        let remote = RemoteArchive { url: good_url, sha256: sha };
        match Source::from_remote_or_mirror(remote, Some(mirror_dir)) {
            Ok(Source::VerifiedLocal(v)) => assert_eq!(
                v,
                VerifiedLocalArchive { path: mirror_dir.join(expected_file), sha256: sha },
                "url={good_url}"
            ),
            Ok(_) => panic!("expected VerifiedLocal for `{good_url}`"),
            Err(err) => panic!("valid mirror URL `{good_url}` failed: {err}"),
        }
    }
}

#[cfg(all(feature = "host-fetch", target_os = "linux"))]
#[test]
fn user_global_child_process_resolution_edges() {
    const CASE_ENV: &str = "EXOCRATE_USER_GLOBAL_CHILD_CASE";
    const ARCHIVE_ENV: &str = "EXOCRATE_USER_GLOBAL_ARCHIVE";

    if let Ok(case) = std::env::var(CASE_ENV) {
        let cfg = DynamicConfig::try_new(["exo-pkg", "sub"], "v1").expect("valid config");
        match case.as_str() {
            "xdg" => {
                let xdg = PathBuf::from(std::env::var_os("XDG_CACHE_HOME").expect("XDG"));
                let archive = PathBuf::from(std::env::var_os(ARCHIVE_ENV).expect("archive"));
                let expected = xdg.join("exo-pkg").join("sub").join("v1");
                let (dir1, st1) = cfg
                    .resolve_installation_dir_or_install(
                        Location::UserGlobal,
                        Source::Local(archive.clone()),
                    )
                    .expect("install under XDG_CACHE_HOME");
                assert_eq!(st1, ResolvedOrInstalled::NewlyInstalled);
                assert_eq!(dir1, expected);
                assert_eq!(std::fs::read(dir1.join("bin/hello.txt")).unwrap(), b"ok");
                let (dir2, st2) = cfg
                    .resolve_installation_dir_or_install(
                        Location::UserGlobal,
                        Source::Local(archive),
                    )
                    .expect("resolve existing under XDG_CACHE_HOME");
                assert_eq!(st2, ResolvedOrInstalled::ResolvedExisting);
                assert_eq!(dir2, expected);
                assert_eq!(cfg.resolve_installation_dir(Location::UserGlobal).unwrap(), expected);
            }
            "home" => {
                let home = PathBuf::from(std::env::var_os("HOME").expect("HOME"));
                let archive = PathBuf::from(std::env::var_os(ARCHIVE_ENV).expect("archive"));
                let expected = home.join(".cache").join("exo-pkg").join("sub").join("v1");
                let (dir1, st1) = cfg
                    .resolve_installation_dir_or_install(
                        Location::UserGlobal,
                        Source::Local(archive.clone()),
                    )
                    .expect("install under HOME/.cache");
                assert_eq!(st1, ResolvedOrInstalled::NewlyInstalled);
                assert_eq!(dir1, expected);
                let (dir2, st2) = cfg
                    .resolve_installation_dir_or_install(
                        Location::UserGlobal,
                        Source::Local(archive),
                    )
                    .expect("resolve existing under HOME/.cache");
                assert_eq!(st2, ResolvedOrInstalled::ResolvedExisting);
                assert_eq!(dir2, expected);
                assert_eq!(cfg.resolve_installation_dir(Location::UserGlobal).unwrap(), expected);
            }
            "unset" => {
                // With `XDG_CACHE_HOME` and `HOME` unset, `dirs::cache_dir`
                // either returns `None` (`"cache dir not found"`) or falls back
                // to `/etc/passwd` (`"Managed directory does not exist"`).
                let err = cfg
                    .resolve_installation_dir(Location::UserGlobal)
                    .expect_err("uninstalled UserGlobal cache must fail resolve");
                assert_eq!(err.kind(), ErrorKind::NotFound, "{err}");
                let msg = err.to_string();
                assert!(
                    msg.contains("cache dir not found")
                        || msg.contains("Managed directory does not exist"),
                    "unexpected NotFound diagnostic: {msg}"
                );
            }
            "relative_xdg" => {
                // Non-absolute `XDG_CACHE_HOME` must be ignored in favor of
                // `$HOME/.cache`.
                let home = PathBuf::from(std::env::var_os("HOME").expect("HOME"));
                let archive = PathBuf::from(std::env::var_os(ARCHIVE_ENV).expect("archive"));
                let expected = home.join(".cache").join("exo-pkg").join("sub").join("v1");
                let (dir, st) = cfg
                    .resolve_installation_dir_or_install(
                        Location::UserGlobal,
                        Source::Local(archive),
                    )
                    .expect("ignore relative XDG_CACHE_HOME and use HOME/.cache");
                assert_eq!(st, ResolvedOrInstalled::ResolvedExisting);
                assert_eq!(dir, expected);
            }
            other => panic!("unexpected child case `{other}`"),
        }
        println!("USER_GLOBAL_CHILD_OK:{case}");
        return;
    }

    let tmp = tempfile::tempdir().expect("tempdir");
    let archive = tmp.path().join("pkg.tar.zst");
    write_sample_tar_zst(&archive);
    let xdg_root = tmp.path().join("xdg_cache");
    let home_root = tmp.path().join("home_dir");
    std::fs::create_dir_all(&xdg_root).unwrap();
    std::fs::create_dir_all(&home_root).unwrap();

    let exe = std::env::current_exe().expect("current_exe");
    for case in ["xdg", "home", "relative_xdg", "unset"] {
        let mut cmd = std::process::Command::new(&exe);
        cmd.args(["--exact", "user_global_child_process_resolution_edges", "--nocapture"])
            .env_clear()
            .env(CASE_ENV, case);
        match case {
            "xdg" => {
                cmd.env(ARCHIVE_ENV, &archive).env("XDG_CACHE_HOME", &xdg_root);
            }
            "home" => {
                cmd.env(ARCHIVE_ENV, &archive).env("XDG_CACHE_HOME", "").env("HOME", &home_root);
            }
            "relative_xdg" => {
                cmd.env(ARCHIVE_ENV, &archive)
                    .env("XDG_CACHE_HOME", "relative/cache")
                    .env("HOME", &home_root);
            }
            "unset" => {}
            _ => unreachable!(),
        }
        let out = cmd.output().expect("spawn child test");
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "child `{case}` failed: stdout={stdout}\nstderr={stderr}");
        let sentinel = format!("USER_GLOBAL_CHILD_OK:{case}");
        assert!(stdout.contains(&sentinel), "child `{case}` missing `{sentinel}`:\n{stdout}");
    }
}

#[cfg(all(feature = "host-fetch", unix))]
#[test]
fn unix_fifo_local_source_fails_without_blocking() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let fifo = tmp.path().join("fifo.tar.zst");
    let status = std::process::Command::new("mkfifo").arg(&fifo).status().expect("run mkfifo");
    assert!(status.success(), "mkfifo failed: {status}");

    let cfg = DynamicConfig::try_new(["exo-fifo"], "v1").expect("valid config");
    let dst_root = tmp.path().join("custom");
    let (tx, rx) = std::sync::mpsc::channel();
    let dst_clone = dst_root.clone();
    let handle = std::thread::spawn(move || {
        let res = cfg
            .resolve_installation_dir_or_install(Location::Custom(dst_clone), Source::Local(fifo));
        let _ = tx.send(res);
    });
    let err = rx
        .recv_timeout(std::time::Duration::from_secs(2))
        .expect("FIFO local source blocked past 2s timeout")
        .expect_err("FIFO local source must fail closed without blocking");
    handle.join().expect("fifo thread panicked");
    assert_eq!(err.kind(), ErrorKind::InvalidInput, "{err}");
    assert!(err.to_string().contains("not a regular file"), "{err}");
    assert!(
        std::fs::symlink_metadata(dst_root.join("exo-fifo").join("v1")).is_err(),
        "destination dir must not be created when FIFO source is rejected"
    );
}
