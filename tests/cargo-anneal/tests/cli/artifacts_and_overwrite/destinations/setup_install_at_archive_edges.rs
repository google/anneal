// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Output,
};

use super::*;

fn write_tar_zst(path: &Path, dirs: &[(&str, u32)], files: &[(&str, &[u8], u32)]) {
    let file = fs::File::create(path).expect("create test archive");
    let encoder = zstd::Encoder::new(file, 1).expect("create zstd encoder");
    let mut builder = tar::Builder::new(encoder);
    for (name, mode) in dirs {
        let mut header = tar::Header::new_gnu();
        header.set_entry_type(tar::EntryType::Directory);
        header.set_size(0);
        header.set_mode(*mode);
        header.set_cksum();
        builder.append_data(&mut header, name, std::io::empty()).expect("append dir");
    }
    for (name, data, mode) in files {
        let mut header = tar::Header::new_gnu();
        header.set_entry_type(tar::EntryType::Regular);
        header.set_size(data.len() as u64);
        header.set_mode(*mode);
        header.set_cksum();
        builder.append_data(&mut header, name, *data).expect("append file");
    }
    builder.into_inner().expect("finish tar stream").finish().expect("finish zstd stream");
}

fn install_custom(archive: Option<&Path>, root: &Path) -> Result<PathBuf, String> {
    cargo_anneal::setup::install_at(
        archive.map(Path::to_path_buf),
        exocrate::Location::Custom(root.to_path_buf()),
    )
}

fn sibling_with(dir: &Path, suffix: &str) -> PathBuf {
    let mut name = dir.file_name().expect("bundle file name").to_os_string();
    name.push(suffix);
    dir.parent().expect("bundle parent").join(name)
}

fn cli_setup(route: Route, workdir: &Path, cache: &Path, extra_args: &[&str]) -> Output {
    let mut cmd = command(route, workdir);
    cmd.env("XDG_CACHE_HOME", cache).env("HOME", cache).arg("setup");
    cmd.args(extra_args);
    cmd.output().unwrap_or_else(|e| panic!("run {route:?} setup: {e}"))
}

fn assert_err_contains(res: Result<PathBuf, String>, needle: &str) {
    let err = res.expect_err(needle);
    assert!(err.contains(needle), "expected {needle:?} in {err:?}");
}

fn assert_only_lock_files(root: &Path) {
    let cache_dir = root.join("anneal").join("toolchain");
    assert!(cache_dir.is_dir(), "expected exocrate app dir in {}", root.display());
    for entry in fs::read_dir(&cache_dir).expect("read exocrate app dir") {
        let path = entry.expect("entry").path();
        let name = path.file_name().expect("file name").to_string_lossy();
        assert!(
            name.ends_with(".lock") && fs::symlink_metadata(&path).expect("meta").is_file(),
            "unexpected leftover in {}: {}",
            cache_dir.display(),
            path.display()
        );
    }
}

#[cfg(unix)]
fn set_mode(path: &Path, mode: u32) {
    use std::os::unix::fs::PermissionsExt as _;
    // SAFETY: `geteuid` takes no pointers and cannot fail.
    if unsafe { libc::geteuid() } != 0 {
        fs::set_permissions(path, fs::Permissions::from_mode(mode)).expect("set permissions");
    }
}

#[test]
fn install_at_archive_input_errors_and_cold_seed_cleanup() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let root = tmp.path().join("custom");
    fs::create_dir(&root).expect("create custom root");

    // Discovery without an installed bundle must fail closed and stay read-
    // only.
    let err = install_custom(None, &root).expect_err("cold install(None) must fail");
    assert!(
        err.contains("the alpha archive has not been pinned")
            || err.contains("requires x86-64 Linux with glibc"),
        "{err}"
    );
    assert_eq!(fs::read_dir(&root).expect("read root").count(), 0);

    // Missing archive and non-regular directory inputs fail without leaving
    // seeds.
    let missing = tmp.path().join("missing.tar.zst");
    let err = install_custom(Some(&missing), &root).expect_err("missing archive fails");
    assert!(err.contains("failed to install Anneal toolchain:"), "{err}");
    assert_eq!(fs::read_dir(&root).expect("read root").count(), 0);

    let as_dir = tmp.path().join("not-a-file.tar.zst");
    fs::create_dir(&as_dir).expect("create archive dir");
    let err = install_custom(Some(&as_dir), &root).expect_err("dir archive fails");
    assert!(err.contains("local archive path is not a regular file"), "{err}");
    assert_eq!(fs::read_dir(&root).expect("read root").count(), 0);

    // Corrupt archives must remove uncommitted cold seeds rather than keeping
    // partial `.incomplete` directories behind.
    let corrupt = tmp.path().join("corrupt.tar.zst");
    fs::write(&corrupt, b"not zstd").expect("write corrupt");
    let err = install_custom(Some(&corrupt), &root).expect_err("corrupt archive fails");
    assert!(err.contains("failed to install Anneal toolchain:"), "{err}");
    assert_only_lock_files(&root);

    for route in [Route::Direct, Route::Cargo] {
        let out = cli_setup(
            route,
            tmp.path(),
            &root,
            &["--local-archive", as_dir.to_str().expect("utf8 path")],
        );
        assert_result(&out, 1, "", "local archive path is not a regular file");
        assert!(out.stdout.is_empty(), "{out:?}");
    }
}

#[test]
fn install_at_reinstall_replacement_incomplete_and_permissions() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let root = tmp.path().join("custom");
    let cold_root = tmp.path().join("cold-reserved");
    fs::create_dir(&root).expect("create root");
    fs::create_dir(&cold_root).expect("create cold root");

    let v1 = tmp.path().join("v1.tar.zst");
    write_tar_zst(
        &v1,
        &[("sub", 0o755)],
        &[("a.txt", b"v1-a", 0o644), ("sub/b.txt", b"v1-b", 0o644)],
    );
    let dir = install_custom(Some(&v1), &root).expect("cold install");
    assert!(dir.starts_with(&root));
    assert!(!sibling_with(&dir, ".incomplete").exists());
    assert!(!dir.join(".incomplete").exists());
    assert_eq!(install_custom(None, &root).expect("reuse existing"), dir);

    // Reserved top-level `.incomplete` file or directory fails closed on both
    // cold and warm roots without mutating existing bundles or leaving cold
    // seeds.
    let bad_file = tmp.path().join("bad-file.tar.zst");
    write_tar_zst(&bad_file, &[], &[(".incomplete", b"x", 0o644), ("k.txt", b"k", 0o644)]);
    let bad_dir = tmp.path().join("bad-dir.tar.zst");
    write_tar_zst(&bad_dir, &[(".incomplete", 0o755)], &[("k.txt", b"k", 0o644)]);
    for bad in [&bad_file, &bad_dir] {
        let err = install_custom(Some(bad), &cold_root).expect_err("reject reserved cold");
        assert!(err.contains("reserved top-level .incomplete"), "{err}");
        assert_only_lock_files(&cold_root);
        let err = install_custom(Some(bad), &root).expect_err("reject reserved warm");
        assert!(err.contains("reserved top-level .incomplete"), "{err}");
    }
    assert_eq!(fs::read(dir.join("a.txt")).expect("v1 preserved"), b"v1-a");

    // Nested `.incomplete` below top-level is allowed, and read-only
    // directories in both the old bundle and new archive are normalized cleanly
    // across full swap.
    #[cfg(unix)]
    {
        set_mode(&dir.join("sub"), 0o555);
        set_mode(&dir, 0o555);
    }
    let v2 = tmp.path().join("v2.tar.zst");
    write_tar_zst(
        &v2,
        &[("ro", 0o555)],
        &[("ro/c.txt", b"v2-c", 0o444), ("ro/.incomplete", b"nested", 0o644)],
    );
    let reinstalled = install_custom(Some(&v2), &root).expect("reinstall with ro dirs");
    assert_eq!(reinstalled, dir);
    assert!(!dir.join("a.txt").exists(), "old entry must be removed");
    assert!(!dir.join("sub").exists(), "old dir must be removed");
    assert_eq!(fs::read(dir.join("ro/c.txt")).expect("read v2 file"), b"v2-c");
    assert_eq!(fs::read(dir.join("ro/.incomplete")).expect("nested ok"), b"nested");
    #[cfg(unix)]
    set_mode(&dir, 0o755);

    // Corrupt warm reinstall must leave the existing bundle completely intact.
    let corrupt = tmp.path().join("corrupt.tar.zst");
    fs::write(&corrupt, b"corrupt").expect("write corrupt");
    assert_err_contains(
        install_custom(Some(&corrupt), &root),
        "failed to install Anneal toolchain:",
    );
    assert_eq!(fs::read(dir.join("ro/c.txt")).expect("v2 intact"), b"v2-c");

    // No stray `.staging-*`, `.backup-*`, or `.incomplete` artifacts may
    // remain.
    let mut names: Vec<_> = fs::read_dir(dir.parent().expect("bundle parent"))
        .expect("list cache parent")
        .map(|e| e.expect("entry").file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    let slug = dir.file_name().expect("slug").to_string_lossy();
    assert_eq!(
        names,
        vec![slug.to_string(), format!("{slug}.lock"), format!("{slug}.reinstall.lock")]
    );
}

#[cfg(unix)]
#[test]
fn install_at_rejects_marker_and_lock_edge_states() {
    use std::os::unix::fs::symlink;

    let tmp = tempfile::tempdir().expect("tempdir");
    let root = tmp.path().join("custom");
    fs::create_dir(&root).expect("create root");

    let v1 = tmp.path().join("v1.tar.zst");
    write_tar_zst(&v1, &[], &[("marker.txt", b"v1", 0o644)]);
    let v2 = tmp.path().join("v2.tar.zst");
    write_tar_zst(&v2, &[], &[("marker.txt", b"v2", 0o644)]);
    let dir = install_custom(Some(&v1), &root).expect("initial install");

    let lock = sibling_with(&dir, ".lock");
    let reinstall_lock = sibling_with(&dir, ".reinstall.lock");
    let sibling_incomplete = sibling_with(&dir, ".incomplete");
    let victim = tmp.path().join("victim.txt");
    fs::write(&victim, b"untouched").expect("write victim");

    // In-dir and sibling `.incomplete` markers block `install(None)` until
    // repaired.
    fs::write(dir.join(".incomplete"), b"").expect("create in-dir incomplete");
    assert_err_contains(install_custom(None, &root), "incomplete");
    install_custom(Some(&v2), &root).expect("repair in-dir incomplete");
    assert!(!dir.join(".incomplete").exists());
    assert_eq!(fs::read(dir.join("marker.txt")).expect("v2 repaired"), b"v2");

    fs::write(&sibling_incomplete, b"").expect("create sibling incomplete");
    assert_err_contains(install_custom(None, &root), "incomplete");
    install_custom(Some(&v1), &root).expect("repair sibling incomplete");
    assert!(!sibling_incomplete.exists());
    assert_eq!(install_custom(None, &root).expect("reusable"), dir);

    // Symlink or directory sibling `.incomplete` / `.reinstall.lock` / `.lock`
    // fail closed.
    for path in [&sibling_incomplete, &reinstall_lock, &lock] {
        let backup = tmp.path().join("saved-file");
        let existed = path.exists();
        if existed {
            fs::rename(path, &backup).expect("move aside");
        }
        symlink(&victim, path).expect("create symlink");
        assert_err_contains(install_custom(Some(&v2), &root), "is a symlink");
        if path == &lock {
            assert_err_contains(install_custom(None, &root), "is a symlink");
        }
        fs::remove_file(path).expect("remove symlink");

        fs::create_dir(path).expect("create dir");
        assert_err_contains(install_custom(Some(&v2), &root), "is not a regular file");
        if path == &lock {
            assert_err_contains(install_custom(None, &root), "is not a regular file");
        }
        fs::remove_dir(path).expect("remove dir");
        if existed {
            fs::rename(&backup, path).expect("restore");
        }
    }
    assert_eq!(fs::read(&victim).expect("victim intact"), b"untouched");

    // Replacing the bundle root with a symlink or regular file fails closed
    // cleanly.
    let saved_bundle = tmp.path().join("saved-bundle");
    let link_target = tmp.path().join("link-target");
    fs::create_dir(&link_target).expect("create link target");
    fs::rename(&dir, &saved_bundle).expect("move bundle aside");

    symlink(&link_target, &dir).expect("symlink bundle dir");
    assert_err_contains(install_custom(None, &root), "symlink");
    assert_err_contains(install_custom(Some(&v2), &root), "symlink");
    fs::remove_file(&dir).expect("remove bundle symlink");

    fs::write(&dir, b"not-a-dir").expect("file bundle dir");
    assert_err_contains(install_custom(None, &root), "not a directory");
    assert_err_contains(install_custom(Some(&v2), &root), "not a directory");
    fs::remove_file(&dir).expect("remove bundle file");
    fs::rename(&saved_bundle, &dir).expect("restore bundle");
    assert_eq!(fs::read_dir(&link_target).expect("target untouched").count(), 0);
}

#[test]
fn cli_setup_prune_ignores_temp_unmanaged_and_busy_locks() {
    let tmp = tempfile::tempdir().expect("tempdir");
    let cache = tmp.path().join("cache");
    fs::create_dir(&cache).expect("create cache");
    let v1 = tmp.path().join("v1.tar.zst");
    write_tar_zst(&v1, &[], &[("marker.txt", b"v1", 0o644)]);
    let v1_str = v1.to_str().expect("utf8 path");

    let init = cli_setup(Route::Direct, tmp.path(), &cache, &["--local-archive", v1_str]);
    assert_result(&init, 0, "Installed Anneal toolchain at ", "");
    let stdout = String::from_utf8_lossy(&init.stdout);
    let current = PathBuf::from(
        stdout.trim_end().strip_prefix("Installed Anneal toolchain at ").expect("setup stdout"),
    );
    let parent = current.parent().expect("cache parent");

    // Unmanaged and internal staging/backup directories must be ignored by
    // pruning.
    let unmanaged = parent.join("unmanaged-dir");
    let staging = parent.join(".staging-stale");
    let backup = parent.join(".backup-stale");
    let dot_staging = parent.join("peer.staging");
    for dir in [&unmanaged, &staging, &backup, &dot_staging] {
        fs::create_dir(dir).expect("create ignored dir");
    }
    for temp in [&staging, &backup, &dot_staging] {
        fs::write(sibling_with(temp, ".lock"), b"").expect("write temp lock");
    }

    // Add two managed old dirs (one unlocked read-only, one busy shared-locked)
    // plus one directory whose `.lock` is invalid (non-file directory) to
    // trigger a warning.
    let old_unlocked = parent.join("old-unlocked");
    fs::create_dir(&old_unlocked).expect("create old unlocked");
    fs::write(old_unlocked.join("file.txt"), b"old").expect("write old file");
    #[cfg(unix)]
    set_mode(&old_unlocked, 0o555);
    fs::write(parent.join("old-unlocked.lock"), b"").expect("write unlocked lock");

    let old_busy = parent.join("old-busy");
    fs::create_dir(&old_busy).expect("create old busy");
    let busy_lock = fs::OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(parent.join("old-busy.lock"))
        .expect("open busy lock");
    busy_lock.lock_shared().expect("hold shared flock");

    let bad_lock_dir = parent.join("bad-lock-dir");
    fs::create_dir(&bad_lock_dir).expect("create bad lock dir");
    fs::create_dir(parent.join("bad-lock-dir.lock")).expect("create dir at lock path");

    // `--quiet` suppresses the `note:` summary while still emitting warnings.
    let quiet =
        cli_setup(Route::Direct, tmp.path(), &cache, &["--local-archive", v1_str, "--quiet"]);
    assert_result(&quiet, 0, "Installed Anneal toolchain at ", "warning:");
    let quiet_err = String::from_utf8_lossy(&quiet.stderr);
    assert!(!quiet_err.contains("note: found"), "{quiet_err}");

    // Without `--clear-old` or `--quiet`, report the exact plural count (2 old
    // toolchains).
    let non_clear = cli_setup(Route::Direct, tmp.path(), &cache, &["--local-archive", v1_str]);
    assert_result(
        &non_clear,
        0,
        "Installed Anneal toolchain at ",
        "note: found 2 old cached Anneal toolchains",
    );
    let non_clear_err = String::from_utf8_lossy(&non_clear.stderr);
    assert!(non_clear_err.contains("--clear-old` to remove them"), "{non_clear_err}");
    assert!(old_unlocked.exists());

    // `--clear-old` deletes only unlocked old managed toolchains while skipping
    // busy ones.
    let clear =
        cli_setup(Route::Direct, tmp.path(), &cache, &["--local-archive", v1_str, "--clear-old"]);
    assert_result(&clear, 0, "Installed Anneal toolchain at ", "Removed old Anneal toolchain");
    let clear_err = String::from_utf8_lossy(&clear.stderr);
    assert!(clear_err.contains("currently in use"), "{clear_err}");
    assert!(!old_unlocked.exists(), "unlocked old dir must be removed");
    assert!(old_busy.exists(), "busy old dir must survive");
    for kept in [&unmanaged, &staging, &backup, &dot_staging, &bad_lock_dir, &current] {
        assert!(kept.exists(), "must preserve {}", kept.display());
    }
    assert!(!parent.join("old-busy.reinstall.lock").exists());
    drop(busy_lock);
}
