// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    fs, io,
    os::unix::fs::{PermissionsExt as _, symlink},
    path::PathBuf,
};

use super::*;

fn setup_command(route: Route, workdir: &Path, cache: &Path) -> Command {
    let mut cmd = command(route, workdir);
    // Isolate both XDG_CACHE_HOME (Linux) and HOME (macOS ~/Library/Caches).
    cmd.env("XDG_CACHE_HOME", cache).env("HOME", cache);
    cmd
}

fn install_archive(route: Route, workdir: &Path, cache: &Path, archive: &Path) -> PathBuf {
    let output = setup_command(route, workdir, cache)
        .args(["setup", "--local-archive"])
        .arg(archive)
        .output()
        .unwrap_or_else(|err| panic!("launch {route:?}: {err}"));
    assert_result(&output, 0, "Installed Anneal toolchain at ", "");
    assert!(output.stderr.is_empty(), "unexpected stderr on clean install: {output:?}");
    let stdout = String::from_utf8_lossy(&output.stdout);
    PathBuf::from(
        stdout
            .trim_end()
            .strip_prefix("Installed Anneal toolchain at ")
            .expect("setup prints installed toolchain path"),
    )
}

fn assert_setup_fails(route: Route, dir: &Path, cache: &Path, archive: &Path, needle: &str) {
    let out = setup_command(route, dir, cache)
        .args(["setup", "--local-archive"])
        .arg(archive)
        .output()
        .unwrap();
    assert_result(&out, 1, "", needle);
    assert!(out.stdout.is_empty(), "failing setup must not write stdout: {out:?}");
}

fn write_verify_fixture(dir: &Path) {
    fs::write(dir.join("lib.rs"), b"pub fn zero() -> u64 { 0 }\n").unwrap();
    fs::write(dir.join("Spec.lean"), b"-- spec\n").unwrap();
    fs::write(dir.join("Proof.lean"), b"-- proof\n").unwrap();
}

fn verify_auto_capture(workdir: &Path, cache: &Path) -> String {
    let output = setup_command(Route::Direct, workdir, cache)
        .args([
            "verify",
            "--format",
            "json",
            "rustc",
            "lib.rs",
            "--crate-name",
            "sample",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ])
        .output()
        .unwrap();
    assert_result(&output, 2, "", "");
    assert!(output.stderr.is_empty(), "verify json should keep stderr empty: {output:?}");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["status"], "tool_failed", "{receipt}");
    assert_eq!(receipt["phase"], "capture-tool", "{receipt}");
    receipt["detail"].as_str().expect("capture-tool detail string").to_string()
}

fn archive_with_readonly_dir(path: &Path, contents: &[u8]) {
    let file = fs::File::create(path).unwrap();
    let encoder = zstd::Encoder::new(file, 1).unwrap();
    let mut archive = tar::Builder::new(encoder);

    let mut dir_hdr = tar::Header::new_gnu();
    dir_hdr.set_entry_type(tar::EntryType::Directory);
    dir_hdr.set_size(0);
    dir_hdr.set_mode(0o555);
    dir_hdr.set_cksum();
    archive.append_data(&mut dir_hdr, "sub/", io::empty()).unwrap();

    let mut file_hdr = tar::Header::new_gnu();
    file_hdr.set_size(contents.len() as u64);
    file_hdr.set_mode(0o444);
    file_hdr.set_cksum();
    archive.append_data(&mut file_hdr, "sub/marker.txt", contents).unwrap();

    archive.into_inner().unwrap().finish().unwrap();
}

#[test]
fn local_archive_validation_and_reserved_incomplete_entry() {
    let project = tempfile::tempdir().unwrap();
    let valid_archive = project.path().join("v1.tar.zst");
    archive_entries(&valid_archive, &[("marker.txt", b"v1-keep", 0o644)]);
    let bad_incomplete = project.path().join("reserved-incomplete.tar.zst");
    archive_entries(
        &bad_incomplete,
        &[(".incomplete", b"", 0o644), ("marker.txt", b"poison", 0o644)],
    );
    let dir_archive = project.path().join("archive-dir");
    fs::create_dir(&dir_archive).unwrap();

    for route in [Route::Direct, Route::Cargo] {
        let dir = project.path();
        let fresh_cache = tempfile::tempdir().unwrap();
        let needle = "local archive path is not a regular file";
        assert_setup_fails(route, dir, fresh_cache.path(), &dir_archive, needle);
        assert!(
            fs::read_dir(fresh_cache.path()).unwrap().next().is_none(),
            "directory local-archive failure must leave fresh cache untouched"
        );

        let warm_cache = tempfile::tempdir().unwrap();
        let installed = install_archive(route, dir, warm_cache.path(), &valid_archive);
        let slug = installed.file_name().unwrap().to_os_string();
        assert_setup_fails(route, dir, warm_cache.path(), &dir_archive, needle);
        assert_eq!(fs::read(installed.join("marker.txt")).unwrap(), b"v1-keep");

        // Reserved top-level `.incomplete` cleans cold seed and preserves warm.
        let cold_cache = tempfile::tempdir().unwrap();
        let reserved = "reserved top-level .incomplete entry";
        assert_setup_fails(route, dir, cold_cache.path(), &bad_incomplete, reserved);
        let [cold_base, _] = cargo_anneal::default_lean_search_bases_from_env(
            Some(cold_cache.path().as_os_str()),
            Some(cold_cache.path().as_os_str()),
        );
        assert!(
            !cold_base.join(&slug).exists(),
            "cold seed directory must be removed after reserved .incomplete error"
        );

        assert_setup_fails(route, dir, warm_cache.path(), &bad_incomplete, reserved);
        assert_eq!(fs::read(installed.join("marker.txt")).unwrap(), b"v1-keep");
    }
}

#[test]
fn lock_files_and_install_path_collisions_fail_closed() {
    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    write_verify_fixture(dir);
    let v1 = dir.join("v1.tar.zst");
    let v2 = dir.join("v2.tar.zst");
    archive_entries(&v1, &[("marker.txt", b"v1-keep", 0o644)]);
    archive_entries(&v2, &[("marker.txt", b"v2-new", 0o644)]);

    let cache = tempfile::tempdir().unwrap();
    let installed = install_archive(Route::Direct, dir, cache.path(), &v1);
    let parent = installed.parent().unwrap().to_path_buf();
    let slug = installed.file_name().unwrap().to_str().unwrap().to_string();
    let reinstall_lock = parent.join(format!("{slug}.reinstall.lock"));
    let exocrate_lock = parent.join(format!("{slug}.lock"));
    let outside_target = dir.join("outside-target.txt");
    fs::write(&outside_target, b"untouched").unwrap();

    // Symlink and directory collisions on `.reinstall.lock`.
    let _ = fs::remove_file(&reinstall_lock);
    symlink(&outside_target, &reinstall_lock).unwrap();
    assert_setup_fails(Route::Direct, dir, cache.path(), &v2, "is a symlink");
    assert_eq!(fs::read(&outside_target).unwrap(), b"untouched");
    assert_eq!(fs::read(installed.join("marker.txt")).unwrap(), b"v1-keep");
    fs::remove_file(&reinstall_lock).unwrap();

    fs::create_dir(&reinstall_lock).unwrap();
    assert_setup_fails(Route::Direct, dir, cache.path(), &v2, "is not a regular file");
    assert_eq!(fs::read(installed.join("marker.txt")).unwrap(), b"v1-keep");
    fs::remove_dir(&reinstall_lock).unwrap();

    // Missing, symlink, and directory collisions on `<slug>.lock`.
    fs::remove_file(&exocrate_lock).unwrap();
    let missing_detail = verify_auto_capture(dir, cache.path());
    assert!(missing_detail.contains("cannot open toolchain lock"), "{missing_detail}");

    symlink(&outside_target, &exocrate_lock).unwrap();
    assert_setup_fails(Route::Direct, dir, cache.path(), &v2, "is a symlink");
    assert_eq!(fs::read(&outside_target).unwrap(), b"untouched");
    let sym_detail = verify_auto_capture(dir, cache.path());
    assert!(sym_detail.contains("cannot open toolchain lock") && sym_detail.contains("symlink"));
    fs::remove_file(&exocrate_lock).unwrap();

    fs::create_dir(&exocrate_lock).unwrap();
    assert_setup_fails(Route::Direct, dir, cache.path(), &v2, "is not a regular file");
    let dir_detail = verify_auto_capture(dir, cache.path());
    assert!(
        dir_detail.contains("cannot open toolchain lock")
            && dir_detail.contains("not a regular file"),
        "{dir_detail}"
    );
    fs::remove_dir(&exocrate_lock).unwrap();

    // Regular file at `<slug>` fails both verify discovery and setup.
    let file_cache = tempfile::tempdir().unwrap();
    let file_slug = install_archive(Route::Direct, dir, file_cache.path(), &v1);
    fs::remove_dir_all(&file_slug).unwrap();
    fs::write(&file_slug, b"not-a-dir").unwrap();
    let file_detail = verify_auto_capture(dir, file_cache.path());
    assert!(file_detail.contains("not a directory"), "{file_detail}");
    assert_setup_fails(Route::Direct, dir, file_cache.path(), &v2, "not a directory");
    assert_eq!(fs::read(&file_slug).unwrap(), b"not-a-dir");

    // Symlink at `<slug>` fails setup without touching external target.
    let sym_cache = tempfile::tempdir().unwrap();
    let sym_slug = install_archive(Route::Direct, dir, sym_cache.path(), &v1);
    fs::remove_dir_all(&sym_slug).unwrap();
    let outside_dir = dir.join("outside-dir");
    fs::create_dir(&outside_dir).unwrap();
    fs::write(outside_dir.join("keep.txt"), b"outside").unwrap();
    symlink(&outside_dir, &sym_slug).unwrap();
    assert_setup_fails(Route::Direct, dir, sym_cache.path(), &v2, "is a symlink");
    assert_eq!(fs::read(outside_dir.join("keep.txt")).unwrap(), b"outside");
}

#[test]
fn incomplete_markers_fail_verify_and_repair_on_reinstall_with_ro_dirs() {
    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    write_verify_fixture(dir);
    let ro_v1 = dir.join("ro-v1.tar.zst");
    let ro_v2 = dir.join("ro-v2.tar.zst");
    archive_with_readonly_dir(&ro_v1, b"ro-v1");
    archive_with_readonly_dir(&ro_v2, b"ro-v2");

    let cache = tempfile::tempdir().unwrap();
    let installed = install_archive(Route::Direct, dir, cache.path(), &ro_v1);
    let parent = installed.parent().unwrap();
    let slug = installed.file_name().unwrap().to_str().unwrap();

    // Extracted 0o555 directories must be normalized to owner-rwx (0o700 bits).
    let sub = installed.join("sub");
    let mode = fs::symlink_metadata(&sub).unwrap().permissions().mode();
    assert_eq!(mode & 0o700, 0o700, "sub dir mode must include owner rwx: {mode:#o}");
    assert_eq!(fs::read(sub.join("marker.txt")).unwrap(), b"ro-v1");

    // Inner `<slug>/.incomplete` fails verify and clears cleanly on reinstall.
    let inner_incomplete = installed.join(".incomplete");
    fs::write(&inner_incomplete, b"").unwrap();
    let inner_detail = verify_auto_capture(dir, cache.path());
    assert!(inner_detail.contains("incomplete"), "{inner_detail}");
    // Also lock `sub` back to 0o555 to verify existing-dir normalization.
    fs::set_permissions(&sub, fs::Permissions::from_mode(0o555)).unwrap();
    assert_eq!(install_archive(Route::Direct, dir, cache.path(), &ro_v2), installed);
    assert!(!inner_incomplete.exists(), "reinstall must clear inner .incomplete");
    assert_eq!(fs::read(sub.join("marker.txt")).unwrap(), b"ro-v2");
    assert_eq!(fs::symlink_metadata(&sub).unwrap().permissions().mode() & 0o700, 0o700);

    // Sibling `<slug>.incomplete` fails verify and clears cleanly on reinstall.
    let sibling_incomplete = parent.join(format!("{slug}.incomplete"));
    fs::write(&sibling_incomplete, b"").unwrap();
    let sib_detail = verify_auto_capture(dir, cache.path());
    assert!(sib_detail.contains("incomplete"), "{sib_detail}");
    assert_eq!(install_archive(Route::Direct, dir, cache.path(), &ro_v1), installed);
    assert!(!sibling_incomplete.exists(), "reinstall must remove sibling .incomplete");
    assert_eq!(fs::read(sub.join("marker.txt")).unwrap(), b"ro-v1");
}

#[test]
fn quiet_mode_busy_lock_pruning_and_color_env_determinism() {
    let project = tempfile::tempdir().unwrap();
    let dir = project.path();
    let archive = dir.join("v1.tar.zst");
    local_archive(&archive);

    for route in [Route::Direct, Route::Cargo] {
        let cache = tempfile::tempdir().unwrap();
        let installed = install_archive(route, dir, cache.path(), &archive);
        let parent = installed.parent().unwrap();
        let old_dir = parent.join("0.1.0-old-toolchain");
        fs::create_dir_all(&old_dir).unwrap();
        fs::write(old_dir.join("marker.txt"), b"keep-old").unwrap();
        let old_lock_path = parent.join("0.1.0-old-toolchain.lock");
        fs::write(&old_lock_path, b"").unwrap();

        let quiet = setup_command(route, dir, cache.path())
            .args(["-q", "setup", "--local-archive"])
            .arg(&archive)
            .output()
            .unwrap();
        assert_eq!(quiet.status.code(), Some(0), "{quiet:?}");
        assert_eq!(
            String::from_utf8_lossy(&quiet.stdout),
            format!("Installed Anneal toolchain at {}\n", installed.display())
        );
        assert!(quiet.stderr.is_empty(), "-q must suppress non-TTY note: {quiet:?}");
        assert_eq!(fs::read(old_dir.join("marker.txt")).unwrap(), b"keep-old");

        // Busy shared flock skips pruning that old dir with stderr warning.
        let held_lock = fs::File::open(&old_lock_path).unwrap();
        held_lock.lock_shared().unwrap();
        let busy = setup_command(route, dir, cache.path())
            .args(["setup", "--local-archive"])
            .arg(&archive)
            .arg("--clear-old")
            .output()
            .unwrap();
        drop(held_lock);
        assert_eq!(busy.status.code(), Some(0), "{busy:?}");
        assert_eq!(
            String::from_utf8_lossy(&busy.stdout),
            format!("Installed Anneal toolchain at {}\n", installed.display())
        );
        let busy_stderr = String::from_utf8_lossy(&busy.stderr);
        assert!(
            busy_stderr.contains("skipping old Anneal toolchain")
                && busy_stderr.contains("currently in use"),
            "busy lock must warn on stderr: {busy_stderr:?}"
        );
        assert!(!busy_stderr.contains("Removed old Anneal toolchain"), "{busy_stderr:?}");
        assert_eq!(fs::read(old_dir.join("marker.txt")).unwrap(), b"keep-old");
    }

    // Color-env determinism on non-TTY setup note and failure diagnostics.
    let color_cache = tempfile::tempdir().unwrap();
    let installed = install_archive(Route::Direct, dir, color_cache.path(), &archive);
    fs::create_dir_all(installed.parent().unwrap().join("0.1.0-old-toolchain")).unwrap();
    fs::write(installed.parent().unwrap().join("0.1.0-old-toolchain.lock"), b"").unwrap();
    let dir_archive = dir.join("not-a-file");
    fs::create_dir(&dir_archive).unwrap();

    let mut baselines = None;
    for envs in [
        vec![],
        vec![("CARGO_TERM_COLOR", "always"), ("CLICOLOR_FORCE", "1")],
        vec![("NO_COLOR", "1")],
    ] {
        let mut ok_cmd = setup_command(Route::Direct, dir, color_cache.path());
        ok_cmd.args(["setup", "--local-archive"]).arg(&archive);
        let mut err_cmd = setup_command(Route::Direct, dir, color_cache.path());
        err_cmd.args(["setup", "--local-archive"]).arg(&dir_archive);
        for (k, v) in &envs {
            ok_cmd.env(k, v);
            err_cmd.env(k, v);
        }
        let ok_out = ok_cmd.output().unwrap();
        let err_out = err_cmd.output().unwrap();
        assert_result(&ok_out, 0, "Installed Anneal toolchain at ", "--clear-old");
        assert_result(&err_out, 1, "", "local archive path is not a regular file");
        assert!(!ok_out.stdout.contains(&0x1b) && !ok_out.stderr.contains(&0x1b), "{envs:?}");
        assert!(err_out.stdout.is_empty(), "{envs:?}");
        let pair = (ok_out.stdout, ok_out.stderr);
        if let Some(ref prev) = baselines {
            assert_eq!(&pair, prev, "setup output differed under color envs {envs:?}");
        } else {
            baselines = Some(pair);
        }
    }
}
