// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_testkit` audit-cache seeding, `CaseDirectory` tree
//! copies, `corpora::parse` directives, `ProcessSupervisor` pgid reaping,
//! `store_sim` bounds, `ToolchainEnv` file checks, and `WorkspaceBuilder`.

#![forbid(unsafe_code)]

#[cfg(target_os = "linux")]
use std::io::ErrorKind;
#[cfg(unix)]
use std::process::Command;
use std::{fs, path::Path, time::Duration};

#[cfg(unix)]
use anneal_testkit::ReadOnlyTreeGuard;
use anneal_testkit::{
    FailureStage, PrimaryExpectation, RunDirectory, SharedOleanCache, ToolchainEnv, ToolchainMode,
    WorkspaceBuilder, parse_fixture_file,
};
#[cfg(target_os = "linux")]
use anneal_testkit::{
    Invocation, ProcessSupervisor, SimulatedStoreConfig, run_in_simulated_nix_store,
};

fn tempdir(tag: &str) -> tempfile::TempDir {
    tempfile::Builder::new()
        .prefix(&format!("anneal-testkit-{tag}-"))
        .tempdir()
        .expect("create temp dir")
}

fn assert_err_contains<T: std::fmt::Debug>(res: Result<T, String>, needle: &str) {
    let err = res.expect_err("expected Err");
    assert!(err.contains(needle), "expected {needle:?} in {err:?}");
}

#[cfg(unix)]
fn file_mode(path: &Path) -> u32 {
    use std::os::unix::fs::PermissionsExt;
    fs::metadata(path).unwrap().permissions().mode() & 0o777
}

fn write_cache_entry(dir: &Path) {
    fs::create_dir_all(dir).unwrap();
    fs::write(dir.join("metadata.json"), b"{}").unwrap();
}

#[test]
fn audit_fixture_seed_validation_and_writable_restore_edges() {
    let dir = tempdir("audit-seed");

    // Non-directory `v2` file and symlinked `v2` directory must seed 0 entries.
    let file_seed = dir.path().join("file_seed");
    fs::create_dir_all(&file_seed).unwrap();
    fs::write(file_seed.join("v2"), b"not-a-dir").unwrap();
    let c_file = SharedOleanCache::from_seed_dir(Some(&file_seed), false).unwrap();
    assert_eq!(c_file.seeded_entries(), 0);

    let real_v2 = dir.path().join("real_v2");
    let valid_hex = "a".repeat(64);
    write_cache_entry(&real_v2.join(&valid_hex));
    #[cfg(unix)]
    {
        let link_seed = dir.path().join("link_seed");
        fs::create_dir_all(&link_seed).unwrap();
        std::os::unix::fs::symlink(&real_v2, link_seed.join("v2")).unwrap();
        let c_link = SharedOleanCache::from_seed_dir(Some(&link_seed), false).unwrap();
        assert_eq!(c_link.seeded_entries(), 0);
    }

    // Filter out non-64-len, non-hex, regular-file, and symlinked entries.
    let mixed = dir.path().join("mixed_seed");
    let v2 = mixed.join("v2");
    write_cache_entry(&v2.join(&valid_hex));
    write_cache_entry(&v2.join("a".repeat(63)));
    write_cache_entry(&v2.join("z".repeat(64)));
    fs::write(v2.join("b".repeat(64)), b"regular").unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink(v2.join(&valid_hex), v2.join("c".repeat(64))).unwrap();

    let seeded = SharedOleanCache::from_seed_dir(Some(&mixed), true).unwrap();
    assert_eq!(seeded.seeded_entries(), 1);
    assert!(seeded.olean_cache_dir().join("v2").join(&valid_hex).join("metadata.json").is_file());
    let seeded_home = seeded.home_dir().to_path_buf();
    drop(seeded);
    assert!(!seeded_home.exists(), "readonly_root cache home was not cleaned on drop");
}

#[test]
fn evidence_copy_and_corpora_parse_edges() {
    let dir = tempdir("ev-corp");
    let run = RunDirectory::new("rev-test", Duration::from_secs(5)).unwrap();
    let case = run.case("copy_edges").unwrap();

    // Directory copy succeeds; dangling symlink fails with regular/dir error.
    let src_dir = dir.path().join("tree");
    fs::create_dir_all(src_dir.join("sub")).unwrap();
    fs::write(src_dir.join("sub/data.txt"), b"ok").unwrap();
    case.copy(&src_dir, "copied").unwrap();
    assert_eq!(fs::read(case.path().join("copied/sub/data.txt")).unwrap(), b"ok");

    #[cfg(unix)]
    {
        let dangling = dir.path().join("dangling");
        std::os::unix::fs::symlink(dir.path().join("missing_target"), &dangling).unwrap();
        assert_err_contains(
            case.copy(&dangling, "bad_link"),
            "expected regular fixture file or directory",
        );
    }
    run.finish(Ok(()), None).unwrap();

    // `corpora::parse`: arity, zero issue, empty quote, and proof scope.
    let f = Path::new("fixture.rs");
    for (line, needle) in [
        ("//@ known_bug(#1): \"msg\"\n", "`known_bug` requires `(#<issue>, <stage>)`"),
        ("//@ known_bug(#0, audit): \"msg\"\n", "invalid issue reference \"#0\""),
        ("//@ fail(audit): \"\"\n", "expected non-empty string literal"),
        ("//@ fail(proof, ): \"msg\"\n", "invalid proof scope"),
        ("//@ fail(proof, bad-scope): \"msg\"\n", "invalid proof scope"),
    ] {
        assert_err_contains(parse_fixture_file("suite", f, line), needle);
    }
    let ok = parse_fixture_file("suite", f, "//@ fail(proof, ok_scope_1): \"hit\"\n").unwrap();
    assert_eq!(ok.len(), 1);
    assert_eq!(
        ok[0].expectation,
        PrimaryExpectation::Fail {
            stage: FailureStage::Proof { scope: "ok_scope_1".into() },
            substring: "hit".into(),
        }
    );
}

#[test]
fn process_supervise_store_sim_and_toolchain_edges() {
    let dir = tempdir("proc-store");

    // Child spawns a fast-exiting grandchild and sleeps briefly so it becomes
    // an exited zombie in `-pgid`, exercising `waitpid` `rc > 0` reaping.
    // Linux-only (`PR_SET_CHILD_SUBREAPER`); canonicalize `dir` so symlinked
    // `TMPDIR` roots never trip `reject_symlink_components`.
    #[cfg(target_os = "linux")]
    {
        let root = fs::canonicalize(dir.path()).unwrap();
        let logs = root.join("logs");
        let work = root.join("work");
        fs::create_dir_all(&work).unwrap();
        let sup = ProcessSupervisor::new(Duration::from_secs(5)).unwrap();
        let inv = Invocation::new("/bin/sh", &["-c", "(/bin/true & echo $! > gpid); sleep 0.05"]);
        let out = sup.run(&inv, &work, &logs, &root).unwrap();
        out.expect_code(0).unwrap();
        let gpid: u32 = fs::read_to_string(work.join("gpid")).unwrap().trim().parse().unwrap();
        assert!(gpid > 0);
        assert_eq!(fs::metadata(format!("/proc/{gpid}")).unwrap_err().kind(), ErrorKind::NotFound);
    }

    // `toolchain::canonical_file` rejects a directory passed as `cli_bin`.
    let mode = ToolchainMode::WorkspaceBuild {
        cli_bin: Some(dir.path().to_path_buf()),
        capture_bin: None,
        auditor_bin: None,
    };
    assert_err_contains(
        ToolchainEnv::resolve_with_env(mode, |_| None),
        "expected cargo-anneal to be a file",
    );

    // `store_sim`: `/nix/store` clean-path and symlink-escape guards.
    #[cfg(target_os = "linux")]
    if Path::new("/usr/bin/bwrap").is_file() {
        let mut ws = WorkspaceBuilder::new("w18-store-", Duration::from_secs(10)).unwrap();
        ws.add_store_package("pkg", false, |pkg| {
            let esc_target =
                if Path::new("/usr/bin/true").is_file() { "/usr/bin/true" } else { "/bin/true" };
            std::os::unix::fs::symlink(esc_target, pkg.join("esc")).map_err(|e| e.to_string())
        })
        .unwrap();
        let staged = ws.stage().unwrap();
        let cfg = SimulatedStoreConfig::default();
        for (exe, needle) in [
            ("/nix/store", "simulated /nix/store executable path must be clean"),
            ("/nix/store/a/../b", "simulated /nix/store executable path must be clean"),
            ("/nix/store/pkg/esc", "staged store executable escapes store_dir"),
        ] {
            assert_err_contains(
                run_in_simulated_nix_store(&staged, Path::new(exe), &[], &cfg),
                needle,
            );
        }
        staged.finish_with_options(Ok(()), false, None).unwrap();
    }
}

#[test]
fn workspace_drop_restore_overlap_and_symlink_copy_edges() {
    let dir = tempdir("ws-edges");

    // `ReadOnlyTreeGuard::freeze` + `restore` / `drop` on test-owned trees,
    // plus dropping an un-staged `WorkspaceBuilder` with frozen store tree.
    #[cfg(unix)]
    {
        let frozen_a = dir.path().join("frozen_a");
        fs::create_dir_all(frozen_a.join("sub")).unwrap();
        let file_a = frozen_a.join("sub/f.txt");
        fs::write(&file_a, b"x").unwrap();
        let mut guard_a = ReadOnlyTreeGuard::freeze(&frozen_a).unwrap();
        assert_eq!(file_mode(&frozen_a), 0o555);
        assert_eq!(file_mode(&frozen_a.join("sub")), 0o555);
        assert_eq!(file_mode(&file_a) & 0o222, 0);
        guard_a.restore().unwrap();
        assert_eq!(file_mode(&frozen_a.join("sub")) & 0o700, 0o700);
        assert_ne!(file_mode(&file_a) & 0o200, 0);

        let frozen_b = dir.path().join("frozen_b");
        fs::create_dir_all(frozen_b.join("sub")).unwrap();
        let file_b = frozen_b.join("sub/f.txt");
        fs::write(&file_b, b"y").unwrap();
        let guard_b = ReadOnlyTreeGuard::freeze(&frozen_b).unwrap();
        drop(guard_b);
        assert_eq!(file_mode(&frozen_b.join("sub")) & 0o700, 0o700);
        assert_ne!(file_mode(&file_b) & 0o200, 0);

        let mut ws = WorkspaceBuilder::new("w18-drop-", Duration::from_secs(5)).unwrap();
        let root_path = ws.root_dir().to_path_buf();
        ws.add_store_package("pkg", true, |pkg| {
            let sub = pkg.join("sub");
            fs::create_dir(&sub).map_err(|e| e.to_string())?;
            fs::write(sub.join("f"), b"x").map_err(|e| e.to_string())
        })
        .unwrap();
        drop(ws);
        assert!(!root_path.exists(), "frozen tree was not cleaned on drop");
    }

    // `copy_to_work`: reject both `dest.starts_with(src)` and the converse.
    let mut ws = WorkspaceBuilder::new("w18-copy-", Duration::from_secs(5)).unwrap();
    ws.write_work_file("dir/f.txt", b"hi").unwrap();
    assert_err_contains(
        ws.copy_to_work(&ws.work_dir().join("dir"), "dir/sub"),
        "fixture copy source and destination must be disjoint",
    );
    assert_err_contains(
        ws.copy_to_work(&ws.work_dir().join("dir/f.txt"), "dir"),
        "fixture copy source and destination must be disjoint",
    );

    // `copy_to_work`: preserve symlinks and reject top-level special files.
    let src_tree = dir.path().join("src_tree");
    fs::create_dir_all(&src_tree).unwrap();
    fs::write(src_tree.join("target.txt"), b"ok").unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink("target.txt", src_tree.join("link.txt")).unwrap();
    ws.copy_to_work(&src_tree, "copied").unwrap();
    assert_eq!(fs::read(ws.work_dir().join("copied/target.txt")).unwrap(), b"ok");
    #[cfg(unix)]
    {
        assert!(
            fs::symlink_metadata(ws.work_dir().join("copied/link.txt"))
                .unwrap()
                .file_type()
                .is_symlink()
        );
        let pipe = dir.path().join("pipe");
        let status = Command::new("mkfifo").arg(&pipe).status().unwrap();
        assert!(status.success(), "mkfifo failed: {status}");
        assert_err_contains(
            ws.copy_to_work(&pipe, "bad_pipe"),
            "expected fixture file, directory, or symlink",
        );
    }

    // `export_evidence`: reject diagnostics dir nested inside the retained run.
    let staged = ws.stage().unwrap();
    let retained = staged.root_dir().to_path_buf();
    let nested_diag = retained.join("nested_diag");
    let res = staged.finish_with_options::<()>(Err("boom".into()), false, Some(&nested_diag));
    let _ = fs::remove_dir_all(&retained);
    assert_err_contains(res, "evidence export must be disjoint from the retained run");
}
