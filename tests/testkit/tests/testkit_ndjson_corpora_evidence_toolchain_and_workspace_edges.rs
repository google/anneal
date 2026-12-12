// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case integration tests for `anneal-testkit`.
//!
//! Covers unexercised paths in `audit_fixture`, `corpora`, `case_runner`,
//! `toolchain`, and `workspace`.

#![forbid(unsafe_code)]

#[cfg(unix)]
use std::process::Command;
use std::{
    collections::BTreeMap,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};

#[cfg(unix)]
use anneal_testkit::SyntheticNdjsonSysroot;
use anneal_testkit::{
    CaseExpectationResult, CaseOutcome, FailureStage, FixtureCase, LeanAuditFixture,
    OleanCachePolicy, PrimaryExpectation, RunDirectory, SharedOleanCache, ToolchainEnv,
    ToolchainMode, WorkspaceBuilder, evaluate_case, format_stage,
};

fn seed_lock_checkout(root: &Path) {
    for rel in [
        "trusted/lean/lean-toolchain",
        "trusted/lean/foundation-lock.json",
        "trusted/audit/TrustedBoundary.lean",
        "trusted/audit/SpecPreflight.lean",
    ] {
        let dest = root.join(rel);
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::write(dest, rel.as_bytes()).unwrap();
    }
}

fn make_bundle_root(root: &Path, with_lean: bool, with_bins: bool) -> (PathBuf, PathBuf) {
    fs::create_dir_all(root.join("rust/lib")).unwrap();
    if with_lean {
        fs::create_dir_all(root.join("lean/bin")).unwrap();
        fs::write(root.join("lean/bin/lean"), b"stub-lean").unwrap();
    }
    let cli = root.join("bin/cargo-anneal");
    let auditor = root.join("bin/anneal-audit");
    if with_bins {
        fs::create_dir_all(root.join("bin")).unwrap();
        fs::write(&cli, b"stub-cli").unwrap();
        fs::write(&auditor, b"stub-auditor").unwrap();
    }
    (cli, auditor)
}

#[test]
fn seeded_cache_without_v2_dir_succeeds_with_zero_entries() {
    let checkout = tempfile::tempdir().unwrap();
    seed_lock_checkout(checkout.path());
    let seed_root = tempfile::tempdir().unwrap();
    fs::write(seed_root.path().join("marker.txt"), b"no-v2-dir").unwrap();

    let cache = SharedOleanCache::from_seed_dir(Some(seed_root.path()), false).unwrap();
    assert_eq!(cache.seeded_entries(), 0);
    assert!(!cache.is_readonly_root());

    let fixture = LeanAuditFixture::with_cache(
        checkout.path(),
        "no-v2-",
        None,
        false,
        OleanCachePolicy::Isolated,
        cache,
    )
    .unwrap();
    assert_eq!(fixture.olean_cache().seeded_entries(), 0);
    assert!(fixture.root().join("trusted/lean/Trusted.lean").is_file());
}

#[cfg(unix)]
#[test]
fn synthetic_ndjson_sysroot_materializes_tools_and_tracks_kernels() {
    let dir = tempfile::tempdir().unwrap();
    let sysroot = SyntheticNdjsonSysroot::new(dir.path(), &["Quot"], &["propext"], &[]).unwrap();

    let lean_bin = sysroot.lean_bin();
    assert!(lean_bin.ends_with("ndjson-sysroot/bin/lean"));
    assert!(lean_bin.is_file());
    let bin_dir = lean_bin.parent().unwrap();
    for tool in ["leanexport", "nanoda_bin", "con-ron"] {
        assert!(bin_dir.join(tool).is_file(), "missing {tool}");
    }
    assert!(dir.path().join("ndjson-sysroot/lib/lean/Init/Core.olean").is_file());
    assert!(dir.path().join("ndjson-sysroot/src/lean/Init/Core.lean").is_file());

    let ver_out = Command::new(lean_bin).arg("--version").output().unwrap();
    assert!(ver_out.status.success());
    assert!(String::from_utf8_lossy(&ver_out.stdout).contains("Lean (version 4.35.0"));

    assert!(!sysroot.kernels_ran());

    let nanoda_out = Command::new(bin_dir.join("nanoda_bin")).output().unwrap();
    assert!(nanoda_out.status.success());
    assert!(sysroot.kernels_ran());

    sysroot.set_name_chain(3, "chain_seg").unwrap();
    assert!(!sysroot.kernels_ran());

    let export_out = Command::new(bin_dir.join("leanexport")).arg("Proof.verify").output().unwrap();
    assert!(export_out.status.success());
    assert!(String::from_utf8_lossy(&export_out.stdout).contains("chain_seg"));

    let con_out = Command::new(bin_dir.join("con-ron")).output().unwrap();
    assert!(con_out.status.success());
    assert!(sysroot.kernels_ran());
}

#[test]
fn evaluate_case_and_format_stage_cover_pass_known_bug_and_proof_scope() {
    assert_eq!(
        format_stage(&FailureStage::Proof { scope: "demo::lemma".into() }),
        "proof, demo::lemma"
    );

    let pass_case = FixtureCase {
        suite: "suite".into(),
        name: "pass_case".into(),
        file_path: PathBuf::from("pass_case.rs"),
        primary_line_idx: 1,
        expectation: PrimaryExpectation::Pass,
        kills_guard: None,
        mir_contains: vec!["def main".into()],
        mir_not_contains: Vec::new(),
        source: String::new(),
    };
    let pass_res = CaseExpectationResult::Passed {
        mir_lean: Some("def main := ()".into()),
        output_text: "verified".into(),
    };
    assert_eq!(evaluate_case(&pass_case, &pass_res, false), CaseOutcome::Passed);

    let kb_case = FixtureCase {
        suite: "suite".into(),
        name: "known_bug_mir_fail".into(),
        file_path: PathBuf::from("kb.rs"),
        primary_line_idx: 2,
        expectation: PrimaryExpectation::KnownBug {
            issue: 42,
            stage: FailureStage::Audit,
            substring: "rejected".into(),
        },
        kills_guard: None,
        mir_contains: vec!["expected_mir_symbol".into()],
        mir_not_contains: Vec::new(),
        source: String::new(),
    };
    let missing_sym_res = CaseExpectationResult::Passed {
        mir_lean: Some("def unrelated := ()".into()),
        output_text: "ok".into(),
    };
    // Even with bless enabled, missing MIR assertions must stay Failed.
    match evaluate_case(&kb_case, &missing_sym_res, true) {
        CaseOutcome::Failed(msg) => {
            assert!(msg.contains("did not contain expected substring"), "{msg}");
        }
        other => panic!("expected Failed outcome, got {other:?}"),
    }

    let missing_mir_res =
        CaseExpectationResult::Passed { mir_lean: None, output_text: "ok".into() };
    match evaluate_case(&kb_case, &missing_mir_res, false) {
        CaseOutcome::Failed(msg) => {
            assert!(msg.contains("expected Captured.lean"), "{msg}");
        }
        other => panic!("expected Failed outcome, got {other:?}"),
    }
}

#[test]
fn run_directory_finish_normalizes_parent_dir_and_rejects_nested_symlinks() {
    let diag = tempfile::tempdir().unwrap();
    let sub = diag.path().join("sub");
    fs::create_dir_all(&sub).unwrap();

    let run = RunDirectory::new("rev-parent", Duration::from_secs(2)).unwrap();
    let run_name = run.path().file_name().unwrap().to_owned();
    let run_root = run.path().to_path_buf();
    let case = run.case("c").unwrap();
    case.write("note.txt", b"hello").unwrap();

    let err = run.finish(Err("boom".into()), Some(&sub.join(".."))).unwrap_err();
    let expected_export = diag.path().join(&run_name);
    assert!(err.contains("evidence exported to "), "{err}");
    assert_eq!(fs::read(expected_export.join("cases/c/note.txt")).unwrap(), b"hello");
    assert!(!sub.join(&run_name).exists());
    fs::remove_dir_all(&run_root).unwrap();

    #[cfg(unix)]
    {
        let sym_run = RunDirectory::new("rev-sym-nested", Duration::from_secs(2)).unwrap();
        let sym_root = sym_run.path().to_path_buf();
        let outside = diag.path().join("outside");
        fs::create_dir_all(&outside).unwrap();
        let nested = sym_root.join("nested");
        fs::create_dir_all(&nested).unwrap();
        std::os::unix::fs::symlink(&outside, nested.join("bad_link")).unwrap();

        let sym_err = sym_run.finish(Err("boom".into()), Some(diag.path())).unwrap_err();
        assert!(sym_err.contains("retention export incomplete"), "{sym_err}");
        assert!(sym_err.contains("expected regular fixture file or directory"), "{sym_err}");
        fs::remove_dir_all(&sym_root).unwrap();
    }
}

#[test]
fn toolchain_resolve_with_env_bundle_and_install_root_lean_fallback() {
    let bundle = tempfile::tempdir().unwrap();
    let (cli, auditor) = make_bundle_root(bundle.path(), true, true);
    let resolved = ToolchainEnv::resolve_with_env(
        ToolchainMode::InstalledBundle {
            install_root: bundle.path().to_path_buf(),
            cli_bin: Some(cli.clone()),
            auditor_bin: Some(auditor.clone()),
        },
        |_| None,
    )
    .unwrap();
    assert_eq!(resolved.cli, Some(fs::canonicalize(&cli).unwrap()));
    assert_eq!(resolved.auditor, Some(fs::canonicalize(&auditor).unwrap()));
    assert_eq!(resolved.lean, fs::canonicalize(bundle.path().join("lean/bin/lean")).unwrap());
    assert_eq!(resolved.sysroot, fs::canonicalize(bundle.path().join("rust")).unwrap());

    // `install_root` lacks `lean/bin/lean`, so resolution falls through to
    // `ANNEAL_TEST_INSTALL_ROOT/lean/bin/lean`.
    let empty_install = tempfile::tempdir().unwrap();
    let fallback_install = tempfile::tempdir().unwrap();
    make_bundle_root(fallback_install.path(), true, false);
    let env_map: BTreeMap<&str, OsString> = BTreeMap::from([
        ("ANNEAL_TEST_INSTALL_ROOT", fallback_install.path().as_os_str().to_os_string()),
        ("ANNEAL_SYSROOT", fallback_install.path().join("rust").into_os_string()),
    ]);
    let via_env = ToolchainEnv::resolve_with_env(
        ToolchainMode::InstalledBundle {
            install_root: empty_install.path().to_path_buf(),
            cli_bin: None,
            auditor_bin: None,
        },
        |key| env_map.get(key).cloned(),
    )
    .unwrap();
    assert_eq!(
        via_env.lean,
        fs::canonicalize(fallback_install.path().join("lean/bin/lean")).unwrap()
    );
    assert_eq!(via_env.sysroot, fs::canonicalize(fallback_install.path().join("rust")).unwrap());
}

#[test]
fn staged_workspace_logs_dir_and_finish_with_options_edges() {
    let builder = WorkspaceBuilder::new("ws-edges-", Duration::from_secs(2)).unwrap();
    let staged = builder.stage().unwrap();
    assert_eq!(staged.logs_dir(), staged.root_dir().join("logs").as_path());
    assert_ne!(staged.logs_dir(), staged.work_dir());
    assert_ne!(staged.logs_dir(), staged.store_dir());

    let ok_val = staged.finish_with_options(Ok(123usize), false, None).unwrap();
    assert_eq!(ok_val, 123);

    let diag = tempfile::tempdir().unwrap();
    let missing_sub = diag.path().join("missing");
    let diag_with_parent = missing_sub.join("..");
    let err_builder = WorkspaceBuilder::new("ws-err-", Duration::from_secs(2)).unwrap();
    let err_staged = err_builder.stage().unwrap();
    let retained_root = err_staged.root_dir().to_path_buf();
    let retained_name = retained_root.file_name().unwrap().to_owned();
    let err = err_staged
        .finish_with_options(Err::<(), String>("ws-boom".into()), false, Some(&diag_with_parent))
        .unwrap_err();
    assert!(err.contains("ws-boom"), "{err}");
    assert!(err.contains(&format!("evidence retained at {}", retained_root.display())), "{err}");
    assert!(err.contains("evidence exported to "), "{err}");
    assert_eq!(
        fs::read_to_string(diag.path().join(&retained_name).join("failure.txt")).unwrap(),
        "ws-boom"
    );
    assert!(!missing_sub.exists());
    fs::remove_dir_all(&retained_root).unwrap();
}
