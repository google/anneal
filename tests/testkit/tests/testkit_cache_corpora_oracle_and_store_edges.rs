// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal_testkit` covering `SharedOleanCache`
//! permissions and symlink rejection, `corpora` parsing/evaluation/blessing,
//! `sha256_hex` boundary padding, `oracle_core` fault normalization,
//! `inspect_elf64`, `ToolchainEnv` validation, and `WorkspaceBuilder` fences.

#![forbid(unsafe_code)]

use std::{
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};

use anneal_testkit::{
    BlessPatch, CaseExpectationResult, CaseOutcome, DirectiveParser, FailureStage, Invocation,
    PrimaryExpectation, RunDirectory, SharedOleanCache, StageFailure, ToolchainEnv, ToolchainMode,
    UbFaultClass, WorkspaceBuilder, apply_bless_patches, classify_ub_fault_detail, evaluate_case,
    inspect_elf64, sha256_hex, ub_fault_causes_compatible, write_regular_file,
};
use serde_json::Value;
use tempfile::TempDir;

#[cfg(unix)]
fn write_executable_atomic(dir: &Path, name: &str, body: &str) -> PathBuf {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let final_path = dir.join(name);
    let mut child = Command::new("/bin/sh")
        .args([
            "-ceu",
            "cat > \"$1.tmp\" && chmod 0755 \"$1.tmp\" && mv -f \"$1.tmp\" \"$1\"",
            "sh",
        ])
        .arg(&final_path)
        .stdin(Stdio::piped())
        .spawn()
        .expect("spawn script stager");
    {
        let mut stdin = child.stdin.take().expect("open stager stdin");
        stdin.write_all(body.as_bytes()).expect("write script body");
    }
    assert!(child.wait().expect("wait script stager").success());
    final_path
}

#[cfg(unix)]
#[test]
fn shared_olean_cache_permissions_and_symlink_rejection_edges() {
    use std::os::unix::fs::{PermissionsExt, symlink};

    let frozen = SharedOleanCache::from_seed_dir(None, true).expect("readonly cache");
    let v2_ro =
        fs::metadata(frozen.olean_cache_dir().join("v2")).expect("v2 meta").permissions().mode()
            & 0o777;
    assert_eq!(v2_ro, 0o500);

    let isolated = SharedOleanCache::isolated().expect("isolated cache");
    let v2_priv =
        fs::metadata(isolated.olean_cache_dir().join("v2")).expect("v2 meta").permissions().mode()
            & 0o777;
    assert_eq!(v2_priv, 0o700);

    let rw = SharedOleanCache::from_seed_dir(None, false).expect("rw cache");
    let home_mode = fs::metadata(rw.home_dir()).expect("home meta").permissions().mode() & 0o777;
    assert_eq!(home_mode, 0o700);

    // Reject symlinked seed entry alongside a valid sibling positive control.
    let seed = TempDir::new().expect("seed tempdir");
    let bad_name = "a".repeat(64);
    let bad_dir = seed.path().join("v2").join(&bad_name);
    fs::create_dir_all(&bad_dir).expect("create bad seed entry dir");
    fs::write(bad_dir.join("metadata.json"), b"{}").expect("write bad metadata");
    let outside = seed.path().join("outside.olean");
    fs::write(&outside, b"secret").expect("write outside");
    symlink(&outside, bad_dir.join("payload.olean")).expect("symlink payload");

    let good_name = "b".repeat(64);
    let good_dir = seed.path().join("v2").join(&good_name);
    fs::create_dir_all(&good_dir).expect("create good seed entry dir");
    fs::write(good_dir.join("metadata.json"), b"{}").expect("write good metadata");

    let seeded =
        SharedOleanCache::from_seed_dir(Some(seed.path()), false).expect("from_seed_dir symlink");
    assert_eq!(seeded.seeded_entries(), 1);
    let dst_v2 = seeded.olean_cache_dir().join("v2");
    assert!(dst_v2.join(&good_name).is_dir());
    assert!(!dst_v2.join(&bad_name).exists());
}

#[test]
fn corpora_parse_evaluate_and_bless_edges() {
    let err_cap = DirectiveParser::parse(
        "s",
        Path::new("t.rs"),
        "//@ fail(capture): \"err\"\n//@ mir-contains: \"x\"\nfn f() {}\n",
    )
    .unwrap_err();
    assert!(err_cap.contains("capture"), "err={err_cap}");

    let err_name = DirectiveParser::parse(
        "s",
        Path::new("t.rs"),
        "// === case: bad-name ===\n//@ pass\nfn f() {}\n",
    )
    .unwrap_err();
    assert!(err_name.contains("invalid case name"), "err={err_name}");

    let normalized = DirectiveParser::parse("s", Path::new("t.rs"), "//@ pass\nfn f() {}")
        .expect("normalize trailing newline");
    assert_eq!(normalized[0].source, "fn f() {}\n");

    let base_case = &normalized[0];
    let mut fail_case = base_case.clone();
    fail_case.expectation =
        PrimaryExpectation::Fail { stage: FailureStage::Spec, substring: "bad".to_owned() };
    let actual_audit = CaseExpectationResult::Failed {
        message: "audit err".to_owned(),
        failure: Some(StageFailure { stage: FailureStage::Audit, diagnostic: "bad".to_owned() }),
        mir_lean: None,
    };
    let fail_out = evaluate_case(&fail_case, &actual_audit, false);
    assert!(
        matches!(&fail_out, CaseOutcome::Failed(msg) if msg.contains("failure mismatch")),
        "outcome={fail_out:?}"
    );

    let mut kb_case = base_case.clone();
    kb_case.expectation = PrimaryExpectation::KnownBug {
        issue: 1,
        stage: FailureStage::Spec,
        substring: "bad".to_owned(),
    };
    let kb_out = evaluate_case(&kb_case, &actual_audit, false);
    assert!(
        matches!(&kb_out, CaseOutcome::Failed(msg) if msg.contains("known_bug(#1) mismatch")),
        "outcome={kb_out:?}"
    );

    let dir = TempDir::new().expect("bless dir");
    let fix_path = dir.path().join("kb.rs");
    fs::write(&fix_path, "//@ known_bug(#7, spec): \"old\"\nfn f() {}\n").expect("write fixture");
    apply_bless_patches(&[BlessPatch {
        file_path: fix_path.clone(),
        line_idx: 0,
        replacement: "//@ known_bug(#7, audit): \"new\"".to_owned(),
    }])
    .expect("bless known_bug stage update");
    let blessed_text = fs::read_to_string(&fix_path).expect("read blessed");
    assert!(blessed_text.starts_with("//@ known_bug(#7, audit): \"new\"\n"));
}

#[test]
fn digest_oracle_and_store_elf_edges() {
    assert_eq!(
        sha256_hex(&[b'a'; 55]),
        "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"
    );

    assert!(ub_fault_causes_compatible(
        "invalid scheduled ReturnBytes for   ",
        "invalid scheduled ReturnBytes for foo"
    ));
    assert_eq!(
        classify_ub_fault_detail("UB: overflow in signed division"),
        UbFaultClass::UncheckedArithOrDivOverflow
    );

    // Dual `PT_INTERP` headers: `inspect_elf64` must keep only the first.
    let dir = TempDir::new().expect("elf dir");
    let elf_path = dir.path().join("dual_interp.elf");
    let first = b"/lib/first\0";
    let second = b"/lib/second\0";
    let off1 = 64 + 2 * 56;
    let off2 = off1 + first.len();
    let mut elf = vec![0u8; off2 + second.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[16..18].copy_from_slice(&2u16.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());
    for (idx, (off, payload)) in [(off1, &first[..]), (off2, &second[..])].into_iter().enumerate() {
        let base = 64 + idx * 56;
        elf[base..base + 4].copy_from_slice(&3u32.to_le_bytes());
        elf[base + 8..base + 16].copy_from_slice(&(off as u64).to_le_bytes());
        elf[base + 32..base + 40].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        elf[off..off + payload.len()].copy_from_slice(payload);
    }
    fs::write(&elf_path, &elf).expect("write elf");
    assert_eq!(
        inspect_elf64(&elf_path).expect("inspect_elf64").pt_interp.as_deref(),
        Some("/lib/first")
    );

    let run = RunDirectory::new("rev", Duration::from_secs(5)).expect("RunDirectory::new");
    let mut case = run.case("c1").expect("case c1");
    let inv = Invocation::new(env!("CARGO"), &["--version"]);
    let outcome = case.run(&inv).expect("run cargo --version");
    let repro = fs::read_to_string(outcome.log_dir.join("reproduce.py")).expect("read reproduce");
    assert!(repro.contains("here.parents[3]"), "repro={repro}");
}

#[test]
fn toolchain_and_workspace_validation_edges() {
    let dir = TempDir::new().expect("toolchain dir");
    let fake_root = dir.path().join("fake_repo");
    fs::create_dir_all(fake_root.join("trusted/lean")).expect("create fake trusted/lean");
    fs::write(fake_root.join("trusted/lean/lean-toolchain"), "leanprover/lean4:v4.35.0\n")
        .expect("write toolchain");
    let crate_dir = fake_root.join("tests/crate");
    fs::create_dir_all(&crate_dir).expect("create crate dir");
    let root_err = ToolchainEnv::repo_root_from_manifest(&crate_dir).unwrap_err();
    assert!(root_err.contains("is not an Anneal repository root"), "err={root_err}");

    let fake_lean = dir.path().join("lean");
    fs::write(&fake_lean, b"").expect("write dummy lean");
    let empty_sysroot = dir.path().join("sysroot");
    fs::create_dir_all(&empty_sysroot).expect("create empty sysroot");
    let sys_err = ToolchainEnv::resolve_with_env(
        ToolchainMode::WorkspaceBuild { cli_bin: None, capture_bin: None, auditor_bin: None },
        |k| match k {
            "ANNEAL_LEAN" => Some(OsString::from(fake_lean.as_os_str())),
            "ANNEAL_SYSROOT" => Some(OsString::from(empty_sysroot.as_os_str())),
            _ => None,
        },
    )
    .unwrap_err();
    assert!(sys_err.contains("missing compiler sysroot lib/ directory"), "err={sys_err}");

    let ws_err =
        WorkspaceBuilder::new("p-", Duration::ZERO).map_or_else(|e| e, |_| panic!("zero timeout"));
    assert!(ws_err.contains("workspace timeout must be positive"), "err={ws_err}");

    let checkout = dir.path().join("checkout");
    for (rel, body) in [
        ("trusted/lean/lean-toolchain", b"tc" as &[u8]),
        ("trusted/lean/foundation-lock.json", b"{}"),
        ("trusted/audit/TrustedBoundary.lean", b"-- tb"),
        ("trusted/audit/SpecPreflight.lean", b"spec-preflight-marker"),
        ("trusted/audit/library-lock.json", b"{}"),
    ] {
        let p = checkout.join(rel);
        fs::create_dir_all(p.parent().unwrap()).expect("mkdir lock parent");
        fs::write(&p, body).expect("write lockfile");
    }
    let mut ws = WorkspaceBuilder::new("locks-", Duration::from_secs(5)).expect("ws locks");
    ws.seed_minimal_audit_locks(&checkout).expect("seed_minimal_audit_locks");
    assert_eq!(
        fs::read(ws.work_dir().join("trusted/audit/SpecPreflight.lean")).expect("read seeded"),
        b"spec-preflight-marker"
    );
    ws.stage().expect("stage").finish_with_options(Ok(()), false, None).expect("cleanup");

    let keep_ws = WorkspaceBuilder::new("keep-", Duration::from_secs(5)).expect("ws keep");
    let staged = keep_ws.stage().expect("stage keep");
    let root = staged.root_dir().to_path_buf();
    staged.finish_with_options(Ok(()), true, None).expect("keep sandbox");
    assert!(root.is_dir(), "expected kept sandbox at {}", root.display());
    fs::remove_dir_all(&root).expect("clean kept sandbox");
}

#[cfg(unix)]
#[test]
fn workspace_capture_env_and_unix_sandbox_perm_edges() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = TempDir::new().expect("ws unix dir");
    let stub_capture = write_executable_atomic(
        tmp.path(),
        "anneal-rustc-capture",
        "#!/bin/sh\n\
         printf '{\"status\":\"captured\",\"capture\":\"c\",\"lean\":\"l\",'\n\
         printf '\"selected_count\":0,\"census_count\":0,\"source_count\":0}\\n'\n\
         exit 0\n",
    );
    let lean_bin = tmp.path().join("lean");
    fs::write(&lean_bin, b"").expect("dummy lean");
    let sysroot = tmp.path().join("sysroot");
    let sysroot_lib = sysroot.join("lib");
    fs::create_dir_all(&sysroot_lib).expect("sysroot lib");
    let tools = ToolchainEnv {
        cli: None,
        capture: Some(stub_capture),
        auditor: None,
        lean: lean_bin,
        lean_bin_dir: tmp.path().to_path_buf(),
        sysroot,
        prebuilt_dir: None,
        has_ndjson_quorum_tools: false,
    };
    let ws = WorkspaceBuilder::new("cap-", Duration::from_secs(5)).expect("ws cap");
    let staged = ws.stage().expect("stage cap");
    let cap_run = staged.run_capture(&tools, &[]).expect("run_capture");
    let inv_json: Value = serde_json::from_slice(
        &fs::read(cap_run.process.log_dir.join("invocation.json")).expect("read invocation.json"),
    )
    .expect("parse invocation.json");
    #[cfg(target_os = "macos")]
    let lib_var = "DYLD_LIBRARY_PATH";
    #[cfg(not(target_os = "macos"))]
    let lib_var = "LD_LIBRARY_PATH";
    assert_eq!(
        inv_json["environment"][lib_var].as_str(),
        Some(sysroot_lib.to_str().expect("utf8 lib"))
    );
    staged.finish_with_options(Ok(()), false, None).expect("cleanup cap");

    // `ReadOnlyTreeGuard::disarm`: kept frozen store keeps `0o555` on drop.
    let mut ro_ws = WorkspaceBuilder::new("ro-", Duration::from_secs(5)).expect("ws ro");
    let pkg = ro_ws
        .add_store_package("pkg", true, |p| write_regular_file(&p.join("f"), b"ok"))
        .expect("add_store_package");
    let ro_staged = ro_ws.stage().expect("stage ro");
    let ro_root = ro_staged.root_dir().to_path_buf();
    ro_staged.finish_with_options(Ok(()), true, None).expect("finish keep ro");
    assert_eq!(fs::metadata(&pkg).expect("pkg meta").permissions().mode() & 0o777, 0o555);
    fs::set_permissions(&pkg, fs::Permissions::from_mode(0o700)).expect("unfreeze pkg");
    fs::set_permissions(pkg.join("f"), fs::Permissions::from_mode(0o600)).expect("unfreeze f");
    fs::remove_dir_all(&ro_root).expect("clean kept ro_root");

    // `export_evidence` sets `0o700` on destination directory.
    let exp_ws = WorkspaceBuilder::new("exp-", Duration::from_secs(5)).expect("ws exp");
    let exp_staged = exp_ws.stage().expect("stage exp");
    let exp_kept = exp_staged.root_dir().to_path_buf();
    let exp_dest = tmp.path().join("exported");
    let _ = exp_staged
        .finish_with_options::<()>(Err("boom".to_owned()), false, Some(&exp_dest))
        .unwrap_err();
    let exported = exp_dest.join(exp_kept.file_name().expect("exp_kept name"));
    assert_eq!(fs::metadata(&exported).expect("exp meta").permissions().mode() & 0o777, 0o700);
    fs::remove_dir_all(&exp_kept).expect("clean retained exp_kept");
}
