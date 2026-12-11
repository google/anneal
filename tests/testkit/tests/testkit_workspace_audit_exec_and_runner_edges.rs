// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-testkit` covering
//! `StagedWorkspace::{run_audit, run_verify, exec}`,
//! `ExecutedRun::expect_code`, `WorkspaceBuilder::{copy_to_work,
//! add_store_package}`, `ReadOnlyTreeGuard::{freeze, restore}`,
//! `RunDirectory::{run_cases, run_cases_owned}`, `CaseDirectory::{write, copy,
//! run, run_shared}`, `select_cases`, and `ProcessSupervisor` / `Invocation`
//! edges.

#![forbid(unsafe_code)]

#[cfg(unix)]
use std::{ffi::OsStr, path::PathBuf};
use std::{
    fs,
    path::Path,
    sync::atomic::{AtomicUsize, Ordering},
    time::Duration,
};

use anneal_testkit::{
    CaseDirectory, Invocation, ProcessSupervisor, ReadOnlyTreeGuard, RunDirectory, ToolchainEnv,
    WorkspaceBuilder, ensure_child_subreaper, select_cases, write_json,
};
#[cfg(unix)]
use anneal_testkit::{VerifyReceipt, reject_symlink_components};
use serde_json::{Value, json};
use tempfile::TempDir;

#[cfg(unix)]
fn write_executable_atomic(dir: &Path, name: &str, body: &str) -> PathBuf {
    use std::{
        io::Write,
        process::{Command, Stdio},
    };
    let dest = dir.join(name);
    let sh = "cat > \"$1.tmp\" && chmod 0755 \"$1.tmp\" && mv -f \"$1.tmp\" \"$1\"";
    let mut c = Command::new("/bin/sh")
        .args(["-ceu", sh, "sh"])
        .arg(&dest)
        .stdin(Stdio::piped())
        .spawn()
        .expect("spawn script stager");
    c.stdin.take().expect("stdin").write_all(body.as_bytes()).expect("write script");
    assert!(c.wait().expect("wait stager").success());
    dest
}

#[cfg(unix)]
fn read_inv_args(log_dir: &Path) -> Vec<String> {
    let bytes = fs::read(log_dir.join("invocation.json")).expect("read invocation.json");
    let val: Value = serde_json::from_slice(&bytes).expect("parse invocation.json");
    serde_json::from_value(val["arguments"].clone()).expect("extract arguments")
}

fn dummy_tools(dir: &Path) -> ToolchainEnv {
    let lean = dir.join("lean");
    fs::write(&lean, b"").expect("write dummy lean");
    let sysroot = dir.join("sysroot");
    fs::create_dir_all(sysroot.join("lib")).expect("create sysroot/lib");
    ToolchainEnv {
        cli: None,
        capture: None,
        auditor: None,
        lean,
        lean_bin_dir: dir.to_path_buf(),
        sysroot,
        prebuilt_dir: None,
        has_ndjson_quorum_tools: false,
    }
}

#[test]
fn staged_workspace_missing_tools_and_exec_and_audit_verify_edges() {
    let dir = TempDir::new().expect("tempdir");
    let mut tools = dummy_tools(dir.path());
    let ws = WorkspaceBuilder::new("ws-exec-", Duration::from_secs(5)).expect("ws");
    let staged = ws.stage().expect("stage");

    let no_auditor = staged.run_audit(&tools, &[]).unwrap_err();
    assert!(no_auditor.contains("no `auditor`"), "{no_auditor}");
    let no_cli = staged.run_verify(&tools, &[]).unwrap_err();
    assert!(no_cli.contains("no `cli`"), "{no_cli}");

    let fake_cli = dir.path().join("cargo-anneal");
    fs::write(&fake_cli, b"").expect("fake cli");
    tools.cli = Some(fake_cli);
    let no_cap = staged.run_verify(&tools, &[]).unwrap_err();
    assert!(no_cap.contains("no `capture`"), "{no_cap}");

    #[cfg(unix)]
    {
        let out0 = staged
            .exec(&Invocation::new("/bin/sh", &["-c", "printf out0; printf err0 >&2"]))
            .expect("exec 0");
        assert!(out0.process.log_dir.ends_with("commands/0000"));
        assert_eq!(out0.output.stdout, b"out0");
        assert_eq!(out0.output.stderr, b"err0");
        out0.expect_code(0).expect("expect 0");
        assert!(out0.expect_code(7).unwrap_err().contains("expected exit code 7"));
        for artifact in ["invocation.json", "outcome.json", "stdout", "stderr", "reproduce.py"] {
            assert!(out0.process.log_dir.join(artifact).is_file(), "missing {artifact}");
        }

        let out1 = staged.exec(&Invocation::new("/bin/sh", &["-c", "exit 7"])).expect("exec 1");
        assert!(out1.process.log_dir.ends_with("commands/0001"));
        out1.expect_code(7).expect("expect 7");
        assert!(out1.expect_code(0).unwrap_err().contains("expected exit code 0"));

        let audit_json = json!({
            "graph": {"Trusted.Crate": []},
            "declarations": [],
            "kernelDeclarations": 7,
            "replayedDeclarations": 7,
            "checkedAlternateProofs": 1,
            "compilerOnlyNames": 0,
            "reachableDeclarations": 5,
            "axioms": ["propext"],
            "replay": true,
            "toolchain": "leanprover/lean4:v4.35.0",
            "guarantee": "kernel-replayed",
            "vettedModules": ["Trusted.Core"],
            "candidateFeatures": {}
        })
        .to_string();
        let audit_sh =
            format!("#!/bin/sh\nprintf '%s\\n' '{}'\n", audit_json.replace('\'', "'\\''"));
        tools.auditor = Some(write_executable_atomic(dir.path(), "auditor-ok", &audit_sh));
        let run_a = staged.run_audit(&tools, &[OsStr::new("--extra")]).expect("run_audit ok");
        assert_eq!(run_a.output.kernel_declarations, 7);
        assert!(run_a.output.replay);
        assert_eq!(run_a.output.vetted_modules, vec!["Trusted.Core"]);
        assert_eq!(
            read_inv_args(&run_a.process.log_dir),
            ["--lean", tools.lean.to_str().unwrap(), "--json", "--extra"]
        );

        tools.auditor =
            Some(write_executable_atomic(dir.path(), "auditor-bad", "#!/bin/sh\nprintf 'bad'\n"));
        let bad_a = staged.run_audit(&tools, &[]).unwrap_err();
        assert!(bad_a.contains("strict parse anneal-audit JSON report"), "{bad_a}");

        let verify_json = json!({
            "schema_version": 3, "status": "crate_verified", "taint_reasons": [],
            "elaboration_sandbox": null, "experimental": false, "candidate_features": [],
            "request_sha256": "a", "capture_sha256": "b", "capture_binary_sha256": "c",
            "toolchain_identity": {}, "model_manifest_sha256": "d",
            "specification_manifest_sha256": "e", "correspondence_provenance": {},
            "scope": {}, "selected": {}, "census": {}, "sources": {}, "configuration": {},
            "audit": {"replay": true},
            "timing_ms": {"capture": 1, "proof_and_audit": 2, "total": 3},
            "assumptions": [], "deferred": []
        })
        .to_string();
        let pb = dir.path().join("prebuilt");
        fs::create_dir_all(&pb).expect("prebuilt dir");
        let cap = dir.path().join("capture");
        fs::write(&cap, b"").expect("capture stub");
        let cli_sh =
            format!("#!/bin/sh\nprintf '%s\\n' '{}'\n", verify_json.replace('\'', "'\\''"));
        tools.cli = Some(write_executable_atomic(dir.path(), "cli-ok", &cli_sh));
        tools.capture = Some(cap);
        tools.prebuilt_dir = Some(pb);

        let run_v = staged.run_verify(&tools, &[OsStr::new("--crate")]).expect("run_verify");
        assert!(matches!(run_v.output, VerifyReceipt::Verified(_)));
        let args_v = read_inv_args(&run_v.process.log_dir);
        assert!(args_v.iter().any(|v| v == "--prebuilt-dir"));
        assert_eq!(args_v.last().unwrap(), "--crate");

        let run_nc = staged.run_verify(&tools, &[OsStr::new("--no-cache")]).expect("no-cache");
        assert!(!read_inv_args(&run_nc.process.log_dir).iter().any(|v| v == "--prebuilt-dir"));

        tools.cli = Some(write_executable_atomic(dir.path(), "cli-bad", "#!/bin/sh\nprintf '{'\n"));
        assert!(staged.run_verify(&tools, &[]).unwrap_err().contains("parse verify receipt JSON"));
    }

    staged.finish_with_options(Ok(()), false, None).expect("cleanup");
}

#[test]
fn workspace_copy_store_package_and_readonly_guard_edges() {
    let src_dir = TempDir::new().expect("src tempdir");
    fs::create_dir_all(src_dir.path().join("nested")).expect("mkdir nested");
    fs::write(src_dir.path().join("nested/a.txt"), b"hello").expect("write a.txt");

    let mut ws = WorkspaceBuilder::new("ws-copy-", Duration::from_secs(5)).expect("ws");
    ws.copy_to_work(src_dir.path(), "staged").expect("copy_to_work");
    assert_eq!(fs::read(ws.work_dir().join("staged/nested/a.txt")).unwrap(), b"hello");

    for bad in ["", ".", "..", "../escape", "/abs"] {
        assert!(ws.copy_to_work(src_dir.path(), bad).unwrap_err().contains("workspace-relative"));
    }
    let work_dir = ws.work_dir().to_path_buf();
    assert!(ws.copy_to_work(&work_dir, "self-sub").unwrap_err().contains("disjoint"));

    for bad_pkg in ["", ".", "..", "a/b", "/abs"] {
        assert!(
            ws.add_store_package(bad_pkg, false, |_| Ok(()))
                .unwrap_err()
                .contains("single normal store package name")
        );
    }
    let rw_pkg = ws
        .add_store_package("pkg-rw", false, |p| {
            fs::write(p.join("f"), b"1").map_err(|e| e.to_string())
        })
        .expect("rw pkg");
    assert!(rw_pkg.join("f").is_file());
    let dup_err = ws.add_store_package("pkg-rw", false, |_| Ok(())).unwrap_err();
    assert!(dup_err.contains("store package already exists"), "{dup_err}");

    #[cfg(unix)]
    {
        use std::os::unix::fs::{PermissionsExt, symlink};
        let outside = TempDir::new().expect("outside");
        symlink(outside.path(), ws.work_dir().join("sym")).expect("symlink work/sym");
        assert!(ws.copy_to_work(src_dir.path(), "sym/into").unwrap_err().contains("symlink"));
        assert!(!outside.path().join("into").exists());

        let tree = src_dir.path().join("ro-tree");
        fs::create_dir_all(tree.join("sub")).expect("mkdir ro-tree");
        let ro_file = tree.join("sub/file.txt");
        fs::write(&ro_file, b"data").expect("write ro file");
        fs::set_permissions(&ro_file, fs::Permissions::from_mode(0o644)).expect("chmod ro file");
        let mut guard = ReadOnlyTreeGuard::freeze(&tree).expect("freeze");
        assert_eq!(guard.path(), tree.as_path());
        assert_eq!(fs::metadata(&tree).unwrap().permissions().mode() & 0o777, 0o555);
        assert_eq!(fs::metadata(&ro_file).unwrap().permissions().mode() & 0o777, 0o444);
        guard.restore().expect("first restore");
        guard.restore().expect("second restore idempotent");
        assert_ne!(fs::metadata(&tree).unwrap().permissions().mode() & 0o200, 0);
        assert_ne!(fs::metadata(&ro_file).unwrap().permissions().mode() & 0o200, 0);
    }

    let missing_err = ReadOnlyTreeGuard::freeze(src_dir.path().join("absent")).unwrap_err();
    assert!(missing_err.contains("inspect"), "{missing_err}");
}

#[test]
fn run_directory_preflight_sorting_panics_and_case_directory_edges() {
    assert_eq!(select_cases(&["z", "a", "m"], None).unwrap(), ["a", "m", "z"]);
    assert_eq!(select_cases(&["z", "a", "m"], Some("m")).unwrap(), ["m"]);
    assert!(select_cases(&[], None).is_err());
    assert!(select_cases(&["dup", "dup"], None).is_err());
    assert!(select_cases(&["a/b"], None).is_err());
    assert!(select_cases(&["a"], Some("missing")).is_err());

    let run = RunDirectory::new("rev-edges", Duration::from_secs(5)).expect("run dir");
    assert_eq!(
        run.run_cases(&["a"], 0, |_, _| Ok(())).unwrap_err(),
        "case list and worker count must be nonempty"
    );
    assert_eq!(
        run.run_cases_owned(&[], 2, |_, _| Ok(())).unwrap_err(),
        "case list and worker count must be nonempty"
    );

    let ran = AtomicUsize::new(0);
    for invalid in [&["dup", "dup"][..], &["good", "../bad"][..], &["good", "a/b"][..], &[""][..]] {
        let err = run
            .run_cases(invalid, 2, |_, _| {
                ran.fetch_add(1, Ordering::SeqCst);
                Ok(())
            })
            .unwrap_err();
        assert!(!err.is_empty());
    }
    assert_eq!(ran.load(Ordering::SeqCst), 0);
    assert!(!run.path().join("cases").exists(), "cases dir created before preflight passed");

    let agg_err = run
        .run_cases(&["z_err", "m_panic", "a_ok", "b_err"], 2, |name, case| match name {
            "a_ok" => case.write("ok.txt", b"yes"),
            "b_err" => Err("fail-b".into()),
            "m_panic" => panic!("boom"),
            "z_err" => Err("fail-z".into()),
            _ => unreachable!(),
        })
        .unwrap_err();
    assert_eq!(agg_err, "b_err: fail-b\nm_panic: case panicked\nz_err: fail-z");
    assert_eq!(fs::read(run.path().join("cases/a_ok/ok.txt")).unwrap(), b"yes");

    run.run_cases_owned(&["owned_b", "owned_a"], 2, |name, case: CaseDirectory<'_>| {
        case.write("name.txt", name.as_bytes())?;
        #[cfg(unix)]
        {
            let o0 = case.run_shared(&Invocation::new("/bin/sh", &["-c", "printf x"]))?;
            o0.expect_code(0)?;
            assert!(o0.log_dir.ends_with("commands/0000"));
            let o1 = case.run_shared(&Invocation::new("/bin/sh", &["-c", "printf y"]))?;
            o1.expect_code(0)?;
            assert!(o1.log_dir.ends_with("commands/0001"));
        }
        Ok(())
    })
    .expect("run_cases_owned");

    let edge_case = run.case("case_edges").expect("case_edges");
    let src = TempDir::new().expect("src");
    fs::write(src.path().join("f.txt"), b"v").expect("write f.txt");
    for bad in ["", ".", "..", "/abs", "../esc"] {
        assert!(edge_case.write(bad, b"x").is_err(), "write accepted {bad:?}");
        assert!(edge_case.copy(src.path(), bad).is_err(), "copy accepted {bad:?}");
    }
    assert!(edge_case.copy(edge_case.path(), "sub").unwrap_err().contains("disjoint"));

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let out = TempDir::new().expect("out");
        symlink(out.path(), edge_case.path().join("link")).expect("symlink case/link");
        assert!(edge_case.write("link/pwn", b"x").unwrap_err().contains("symlink"));
        assert!(edge_case.copy(src.path(), "link/pwn").unwrap_err().contains("symlink"));
        assert!(!out.path().join("pwn").exists());

        let sym_src = src.path().join("sym-src");
        symlink(src.path().join("f.txt"), &sym_src).expect("sym src");
        assert!(edge_case.copy(&sym_src, "copied").is_err());
    }
}

#[test]
fn process_supervisor_invocation_and_subreaper_edges() {
    ensure_child_subreaper().expect("subreaper 1");
    ensure_child_subreaper().expect("subreaper 2");
    assert!(
        ProcessSupervisor::new(Duration::ZERO)
            .unwrap_err()
            .contains("process timeout must be positive")
    );

    let dir = TempDir::new().expect("proc dir");
    let root = fs::canonicalize(dir.path()).expect("canon proc dir");
    let work = root.join("work");
    fs::create_dir_all(&work).expect("mkdir work");
    let sup = ProcessSupervisor::new(Duration::from_secs(5)).expect("supervisor");

    let rel_inv = Invocation::with_os_args("sh", ["-c", "true"]);
    assert!(
        sup.run(&rel_inv, &work, &root.join("logs/0000"), &root)
            .unwrap_err()
            .contains("tool path must be absolute")
    );

    #[cfg(unix)]
    {
        let inv = Invocation::with_os_args("/bin/sh", ["-c", "printf '%s:%s' \"$K\" \"$1\"", "_"])
            .arg("val")
            .env("K", "v");
        let log0 = root.join("logs/0000");
        let out = sup.run(&inv, &work, &log0, &root).expect("sup run");
        out.expect_code(0).expect("exit 0");
        assert_eq!(out.stdout, b"v:val");
        assert!(sup.run(&inv, &work, &log0, &root).is_err());

        let sym_log = root.join("sym-logs");
        std::os::unix::fs::symlink(&root, &sym_log).expect("symlink log");
        assert!(
            sup.run(&inv, &work, &sym_log.join("0001"), &root).unwrap_err().contains("symlink")
        );
        reject_symlink_components(&sym_log).unwrap_err();
    }

    let jpath = root.join("data.json");
    write_json(&jpath, &json!({"ok": true})).expect("write_json");
    assert_eq!(
        serde_json::from_slice::<Value>(&fs::read(&jpath).unwrap()).unwrap(),
        json!({"ok": true})
    );
}
