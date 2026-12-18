// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#[cfg(unix)]
use std::os::unix::{ffi::OsStrExt, fs::PermissionsExt};
use std::{
    collections::BTreeMap,
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};

use anneal_testkit::{
    Invocation, ReadOnlyTreeGuard, ToolchainEnv, ToolchainMode, WorkspaceBuilder, sha256_bytes,
    sha256_hex,
    toolchain::{os_args, path_as_utf8_str},
};

fn repo_root() -> PathBuf {
    ToolchainEnv::repo_root_from_manifest(Path::new(env!("CARGO_MANIFEST_DIR"))).unwrap()
}

#[test]
fn workspace_builder_staging_locks_and_ro_guard_edges() {
    let err = WorkspaceBuilder::new("p-", Duration::ZERO).unwrap_err();
    assert!(err.contains("workspace timeout must be positive"), "{err}");

    let mut ws = WorkspaceBuilder::new("tk-ws-", Duration::from_secs(5)).unwrap();
    let root = ws.root_dir().to_path_buf();
    assert!(ws.work_dir().starts_with(&root) && ws.store_dir().starts_with(&root));
    assert!(ws.logs_dir().starts_with(&root));
    assert_ne!(ws.work_dir(), ws.store_dir());

    for bad_rel in [Path::new(""), Path::new("../esc"), Path::new("/abs/p")] {
        let e = ws.write_work_file(bad_rel, b"x").unwrap_err();
        assert!(e.contains("expected a workspace-relative path"), "{bad_rel:?}: {e}");
    }

    let empty_dir = tempfile::tempdir().unwrap();
    let lock_err = ws.seed_minimal_audit_locks(empty_dir.path()).unwrap_err();
    assert!(lock_err.contains("trusted/lean/lean-toolchain"), "{lock_err}");

    let root_checkout = repo_root();
    ws.seed_minimal_audit_locks(&root_checkout).unwrap();
    for rel in [
        "trusted/lean/lean-toolchain",
        "trusted/lean/foundation-lock.json",
        "trusted/audit/TrustedBoundary.lean",
        "trusted/audit/SpecPreflight.lean",
        "trusted/audit/library-lock.json",
    ] {
        assert_eq!(
            fs::read(ws.work_dir().join(rel)).unwrap(),
            fs::read(root_checkout.join(rel)).unwrap(),
            "mismatch for {rel}"
        );
    }
    assert!(!ws.work_dir().join("vendor").exists() && !ws.work_dir().join("target").exists());

    // copy_to_work copies nested trees cleanly and rejects overlap/symlinks.
    let fix_dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(fix_dir.path().join("sub")).unwrap();
    fs::write(fix_dir.path().join("sub/a.txt"), b"alpha").unwrap();
    #[cfg(unix)]
    std::os::unix::fs::symlink("a.txt", fix_dir.path().join("sub/rel_link")).unwrap();
    ws.copy_to_work(fix_dir.path(), "copied").unwrap();
    assert_eq!(fs::read(ws.work_dir().join("copied/sub/a.txt")).unwrap(), b"alpha");
    #[cfg(unix)]
    assert_eq!(
        fs::read_link(ws.work_dir().join("copied/sub/rel_link")).unwrap(),
        Path::new("a.txt")
    );
    let copied_src = ws.work_dir().join("copied");
    let overlap_err = ws.copy_to_work(&copied_src, "copied/inner").unwrap_err();
    assert!(overlap_err.contains("disjoint"), "{overlap_err}");

    #[cfg(unix)]
    {
        let out_dir = tempfile::tempdir().unwrap();
        std::os::unix::fs::symlink(out_dir.path(), ws.work_dir().join("ext_link")).unwrap();
        let sym_w = ws.write_work_file("ext_link/escape.txt", b"no").unwrap_err();
        assert!(sym_w.contains("symlink"), "{sym_w}");
        let sym_c = ws.copy_to_work(fix_dir.path(), "ext_link/sub").unwrap_err();
        assert!(sym_c.contains("symlink"), "{sym_c}");
    }

    for bad_pkg in ["", "a/b", ".."] {
        assert!(ws.add_store_package(bad_pkg, false, |_| Ok(())).is_err(), "{bad_pkg:?}");
    }
    let pkg = ws
        .add_store_package("0001-ro", true, |dir| {
            fs::create_dir_all(dir.join("sub")).unwrap();
            fs::write(dir.join("sub/data"), b"v1").map_err(|e| e.to_string())
        })
        .unwrap();
    #[cfg(unix)]
    {
        assert_eq!(fs::metadata(&pkg).unwrap().permissions().mode() & 0o777, 0o555);
        assert_eq!(fs::metadata(pkg.join("sub/data")).unwrap().permissions().mode() & 0o777, 0o444);
    }
    let dup_err = ws.add_store_package("0001-ro", false, |_| Ok(())).unwrap_err();
    assert!(dup_err.contains("store package already exists"), "{dup_err}");

    let staged = ws.stage().unwrap();
    let run_json = fs::read_to_string(staged.root_dir().join("run.json")).unwrap();
    assert!(run_json.contains("\"process_timeout_seconds\": 5"), "{run_json}");
    let c0 = staged.next_command_log_dir();
    let c1 = staged.next_command_log_dir();
    assert!(c0.ends_with("commands/0000") && c1.ends_with("commands/0001"));
    staged.finish_with_options(Ok(()), false, None).unwrap();
    assert!(!root.exists());

    // ReadOnlyTreeGuard freeze/path/idempotent restore works across calls.
    let guard_dir = tempfile::tempdir().unwrap();
    fs::create_dir_all(guard_dir.path().join("bin")).unwrap();
    fs::write(guard_dir.path().join("bin/f"), b"hello").unwrap();
    let mut guard = ReadOnlyTreeGuard::freeze(guard_dir.path()).unwrap();
    assert_eq!(guard.path(), guard_dir.path());
    #[cfg(unix)]
    assert_eq!(fs::metadata(guard.path()).unwrap().permissions().mode() & 0o777, 0o555);
    guard.restore().unwrap();
    #[cfg(unix)]
    assert_eq!(fs::metadata(guard.path()).unwrap().permissions().mode() & 0o700, 0o700);
    guard.restore().unwrap();
}

#[test]
fn staged_workspace_exec_missing_tools_and_finish_retention_edges() {
    let mut ws = WorkspaceBuilder::new("tk-exec-", Duration::from_secs(5)).unwrap();
    ws.write_work_file("keep.txt", b"payload").unwrap();
    let staged = ws.stage().unwrap();

    // Missing tool coordinates in ToolchainEnv fail cleanly before spawning.
    let dir = tempfile::tempdir().unwrap();
    let lean_dir = dir.path().join("lean/bin");
    let rust_lib = dir.path().join("rust/lib");
    fs::create_dir_all(&lean_dir).unwrap();
    fs::create_dir_all(&rust_lib).unwrap();
    let fake_lean = lean_dir.join("lean");
    fs::write(&fake_lean, b"#!/bin/sh\n").unwrap();
    let env_map = BTreeMap::from([
        ("ANNEAL_LEAN", fake_lean.as_os_str().to_os_string()),
        ("ANNEAL_SYSROOT", dir.path().join("rust").into_os_string()),
    ]);
    let tools = ToolchainEnv::resolve_with_env(
        ToolchainMode::WorkspaceBuild { cli_bin: None, capture_bin: None, auditor_bin: None },
        |k| env_map.get(k).cloned(),
    )
    .unwrap();
    assert!(tools.cli.is_none() && tools.capture.is_none() && tools.auditor.is_none());
    assert!(staged.run_verify(&tools, &[]).unwrap_err().contains("has no `cli`"));
    assert!(staged.run_capture(&tools, &[]).unwrap_err().contains("has no `capture`"));
    assert!(staged.run_audit(&tools, &[]).unwrap_err().contains("has no `auditor`"));

    let res = staged.exec(&Invocation::new("/bin/sh", &["-c", "printf out && exit 3"])).unwrap();
    assert_eq!(res.output.stdout, b"out");
    res.expect_code(3).unwrap();
    let code_err = res.expect_code(0).unwrap_err();
    assert!(code_err.contains("expected exit code 0"), "{code_err}");

    // keep_sandbox = true preserves root_dir and work_dir contents.
    let root_keep = staged.root_dir().to_path_buf();
    let val = staged.finish_with_options(Ok(99u8), true, None).unwrap();
    assert_eq!(val, 99u8);
    assert_eq!(fs::read(root_keep.join("work/keep.txt")).unwrap(), b"payload");
    fs::remove_dir_all(&root_keep).unwrap();

    // Err finish exports failure.txt and skips multi-GiB installation/ tree.
    let mut ws2 = WorkspaceBuilder::new("tk-err-", Duration::from_secs(5)).unwrap();
    ws2.write_work_file("x.rs", b"fn x() {}\n").unwrap();
    fs::create_dir(ws2.root_dir().join("installation")).unwrap();
    fs::write(ws2.root_dir().join("installation/big.bin"), b"ignored").unwrap();
    let root2 = ws2.root_dir().to_path_buf();
    let staged2 = ws2.stage().unwrap();
    let diag = tempfile::tempdir().unwrap();
    let ferr = staged2
        .finish_with_options::<()>(Err("boom".into()), false, Some(diag.path()))
        .unwrap_err();
    assert!(ferr.contains("boom") && ferr.contains("evidence retained at"), "{ferr}");
    assert!(ferr.contains("evidence exported to"), "{ferr}");
    let exp = diag.path().join(root2.file_name().unwrap());
    assert_eq!(fs::read_to_string(exp.join("failure.txt")).unwrap(), "boom");
    assert!(!exp.join("installation").exists());
    fs::remove_dir_all(&root2).unwrap();

    // Non-disjoint export target fails cleanly while retaining root.
    let ws3 = WorkspaceBuilder::new("tk-nondis-", Duration::from_secs(5)).unwrap();
    let root3 = ws3.root_dir().to_path_buf();
    let staged3 = ws3.stage().unwrap();
    let exp_err =
        staged3.finish_with_options::<()>(Err("orig".into()), false, Some(&root3)).unwrap_err();
    assert!(
        exp_err.contains("orig") && exp_err.contains("evidence export must be disjoint"),
        "{exp_err}"
    );
    fs::remove_dir_all(&root3).unwrap();
}

#[test]
fn toolchain_discovery_rejections_and_digest_padding_edges() {
    assert_eq!(os_args(&["verify", "--json"]), vec![OsStr::new("verify"), OsStr::new("--json")]);
    assert_eq!(path_as_utf8_str(Path::new("a/b.rs"), "src").unwrap(), "a/b.rs");
    #[cfg(unix)]
    {
        let bad = OsStr::from_bytes(b"bad\xff");
        let e = path_as_utf8_str(Path::new(bad), "bad_path").unwrap_err();
        assert!(e.contains("bad_path path is not valid UTF-8"), "{e}");
    }

    let tmp = tempfile::tempdir().unwrap();
    assert!(ToolchainEnv::repo_root_from_manifest(Path::new("/")).is_err());
    let deep = tmp.path().join("a/b/c");
    fs::create_dir_all(&deep).unwrap();
    let e = ToolchainEnv::repo_root_from_manifest(&deep).unwrap_err();
    assert!(e.contains("is not an Anneal repository root"), "{e}");

    let e = ToolchainEnv::resolve_with_env(
        ToolchainMode::InstalledBundle {
            install_root: tmp.path().join("missing"),
            cli_bin: None,
            auditor_bin: None,
        },
        |_| None,
    )
    .unwrap_err();
    assert!(e.contains("cannot resolve install_root"), "{e}");

    // Missing LEAN/HOME/XDG fails closed; missing sysroot lib/ fails closed.
    let lean_dir = tmp.path().join("xdg/anneal/toolchain/v4/lean/bin");
    fs::create_dir_all(&lean_dir).unwrap();
    let xdg_lean = lean_dir.join("lean");
    fs::write(&xdg_lean, b"lean").unwrap();
    let bad_sr = tmp.path().join("bad_sysroot");
    fs::create_dir_all(&bad_sr).unwrap();

    let no_lean = ToolchainEnv::resolve_with_env(
        ToolchainMode::WorkspaceBuild { cli_bin: None, capture_bin: None, auditor_bin: None },
        |_| None,
    )
    .unwrap_err();
    assert!(no_lean.contains("cannot find pinned Lean 4.35.0"), "{no_lean}");

    let env_xdg = BTreeMap::from([
        ("XDG_CACHE_HOME", tmp.path().join("xdg").into_os_string()),
        ("ANNEAL_SYSROOT", bad_sr.into_os_string()),
    ]);
    let sr_err = ToolchainEnv::resolve_with_env(
        ToolchainMode::WorkspaceBuild { cli_bin: None, capture_bin: None, auditor_bin: None },
        |k| env_xdg.get(k).cloned(),
    )
    .unwrap_err();
    assert!(sr_err.contains("missing compiler sysroot lib/ directory"), "{sr_err}");

    // Partial quorum tools (2 of 3) sets has_ndjson_quorum_tools = false.
    let inst = tmp.path().join("inst");
    fs::create_dir_all(inst.join("lean/bin")).unwrap();
    fs::create_dir_all(inst.join("rust/lib")).unwrap();
    fs::create_dir_all(inst.join("bin")).unwrap();
    for f in ["lean/bin/lean", "lean/bin/leanexport", "lean/bin/nanoda_bin", "bin/cli"] {
        fs::write(inst.join(f), b"stub").unwrap();
    }
    let dir_err = ToolchainEnv::resolve_with_env(
        ToolchainMode::InstalledBundle {
            install_root: inst.clone(),
            cli_bin: Some(inst.join("bin")),
            auditor_bin: None,
        },
        |_| None,
    )
    .unwrap_err();
    assert!(dir_err.contains("expected installed cargo-anneal to be a file"), "{dir_err}");

    let inst_env =
        BTreeMap::from([("ANNEAL_TEST_CARGO_ANNEAL", inst.join("bin/cli").into_os_string())]);
    let partial = ToolchainEnv::resolve_with_env(
        ToolchainMode::InstalledBundle {
            install_root: inst.clone(),
            cli_bin: None,
            auditor_bin: None,
        },
        |k| inst_env.get(k).cloned(),
    )
    .unwrap();
    assert!(!partial.has_ndjson_quorum_tools);
    assert_eq!(partial.cli, Some(fs::canonicalize(inst.join("bin/cli")).unwrap()));

    // lean_prefix checks stub failure vs canonicalized --print-prefix stdout.
    assert!(anneal_testkit::lean_prefix(&tmp.path().join("no_such_lean")).is_err());
    #[cfg(unix)]
    {
        // Write executable stubs via a child process to avoid ETXTBSY races
        // with concurrent tests spawning subprocesses in the same process.
        let write_stub = |path: &std::path::Path, body: &[u8]| {
            let mut child = std::process::Command::new("/bin/sh")
                .args(["-ceu", "cat > \"$1\" && chmod 0755 \"$1\"", "sh"])
                .arg(path)
                .stdin(std::process::Stdio::piped())
                .spawn()
                .unwrap();
            std::io::Write::write_all(child.stdin.as_mut().unwrap(), body).unwrap();
            assert!(child.wait().unwrap().success());
        };
        let p_dir = tmp.path().join("prefix_out");
        fs::create_dir_all(&p_dir).unwrap();
        let bad_stub = tmp.path().join("bad_lean");
        write_stub(&bad_stub, b"#!/bin/sh\necho bad >&2\nexit 7\n");
        let lp_err = anneal_testkit::lean_prefix(&bad_stub).unwrap_err();
        assert!(lp_err.contains("--print-prefix failed"), "{lp_err}");

        let ok_stub = tmp.path().join("ok_lean");
        let script = format!("#!/bin/sh\nprintf '%s\\n' '{}'\n", p_dir.display());
        write_stub(&ok_stub, script.as_bytes());
        let resolved_p = anneal_testkit::lean_prefix(&ok_stub).unwrap();
        assert_eq!(resolved_p, fs::canonicalize(&p_dir).unwrap());
    }

    // sha256_bytes matches NIST vectors and sha256_hex across block boundaries.
    assert_eq!(
        sha256_bytes(b""),
        [
            0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14, 0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f,
            0xb9, 0x24, 0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c, 0xa4, 0x95, 0x99, 0x1b,
            0x78, 0x52, 0xb8, 0x55,
        ]
    );
    for (len, expected_hex) in [
        (55usize, "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
        (56, "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"),
        (64, "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
        (65, "635361c48bb9eab14198e76ea8ab7f1a41685d6ad62aa9146d301d4f17eb0ae0"),
    ] {
        let data = vec![b'a'; len];
        assert_eq!(sha256_hex(&data), expected_hex, "len={len}");
    }
    for len in [0usize, 1, 55, 56, 63, 64, 65, 119, 120, 128, 129] {
        let data: Vec<u8> = (0..len).map(|i| (i as u8).wrapping_mul(31).wrapping_add(7)).collect();
        let bytes = sha256_bytes(&data);
        let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hex, sha256_hex(&data), "len={len}");
    }
}
