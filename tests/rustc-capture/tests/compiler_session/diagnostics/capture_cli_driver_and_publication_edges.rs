// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

use serde_json::{Value, json};

use super::*;

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin")
}

fn run_cap(cwd: &Path, args: &[&str]) -> Output {
    let sys = sysroot();
    Command::new(bin())
        .current_dir(cwd)
        .arg("capture")
        .args(args)
        .arg("--sysroot")
        .arg(&sys)
        .output()
        .expect("run anneal-rustc-capture capture")
}

fn cap_json(out: &Output) -> (i32, Value) {
    let code = out.status.code().expect("exit status");
    let v: Value = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("bad JSON ({e}): out={} err={}", stdout(out), stderr(out)));
    (code, v)
}

fn cap_err(out: &Output, exp_code: i32, exp_status: &str, pat: &str) {
    let (code, v) = cap_json(out);
    assert_eq!((code, v["status"].as_str()), (exp_code, Some(exp_status)), "{v} {}", stderr(out));
    let diag = v["diagnostics"].as_array().expect("diagnostics array");
    assert!(diag.iter().any(|d| d.as_str().unwrap_or("").contains(pat)), "{v}");
}

fn no_staging(dir: &Path) -> bool {
    !fs::read_dir(dir)
        .unwrap()
        .any(|e| e.unwrap().file_name().to_string_lossy().starts_with(".anneal-capture-"))
}

#[test]
fn capture_cli_flag_parsers_and_exit_code_shape_edges() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();

    // `capture --help` and `capture --version` exit 0 with usage/version.
    for (flag, pat) in
        [("--help", "anneal-rustc-capture capture"), ("--version", "anneal-rustc-capture ")]
    {
        let out = Command::new(bin()).args(["capture", flag]).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        assert!(stdout(&out).contains(pat), "{}", stdout(&out));
    }

    // Clap parser rejections emit exit code 2 and `tool_failed` JSON.
    let tgt = "--target=x86_64-unknown-linux-gnu";
    let req = ["--crate-root=lib.rs", "--crate-name=d", tgt, "--out-dir=out"];
    let with_sf = [req[0], req[1], req[2], req[3], "--source-file=lib.rs"];
    for (ex, pat) in [
        (&[][..], "required arguments"),
        (&["--scope=crate", "--select=f"], "cannot be used with"),
        (&["--scope=crate", "--instantiate={\"path\":\"f\",\"args\":[]}"], "cannot be used with"),
        (&["--scope=bad"], "invalid value"),
        (&["--scope=crate", "--edition=2099"], "invalid value"),
        (&["--scope=crate", "--shard-max-bodies=0"], "value must be at least 1"),
        (&["--scope=crate", "--shard-max-bodies=abc"], "expected positive integer"),
        (&["--scope=crate", "--shard-max-ast-nodes=0"], "value must be at least 1"),
        (&["--scope=crate", "--allow-unstable-feature=1bad"], "invalid feature name"),
        (&["--scope=crate", "--allow-unstable-feature=Foo"], "invalid feature name"),
        (&["--scope=crate", "--allow-unstable-feature=doc_cfg", "--stdlib-crate=core"], "cannot"),
        (&["--instantiate=not-json"], "invalid --instantiate JSON"),
        (&["--scope=crate", "--env=NO_EQUALS"], "expected KEY=VALUE"),
        (&["--scope=crate", "--env==val"], "must not be empty"),
    ] {
        cap_err(&run_cap(d, &[&with_sf[..], ex].concat()), 2, "tool_failed", pat);
    }
    cap_err(
        &run_cap(d, &[&req[..], &["--scope=crate"]].concat()),
        2,
        "tool_failed",
        "--source-file",
    );

    // Semantic `run()` errors emit exit code 1 (`unsupported`/`tool_failed`).
    fs::write(d.join("lib.rs"), b"#![no_std]\npub fn f() {}\n").unwrap();
    let ok = ["--crate-root=lib.rs", "--crate-name=d", "--out-dir=out", "--source-file=lib.rs"];
    let (u, t) = ("unsupported", "tool_failed");
    let bad_t = ["--target=aarch64-unknown-linux-gnu", "--scope=crate"];
    let dup_e = [tgt, "--scope=crate", "--env=K=1", "--env=K=2"];
    let bad_ex = [tgt, "--select=f", "--exclude-trait=core::fmt::Debug"];
    let bad_tr = [tgt, "--scope=crate", "--exclude-trait=core::ops::Drop"];
    for (ex, st, pat) in [
        (&bad_t[..], u, "x86_64-unknown-linux-gnu"),
        (&dup_e, t, "duplicate --env binding for K"),
        (&bad_ex, u, "only with --scope crate"),
        (&bad_tr, u, "closed --exclude-trait allowlist"),
    ] {
        cap_err(&run_cap(d, &[&ok[..], ex].concat()), 1, st, pat);
    }
}

#[test]
fn capture_input_resolver_source_root_and_shard_plan_path_edges() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    fs::create_dir_all(d.join("root/src")).unwrap();
    fs::create_dir_all(d.join("outside")).unwrap();
    fs::write(d.join("root/src/lib.rs"), b"#![no_std]\npub fn f() {}\n").unwrap();
    fs::write(d.join("outside/ext.rs"), b"#![no_std]\npub fn g() {}\n").unwrap();
    fs::write(d.join("not_dir"), b"file").unwrap();

    let hdr = ["--crate-name=d", "--target=x86_64-unknown-linux-gnu", "--scope=crate"];
    let (r, sf, se) = (
        "--crate-root=root/src/lib.rs",
        "--source-file=root/src/lib.rs",
        "--source-file=outside/ext.rs",
    );
    let sr = "--source-root=root";
    let mut seq = 0usize;
    let mut run = |ex: &[&str]| -> Output {
        seq += 1;
        let out_arg = format!("--out-dir=out_{seq}");
        run_cap(d, &[&hdr[..], &[&out_arg], ex].concat())
    };

    // Missing paths, trailing `/` / `/.`, `--source-root`, and shard plan.
    let (u, t, esc) = ("unsupported", "tool_failed", "source input escapes --source-root");
    for (ex, st, pat) in [
        (&["--crate-root=missing.rs", sf][..], t, "No such file"),
        (&[r, "--source-file=missing.rs"], t, "No such file"),
        (&["--crate-root=root/src/lib.rs/", sf], t, "Not a directory"),
        (&["--crate-root=root/src/lib.rs/.", sf], t, "Not a directory"),
        (&[r, sf, "--source-root=not_dir"], u, "not a directory"),
        (&["--crate-root=root", sf, sr], u, "must be a file inside --source-root"),
        (&["--crate-root=outside/ext.rs", se, sr], u, esc),
        (&[r, sf, se, sr], u, esc),
        (&[r, se], u, "not a declared --source-file"),
        (&[r, sf, "--verify-shard-plan=no_plan.json"], t, "cannot resolve --verify-shard-plan"),
    ] {
        cap_err(&run(ex), 1, st, pat);
    }

    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("../../outside/ext.rs", d.join("root/src/link.rs")).unwrap();
        let (lr, ls) = ("--crate-root=root/src/link.rs", "--source-file=root/src/link.rs");
        cap_err(&run(&[lr, ls, sr]), 1, u, esc);
    }

    let mut cmd = Command::new(bin());
    cmd.current_dir(d).args(["capture", r, sf, "--out-dir=out_sys", "--sysroot=no_sys"]).args(hdr);
    cap_err(&cmd.output().unwrap(), 1, t, "No such file");
}

#[test]
fn publication_destination_guards_and_sharded_vs_unsharded_atomic_edges() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    fs::create_dir_all(d.join("root/src")).unwrap();
    fs::write(
        d.join("root/src/lib.rs"),
        "#![no_std]\npub fn alpha(x: u32) -> u32 { x.wrapping_add(1) }\n\
         pub fn beta(y: u32) -> u32 { y.wrapping_add(2) }\n",
    )
    .unwrap();

    // Existing dir, empty dir, regular file, symlinks, root `/` refused.
    let (ex_ne, ex_empty, ex_file) = (d.join("ex_ne"), d.join("ex_e"), d.join("ex_f"));
    fs::create_dir(&ex_ne).unwrap();
    fs::write(ex_ne.join("keep.txt"), b"keep").unwrap();
    fs::create_dir(&ex_empty).unwrap();
    fs::write(&ex_file, b"keep-file").unwrap();

    let no_sr = [
        "--crate-root=root/src/lib.rs",
        "--crate-name=pub_demo",
        "--target=x86_64-unknown-linux-gnu",
        "--source-file=root/src/lib.rs",
    ];
    let with_sr = [no_sr[0], no_sr[1], no_sr[2], no_sr[3], "--source-root=root"];
    let crate_sr = [with_sr[0], with_sr[1], with_sr[2], with_sr[3], with_sr[4], "--scope=crate"];
    for existing in ["ex_ne", "ex_e", "ex_f"] {
        let out_arg = format!("--out-dir={existing}");
        let out = run_cap(d, &[&crate_sr[..], &[&out_arg]].concat());
        cap_err(&out, 1, "tool_failed", "capture requires a new output directory");
    }
    assert_eq!(fs::read(ex_ne.join("keep.txt")).unwrap(), b"keep");
    assert_eq!(fs::read(&ex_file).unwrap(), b"keep-file");

    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("missing_dest", d.join("sym_dang")).unwrap();
        std::os::unix::fs::symlink(&ex_empty, d.join("sym_dir")).unwrap();
        for link in ["sym_dang", "sym_dir"] {
            let out_arg = format!("--out-dir={link}");
            let out = run_cap(d, &[&crate_sr[..], &[&out_arg]].concat());
            cap_err(&out, 1, "tool_failed", "capture requires a new output directory");
        }
    }
    cap_err(
        &run_cap(d, &[&crate_sr[..], &["--out-dir=/"]].concat()),
        1,
        "tool_failed",
        "final name",
    );

    // Unsharded (no `--source-root`): canonical path, zero staging left.
    let un_a = [
        no_sr[0],
        no_sr[1],
        no_sr[2],
        no_sr[3],
        "--scope=crate",
        "--shard-min-bodies=10",
        "--out-dir=out_u",
    ];
    let (uc, uv) = cap_json(&run_cap(d, &un_a));
    assert_eq!(
        (uc, uv["status"].as_str(), uv["selected_count"].as_u64()),
        (0, Some("captured"), Some(2)),
        "{uv}"
    );
    assert!(uv.get("shard_count").is_none() && uv.get("capture_shards").is_none(), "{uv}");
    let cap_u: Value =
        serde_json::from_slice(&fs::read(d.join("out_u/capture.json")).unwrap()).unwrap();
    let cr_u = cap_u["configuration"]["crate_root"].as_str().unwrap();
    assert!(Path::new(cr_u).is_absolute() && cr_u.ends_with("root/src/lib.rs"), "{cr_u}");
    assert!(
        d.join("out_u/Captured.lean").is_file() && !d.join("out_u/capture_shards.json").exists()
    );
    assert!(no_staging(d));

    // Sharded (with `--source-root`): relative path, 2 shards, plan checks.
    let sel = [
        "--select=alpha",
        "--select=beta",
        "--shard-min-bodies=1",
        "--shard-max-bodies=1",
        "--shard-max-ast-nodes=50",
    ];
    let (sc, sv) = cap_json(&run_cap(d, &[&with_sr[..], &sel, &["--out-dir=out_s"]].concat()));
    assert_eq!(
        (sc, sv["status"].as_str(), sv["shard_count"].as_u64()),
        (0, Some("captured"), Some(2)),
        "{sv}"
    );
    let cap_s: Value =
        serde_json::from_slice(&fs::read(d.join("out_s/capture.json")).unwrap()).unwrap();
    assert_eq!(cap_s["configuration"]["crate_root"].as_str(), Some("src/lib.rs"), "{cap_s}");
    assert!(
        d.join("out_s/Captured/Shard_000.lean").is_file()
            && d.join("out_s/Captured/Shard_001.lean").is_file()
    );

    let mut cm: Value =
        serde_json::from_slice(&fs::read(d.join("out_s/capture_shards.json")).unwrap()).unwrap();
    for entry in cm["shards"].as_array_mut().unwrap() {
        for k in ["capture_sha256", "ast_nodes", "scc_ids"] {
            entry.as_object_mut().unwrap().remove(k);
        }
    }
    let mut plan = json!({
        "schema_version": 1, "sharded": true, "scope": "unit",
        "shard_min_bodies": 1, "shard_max_bodies": 1, "shard_max_ast_nodes": 50,
        "total_bodies": cm["total_bodies"], "total_shards": cm["total_shards"],
        "id_tree_sha256": cm["id_tree_sha256"], "shards": cm["shards"]
    });
    fs::write(d.join("ok_plan.json"), plan.to_string()).unwrap();
    let ok_p = run_cap(
        d,
        &[&with_sr[..], &sel, &["--verify-shard-plan=ok_plan.json", "--out-dir=out_s2"]].concat(),
    );
    assert_eq!(cap_json(&ok_p).0, 0);

    plan["total_bodies"] = json!(99);
    fs::write(d.join("bad_plan.json"), plan.to_string()).unwrap();
    let bad_p = run_cap(
        d,
        &[&with_sr[..], &sel, &["--verify-shard-plan=bad_plan.json", "--out-dir=out_bad"]].concat(),
    );
    cap_err(&bad_p, 1, "tool_failed", "drifted");
    assert!(!d.join("out_bad").exists());
}

#[test]
fn driver_and_capture_fail_closed_and_cli_routing_edges() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();

    // Empty args exit 0 with usage and no callback evidence.
    let no_args = Command::new(bin()).output().unwrap();
    assert!(no_args.status.success() && stdout(&no_args).contains("Usage: anneal-rustc-capture"));
    assert!(!stdout(&no_args).contains(CALLBACK));

    // `--` escapes `capture` filename to raw compiler driver mode.
    fs::write(d.join("capture"), b"pub fn escaped() -> u8 { 7 }\n").unwrap();
    let drv_a = [
        "--",
        "capture",
        "--crate-name=esc",
        "--edition=2024",
        "--crate-type=lib",
        "--emit=metadata",
        "-o",
        "esc.rmeta",
    ];
    assert_callback(
        &Command::new(bin())
            .current_dir(d)
            .args(drv_a)
            .arg("--sysroot")
            .arg(sysroot())
            .output()
            .unwrap(),
    );

    // Compiler error during `capture` fails closed and leaves no output.
    fs::write(d.join("bad.rs"), b"#![no_std]\npub fn broken() -> u8 { \"no\" }\n").unwrap();
    let bad_a = [
        "--crate-root=bad.rs",
        "--crate-name=bad",
        "--target=x86_64-unknown-linux-gnu",
        "--scope=crate",
        "--source-file=bad.rs",
        "--out-dir=out_err",
    ];
    let bad_cap = run_cap(d, &bad_a);
    cap_err(&bad_cap, 1, "compiler_failed", "rustc rejected the compilation");
    assert!(stderr(&bad_cap).contains("E0308"), "{}", stderr(&bad_cap));
    assert!(!d.join("out_err").exists() && no_staging(d));

    // Bin crate, panic=abort, overflow-checks, edition=2018, and `--env` flow.
    fs::write(
        d.join("main.rs"),
        "#![no_std]\n#![no_main]\n\
         #[panic_handler] fn ph(_: &core::panic::PanicInfo) -> ! { loop {} }\n\
         pub fn entry() { let _ = env!(\"MY_ENV\"); }\n",
    )
    .unwrap();
    let bin_a = [
        "--crate-root=main.rs",
        "--crate-name=b",
        "--crate-type=bin",
        "--panic=abort",
        "--overflow-checks",
        "--edition=2018",
        "--target=x86_64-unknown-linux-gnu",
        "--select=entry",
        "--source-file=main.rs",
        "--env=MY_ENV=v",
        "--out-dir=out_bin",
    ];
    let bin_out = run_cap(d, &bin_a);
    let (bc, bv) = cap_json(&bin_out);
    assert_eq!((bc, bv["status"].as_str()), (0, Some("captured")), "{bv} {}", stderr(&bin_out));
    let cap_bin: Value =
        serde_json::from_slice(&fs::read(d.join("out_bin/capture.json")).unwrap()).unwrap();
    assert_eq!(cap_bin["configuration"]["crate_type"].as_str(), Some("bin"), "{cap_bin}");
}
