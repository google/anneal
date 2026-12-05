// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, path::Path};

use cargo_anneal::check_bundled_model_audit;
use serde_json::{Value, json};

use super::*;

fn base_audit() -> Value {
    json!({
        "replay": true,
        "exactType": true,
        "subjectClosure": [{"module": "Spec"}],
        "specificationClosure": [{"module": "Spec"}],
        "modelClosure": [{"module": "Trusted"}],
        "sorryDeclarations": [],
        "axioms": ["Classical.choice", "Quot.sound", "propext"],
        "graph": {"Trusted": [{"module": "Init.Core"}, {"module": "Trusted"}]}
    })
}

fn missing_tools(dir: &Path) -> [String; 6] {
    let p = |n| dir.join(n).display().to_string();
    ["--capture".into(), p("c"), "--sysroot".into(), p("s"), "--lean".into(), p("l")]
}

fn run_json(cwd: &Path, tools: &[String; 6], extra: &[&str]) -> (i32, Value) {
    let out = command(Route::Direct, cwd)
        .args(["verify", "--format=json"])
        .args(tools)
        .args(extra)
        .output()
        .unwrap();
    let rec = serde_json::from_slice(&out.stdout)
        .unwrap_or_else(|e| panic!("bad JSON ({e}): out={:?}", out.stdout));
    (out.status.code().unwrap(), rec)
}

#[test]
fn check_bundled_model_audit_tiers_closures_and_fail_closed_edges() {
    assert_eq!(check_bundled_model_audit(&base_audit()), Ok(Vec::<&str>::new()));
    let mut multi = base_audit();
    multi["modelClosure"] = json!([
        {"module": "Init.Core"},
        {"module": "Trusted.MirSemantics"},
        {"module": "Trusted.MirAst"},
        {"module": "Trusted.Framework"}
    ]);
    assert_eq!(
        check_bundled_model_audit(&multi),
        Ok(vec!["mir_ast", "mir_semantics", "refinement"])
    );

    let chk = |doc: &Value, want: &str| {
        let err = check_bundled_model_audit(doc).unwrap_err();
        assert!(err.starts_with("tool_failed/audit: ") && err.contains(want), "{err}");
    };
    let s_ne = "unexpected non-empty audit.sorryDeclarations without";
    let s_ax = "unexpected sorryAx in audit.axioms without";
    let rep = "audit metadata must certify replay == true and exactType == true";
    let ax_u = "Lean.ofReduceBool outside closed allowlist in audit.axioms";
    for (k, v, want) in [
        ("graph", json!([]), "missing or malformed audit.graph metadata"),
        ("graph", json!({}), "missing audit.graph edges for model module Trusted"),
        ("modelClosure", json!([{"x": "Trusted"}]), "malformed entry in audit.modelClosure"),
        ("replay", json!(false), rep),
        ("exactType", json!("true"), rep),
        ("specificationClosure", json!([]), "unexpected empty audit.specificationClosure metadata"),
        ("modelClosure", json!([]), "unexpected empty audit.modelClosure metadata"),
        ("sorryDeclarations", json!([1]), "malformed audit.sorryDeclarations metadata"),
        ("sorryDeclarations", json!(["Demo.t"]), s_ne),
        ("axioms", json!([7]), "malformed audit.axioms metadata"),
        ("axioms", json!(["Lean.ofReduceBool"]), ax_u),
        ("axioms", json!(["sorryAx"]), s_ax),
    ] {
        let mut d = base_audit();
        d[k] = v;
        chk(&d, want);
    }
    for (k, want) in [
        ("modelClosure", "missing audit.modelClosure metadata"),
        ("subjectClosure", "missing audit.subjectClosure metadata"),
        ("sorryDeclarations", "missing audit.sorryDeclarations metadata"),
        ("axioms", "missing audit.axioms metadata"),
    ] {
        let mut d = base_audit();
        d.as_object_mut().unwrap().remove(k);
        chk(&d, want);
    }
    let mut d = base_audit();
    d["graph"]["Trusted"] = json!([{"k": 1}]);
    chk(&d, "malformed audit.graph edge for Trusted");
    d["graph"]["Trusted"] = json!([{"module": "Trusted.MirAst"}]);
    chk(&d, "vetted model module Trusted cannot import candidate:mir_ast module Trusted.MirAst");
}

#[test]
fn verify_cli_parsers_module_decl_env_instantiate_and_exclude_trait() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    fs::write(d.join("lib.rs"), b"pub fn id() {}\n").unwrap();
    fs::write(d.join("Spec.lean"), b"-- s\n").unwrap();
    fs::write(d.join("Proof.lean"), b"-- p\n").unwrap();
    let tools = missing_tools(d);

    let chk2 = |args: &[&str], want: &str| {
        let out = command(Route::Direct, d).arg("verify").args(&tools).args(args).output().unwrap();
        assert_result(&out, 2, "", want);
        assert!(out.stdout.is_empty(), "{args:?}");
    };
    let rs = [
        "rustc",
        "lib.rs",
        "--crate-name=demo",
        "--spec-file=Spec=Spec.lean",
        "--proof-file=Proof=Proof.lean",
    ];
    let run_rs = |ex: &[&str], want: &str| chk2(&[&rs[..3], ex].concat(), want);

    // Excluded traits, module file pairs, and declaration specs.
    let tmsg = concat!(
        "not in the closed --exclude-trait allowlist ",
        "(allowed: core::error::Error, core::fmt::Debug, core::fmt::Display)"
    );
    for bad in ["core::fmt::debug", " core::fmt::Debug", "core::error::Error "] {
        chk2(&["--manifest-path=C", "--proof-dir=p", "--exclude-trait", bad], tmsg);
    }
    for good in ["core::error::Error", "core::fmt::Display"] {
        chk2(
            &[&["--exclude-trait", good], &rs[..]].concat(),
            "cannot be used with the `rustc` subcommand",
        );
    }
    for (bad, want) in [
        ("NoEq", "expected <MOD>=<PATH>"),
        ("=Spec.lean", "invalid Lean module identifier: \"\""),
        ("Spec=", "missing file path for module Spec"),
        ("7Bad=Spec.lean", "invalid Lean module identifier: \"7Bad\""),
        ("A..B=Spec.lean", "invalid Lean module identifier: \"A..B\""),
    ] {
        run_rs(&["--spec-file", bad, "--proof-file=Proof=Proof.lean"], want);
    }
    for (decl, want) in [
        ("A:B:C", "expected [MODULE:]DECL"),
        (":Decl", "expected [MODULE:]DECL"),
        ("Mod:", "expected [MODULE:]DECL"),
        ("7Bad:Decl", "invalid Lean module identifier: \"7Bad\""),
        ("Mod:7Bad", "invalid Lean declaration identifier: \"7Bad\""),
        ("Unqualified", "expected a qualified Lean declaration name"),
        ("A..B", "expected a qualified Lean declaration name"),
    ] {
        for flag in ["--spec-decl", "--theorem"] {
            chk2(&[&rs[..], &[flag, decl]].concat(), want);
        }
    }
    #[cfg(unix)]
    {
        use std::{ffi::OsStr, os::unix::ffi::OsStrExt};
        let mut c = command(Route::Direct, d);
        c.arg("verify").args(&tools).args(&rs[..3]);
        c.arg("--spec-file")
            .arg(OsStr::from_bytes(b"\xff=Spec.lean"))
            .arg("--proof-file=Proof=Proof.lean");
        assert_result(&c.output().unwrap(), 2, "", "Lean module name must be UTF-8");
    }

    // Bounds, `--instantiate`, `--env`, and `VerifyArgs::validate`.
    for (flag, want) in [
        ("--max-inspector-output-bytes=0", "must be at least 1"),
        ("--max-inspector-output-bytes=1073741825", "exceeds hard ceiling"),
        ("--max-inspector-output-bytes=18446744073709551616", "expected a positive integer"),
        ("--max-inspector-output-bytes=abc", "expected a positive integer"),
        ("--max-inspector-output-bytes=-1", "expected a positive integer"),
    ] {
        chk2(&[flag, "--request=r"], want);
    }
    for inst in [
        "not-json",
        r#"{"path":"f"}"#,
        r#"{"path":"f","args":[],"extra":1}"#,
        r#"{"path":"f","args":123}"#,
    ] {
        chk2(
            &["--manifest-path=C", "--proof-dir=p", "--instantiate", inst],
            "invalid `--instantiate`",
        );
    }
    for (args, want) in [
        (&[][..], "specify one of `--request <JSON>`"),
        (&["--manifest-path=C"], "--proof-dir"),
        (&["--export-lean-lib", "--request=r"], "`--export-lean-lib` requires `--artifacts <DIR>`"),
        (
            &["--overwrite-artifacts", "--request=r"],
            "`--overwrite-artifacts` requires `--artifacts <DIR>`",
        ),
    ] {
        chk2(args, want);
    }
    chk2(
        &[&["--fast-check"], &rs[..], &["--export-lean-lib"]].concat(),
        "`--fast-check` cannot be used with `--export-lean-lib`",
    );
    chk2(
        &[&["--fast-check"], &rs[..], &["--overwrite-artifacts"]].concat(),
        "`--fast-check` cannot be used with `--overwrite-artifacts`",
    );
    let out_pc = command(Route::Direct, d)
        .args(["verify", "--capture=cap", "--lean=lean", "--request=r"])
        .output()
        .unwrap();
    assert_result(&out_pc, 2, "", "--sysroot");
    chk2(&[&rs[..], &["--env=NO_EQ"]].concat(), "expected KEY=VALUE environment binding");
    chk2(&[&rs[..], &["--env==VAL"]].concat(), "environment variable name must not be empty");
    chk2(&[&["--manifest-path=C"], &rs[..]].concat(), "cannot be used with the `rustc` subcommand");

    // Valid `=` in `--env`/`--spec-file`, boundary bytes, and `--instantiate`.
    fs::create_dir_all(d.join("a")).unwrap();
    fs::write(d.join("a/b=c.lean"), b"-- s\n").unwrap();
    let ok_args = [
        &["--max-inspector-output-bytes=1"][..],
        &rs[..3],
        &["--env=A=B=C", "--spec-file=Spec=a/b=c.lean", rs[4], "--spec-decl=Spec:Spec.specs"],
        &["--theorem=Proof.theorems"],
    ]
    .concat();
    let (ok_c, ok_r) = run_json(d, &tools, &ok_args);
    assert_eq!((ok_c, ok_r["phase"].as_str()), (2, Some("capture-tool")));

    let req = d.join("req.json");
    let r_s = req.to_str().unwrap();
    let inst = r#"{"path":"f","args":["u8"]}"#;
    let inst_args = ["--instantiate", inst, "--manifest-path=C", "--proof-dir=p"];
    assert_eq!(run_json(d, &tools, &inst_args).1["phase"], "cargo");
    for (env_j, want) in [
        (r#"{"A=B":"C"}"#, "environment variable name must not contain '=': \"A=B\""),
        (r#"{"":"V"}"#, "environment variable name must not be empty"),
        (r#"{"A\u0000B":"C"}"#, "environment binding must not contain NUL bytes"),
        (r#"{"A":"B\u0000C"}"#, "environment binding must not contain NUL bytes"),
    ] {
        let comp = concat!(
            r#"{"source_root":".","crate_root":"lib.rs","crate_name":"demo","#,
            r#""source_files":["lib.rs"],"env":"#
        );
        let tail_req = r#"},"scope":{"kind":"crate"},"proof":{"source_root":".","sources":[]}}"#;
        fs::write(&req, format!(r#"{{"schema_version":1,"compilation":{comp}{env_j}{tail_req}"#))
            .unwrap();
        let (c, r) = run_json(d, &tools, &["--request", r_s]);
        assert_eq!(
            (c, r["status"].as_str(), r["phase"].as_str()),
            (1, Some("unsupported"), Some("request"))
        );
        assert!(r["detail"].as_str().unwrap().contains(want), "{r}");
    }
}

#[test]
fn cargo_compiler_and_toolchain_override_policy_edges() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let (host_top, lca) = (d.join("host_top"), d.join("host_top/repo"));
    let member = lca.join("member");
    fs::create_dir_all(member.join("src")).unwrap();
    fs::create_dir_all(member.join("proof")).unwrap();
    fs::write(lca.join("Cargo.toml"), "[workspace]\nmembers=[\"member\"]\nresolver=\"2\"\n")
        .unwrap();
    let m_toml = member.join("Cargo.toml");
    fs::write(&m_toml, "[package]\nname=\"m\"\nversion=\"0.1.0\"\nedition=\"2024\"\n").unwrap();
    fs::write(member.join("src/lib.rs"), b"pub fn id() {}\n").unwrap();
    let (m_s, p_s, tools) = (
        m_toml.to_str().unwrap(),
        member.join("proof").to_str().unwrap().to_owned(),
        missing_tools(d),
    );

    let chk_m = |tmp: &Path, ch: Option<&Path>, st: &str, ph: &str, pat: &str| {
        let mut cmd = command(Route::Direct, d);
        cmd.env("TMPDIR", tmp);
        if let Some(ch_p) = ch {
            cmd.env("CARGO_HOME", ch_p);
        }
        let out = cmd
            .args(["verify", "--format=json", "--manifest-path", m_s, "--proof-dir", &p_s])
            .args(&tools)
            .output()
            .unwrap();
        let rec: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!((rec["status"].as_str(), rec["phase"].as_str()), (Some(st), Some(ph)), "{rec}");
        assert!(rec["detail"].as_str().unwrap().contains(pat), "{rec}");
    };

    // Regular `.cargo`, symlink `.cargo`, and `.cargo/config` fail closed.
    fs::write(member.join(".cargo"), b"file").unwrap();
    chk_m(d, None, "unsupported", "cargo", ".cargo: not a regular directory");
    fs::remove_file(member.join(".cargo")).unwrap();
    #[cfg(unix)]
    {
        let real_cfg = d.join("real_cfg");
        fs::create_dir_all(&real_cfg).unwrap();
        std::os::unix::fs::symlink(&real_cfg, member.join(".cargo")).unwrap();
        chk_m(d, None, "unsupported", "cargo", ".cargo: not a regular directory");
        fs::remove_file(member.join(".cargo")).unwrap();
    }
    fs::create_dir(member.join(".cargo")).unwrap();
    fs::write(member.join(".cargo/config"), "[source.crates-io]\nreplace-with=\"v\"\n").unwrap();
    chk_m(d, None, "unsupported", "cargo", ".cargo/config:");
    fs::remove_dir_all(member.join(".cargo")).unwrap();

    // Workspace root uses `InWorkspace`; ancestors above use `AmbientHost`.
    fs::create_dir(lca.join(".cargo")).unwrap();
    fs::write(lca.join(".cargo/config.toml"), "[source.crates-io]\nreplace-with=\"v\"\n").unwrap();
    chk_m(d, None, "unsupported", "cargo", ".cargo/config.toml:");
    fs::remove_dir_all(lca.join(".cargo")).unwrap();
    fs::create_dir(host_top.join(".cargo")).unwrap();
    fs::write(host_top.join(".cargo/config.toml"), "[source.crates-io]\nreplace-with=\"v\"\n")
        .unwrap();
    chk_m(d, None, "tool_failed", "capture-tool", "cannot inspect");
    fs::write(host_top.join(".cargo/config.toml"), "[build]\njobs=1\n").unwrap();
    chk_m(d, None, "unsupported", "cargo", ".cargo/config.toml:");
    fs::remove_dir_all(host_top.join(".cargo")).unwrap();

    // Probe-CWD `rust-toolchain.toml` ancestor and regular-file `CARGO_HOME`.
    let (tc_par, tc_sub) = (d.join("tc_par"), d.join("tc_par/tmp"));
    fs::create_dir_all(&tc_sub).unwrap();
    fs::write(tc_par.join("rust-toolchain.toml"), "[toolchain]\nchannel=\"nightly\"\n").unwrap();
    chk_m(
        &tc_sub,
        None,
        "unsupported",
        "cargo",
        "rust-toolchain.toml: present in cargo metadata probe directory ancestor",
    );

    let ch_file = d.join("cargo-home-file");
    fs::write(&ch_file, b"x").unwrap();
    chk_m(d, Some(&ch_file), "unsupported", "cargo", "CARGO_HOME: not a regular directory");

    // Protected `--receipt-out` targets including `lean-toolchain`.
    for name in ["lean-toolchain", "rust-toolchain", "rust-toolchain.toml", "Cargo.lock"] {
        let tgt = d.join(name);
        fs::write(&tgt, b"keep\n").unwrap();
        let (c, rec) =
            run_json(d, &tools, &["--receipt-out", tgt.to_str().unwrap(), "--request=r.json"]);
        assert_eq!((c, rec["phase"].as_str()), (2, Some("receipt-out")), "{rec}");
        assert!(rec["detail"].as_str().unwrap().contains("toolchain manifest"));
        assert_eq!(fs::read(&tgt).unwrap(), b"keep\n");
    }
}

#[cfg(unix)]
#[test]
fn sibling_capture_hermeticity_with_staged_dummy_capture() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let bin_dir = d.join("bin");
    fs::create_dir(&bin_dir).unwrap();
    let real_bin = Path::new(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"));
    let staged_cli = bin_dir.join("cargo-anneal");
    // Stage executables in a child shell so sibling test forks never inherit
    // write fds and hit `ETXTBSY`.
    let stage = std::process::Command::new("/bin/sh")
        .arg("-ceu")
        .arg(
            "ln \"$1\" \"$2/cargo-anneal\" 2>/dev/null || cp \"$1\" \"$2/cargo-anneal\"\n\
             printf '#!/bin/sh\\nexit 99\\n' > \"$2/anneal-rustc-capture\"\n\
             chmod 0755 \"$2/anneal-rustc-capture\"",
        )
        .arg("sh")
        .arg(real_bin)
        .arg(&bin_dir)
        .output()
        .unwrap();
    assert!(stage.status.success(), "{stage:?}");

    fs::write(d.join("lib.rs"), b"pub fn id() {}\n").unwrap();
    fs::write(d.join("Spec.lean"), b"-- s\n").unwrap();
    fs::write(d.join("Proof.lean"), b"-- p\n").unwrap();
    let tools = missing_tools(d);
    let mut cmd = std::process::Command::new(&staged_cli);
    cmd.current_dir(d)
        .env("CARGO_HOME", d.join("ch"))
        .args(["verify", "--format=json"])
        .args(&tools);
    cmd.args(["rustc", "lib.rs", "--crate-name=demo"]);
    cmd.args(["--spec-file=Spec=Spec.lean", "--proof-file=Proof=Proof.lean"]);
    let out = cmd.output().unwrap();
    let rec: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!((out.status.code(), rec["phase"].as_str()), (Some(2), Some("capture-tool")));
}
