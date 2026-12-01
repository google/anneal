// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture confinement, response-file rejection, and binary Cargo shortcuts.

mod capture_ordering;
mod cargo_binaries;

use std::{ffi::OsStr, fs};

use serde_json::json;

use crate::helpers::{
    SCALAR_PROOF, SCALAR_SOURCE, SCALAR_SPEC, corpus_path, expect_failed, expect_verified,
    lean_source, new_workspace, run_verify_inv, run_verify_strs, stage_work_files,
    verify_invocation, with_host_cargo_env, write_json_file, write_scalar_baseline,
};

#[test]
fn rejects_external_file_inclusion_via_path_attribute() {
    let staged = stage_work_files(
        "anneal-path-escape-",
        &[
            ("outside/secret.rs", b"pub fn helper(x: usize) -> usize { x }\n"),
            ("lean/Spec.lean", SCALAR_SPEC.as_bytes()),
            ("lean/Proof.lean", SCALAR_PROOF.as_bytes()),
        ],
    );
    let work = staged.work_dir();
    let ext_file = work.join("outside/secret.rs");
    fs::create_dir_all(work.join("rust")).unwrap();
    fs::write(
        work.join("rust/lib.rs"),
        format!(
            "#[path = {:?}]\npub mod outside;\n\
             pub fn id(x: usize) -> usize {{ outside::helper(x) }}\n",
            ext_file.display().to_string()
        ),
    )
    .unwrap();

    let req = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": work.join("rust"),
            "crate_root": "lib.rs",
            "crate_name": "escape_test",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": work.join("lean"),
            "sources": [
                { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                { "module": "Proof", "path": "Proof.lean", "role": "proof" }
            ]
        }
    });
    let req_path = write_json_file(&work.join("req.json"), &req);
    let res = run_verify_strs(&staged, &["--request", req_path.to_str().unwrap()]);
    expect_failed(&res, 1, "unsupported", Some("capture"), "undeclared compiler read");
}

#[test]
fn declared_cfg_cannot_expand_compiler_response_files() {
    let staged = new_workspace("anneal-rsp-cfg-").stage().unwrap();
    let work = staged.work_dir();
    let base_req = write_scalar_baseline(work);
    fs::write(
        work.join("rust/lib.rs"),
        format!(
            "{SCALAR_SOURCE}\n#[cfg(not(injected))]\ncompile_error!(\"missing declared cfg\");\n"
        ),
    )
    .unwrap();

    // Existing response file would make compilation succeed if rustc treated
    // `--cfg=@file` as response-file expansion rather than a literal cfg value.
    let response = work.join("compiler-flags.rsp");
    fs::write(&response, b"dummy\n--cfg\ninjected\n").unwrap();
    for (name, path) in
        [("cfg-existing-response", response), ("cfg-missing-response", work.join("missing.rsp"))]
    {
        let mut req = base_req.clone();
        req["compilation"]["cfg"] = json!([format!("@{}", path.display())]);
        let req_path = write_json_file(&work.join(format!("{name}.json")), &req);
        let art = work.join(name);
        let res = run_verify_strs(
            &staged,
            &["--request", req_path.to_str().unwrap(), "--artifacts", art.to_str().unwrap()],
        );
        expect_failed(&res, 2, "compiler_failed", Some("capture"), "rustc rejected");
        let stderr = String::from_utf8_lossy(&res.process.stderr);
        assert!(stderr.contains("invalid `--cfg` argument"), "missing stderr diag: {stderr}");
        let diagnostic = fs::read_to_string(art.join("capture.stderr")).unwrap();
        assert!(diagnostic.contains("invalid `--cfg` argument"));
        assert!(!diagnostic.contains("failed to load argument file"));
        assert!(!art.join("capture/capture.json").exists());
    }

    // Normal cfg flags and quoted `@` strings preserve round-trip parity.
    let mut ok_req = base_req;
    let cfg = json!([r#"feature="@literal""#, "injected"]);
    ok_req["compilation"]["cfg"] = cfg.clone();
    let ok_path = write_json_file(&work.join("cfg-literal-values.json"), &ok_req);
    let ok_res = run_verify_strs(&staged, &["--request", ok_path.to_str().unwrap()]);
    let ok = expect_verified(&ok_res, "crate_verified", true);
    assert_eq!(ok.configuration["cfg"], cfg);
}

#[test]
fn rejects_undeclared_includes_binary_reads_and_direct_capture_escapes() {
    let staged = stage_work_files(
        "anneal-cap-confine-",
        &[
            ("outside/secret.rs", b"pub fn secret() -> usize { 1 }\n"),
            ("outside/secret.txt", b"secret-text"),
            ("outside/secret.bin", b"\x01\x02\x03"),
            ("outside/part.rs", b"pub fn part() -> usize { 2 }\n"),
            ("lean/Spec.lean", SCALAR_SPEC.as_bytes()),
            ("lean/Proof.lean", SCALAR_PROOF.as_bytes()),
        ],
    );
    let work = staged.work_dir();
    let rust = work.join("rust");
    fs::create_dir_all(rust.join("sub")).unwrap();
    fs::write(rust.join("sibling.rs"), b"pub fn sib() -> usize { 3 }\n").unwrap();
    fs::write(rust.join("sub/nested.rs"), b"pub fn nest() -> usize { 4 }\n").unwrap();

    // Verify rejects relative escapes and include* reading undeclared files.
    for (idx, body) in [
        "#[path = \"../outside/secret.rs\"] mod ext;\npub fn f() -> usize { ext::secret() }\n",
        "pub fn f() -> usize { include_str!(\"../outside/secret.txt\").len() }\n",
        "pub fn f() -> usize { include_bytes!(\"../outside/secret.bin\").len() }\n",
        "include!(\"../outside/part.rs\");\npub fn f() -> usize { part() }\n",
    ]
    .into_iter()
    .enumerate()
    {
        fs::write(rust.join("lib.rs"), body).unwrap();
        let req =
            crate::helpers::subcrate_request_json(&rust, "lib.rs", "confine", &work.join("lean"));
        let req_path = write_json_file(&work.join(format!("inc-{idx}.json")), &req);
        let art = work.join(format!("art-inc-{idx}"));
        let res = run_verify_strs(
            &staged,
            &["--request", req_path.to_str().unwrap(), "--artifacts", art.to_str().unwrap()],
        );
        expect_failed(&res, 1, "unsupported", Some("capture"), "undeclared compiler read");
        assert!(!art.join("capture/capture.json").exists());
    }

    // Direct capture enforces RecordingLoader checks inside source_root itself.
    let tools = crate::helpers::workspace_tools();
    let cap_bin = tools.capture.as_deref().expect("capture binary");
    let run_cap = |tag: &str, body: &str, extra: Option<&std::path::Path>| {
        fs::write(rust.join("lib.rs"), body).unwrap();
        let out_dir = work.join(format!("cap-out-{tag}"));
        let flags = [
            "capture",
            "--crate-name=direct_cap",
            "--edition=2024",
            "--target=x86_64-unknown-linux-gnu",
            "--scope=crate",
            "--source-root",
        ];
        let mut inv = anneal_testkit::Invocation::new(cap_bin, &flags)
            .arg(&rust)
            .arg("--crate-root")
            .arg(rust.join("lib.rs"))
            .arg("--sysroot")
            .arg(&tools.sysroot)
            .arg("--out-dir")
            .arg(&out_dir)
            .arg("--source-file")
            .arg(rust.join("lib.rs"))
            .env("LD_LIBRARY_PATH", tools.sysroot.join("lib"));
        if let Some(src) = extra {
            inv = inv.arg("--source-file").arg(src);
        }
        let raw = staged.exec(&inv).unwrap();
        let ok = matches!(raw.process.termination, anneal_testkit::Termination::Exited(s) if s.success());
        assert!(!ok, "{tag} unexpectedly succeeded");
        assert!(!out_dir.join("capture.json").exists(), "{tag} wrote capture.json");
        String::from_utf8_lossy(&raw.process.stdout).into_owned()
            + &String::from_utf8_lossy(&raw.process.stderr)
    };

    assert!(run_cap("mod", "mod sibling;", None).contains("not found for module `sibling`"));
    let undec = |tag: &str, body: &str, sub: &str| {
        let out = run_cap(tag, body, None);
        assert!(out.contains("undeclared compiler read") && out.contains(sub), "{tag}: {out}");
    };
    undec("sib", "#[path = \"sibling.rs\"] mod s;", "undeclared source filename");
    undec("dir", "#[path = \"sub/nested.rs\"] mod n;", "undeclared source directory");
    undec("bin", "const B: usize = include_bytes!(\"missing.bin\").len();", "");
    let snip = "const S: usize = include_str!(\"/rustc/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/../../outside/secret.txt\").len();";
    undec("snip", snip, "");
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let (l_out, l_in) = (rust.join("l_out.rs"), rust.join("l_in.rs"));
        symlink(work.join("outside/secret.rs"), &l_out).unwrap();
        symlink(rust.join("sibling.rs"), &l_in).unwrap();
        assert!(run_cap("sym-out", "", Some(&l_out)).contains("escapes --source-root"));
        let ei = run_cap("sym-in", "#[path = \"l_in.rs\"] mod l;", Some(&l_in));
        assert!(ei.contains("undeclared compiler read") && ei.contains("source filename"), "{ei}");
    }
}

#[test]
fn rejects_cfg_miri_malformed_cfg_bad_env_and_invalid_source_declarations() {
    let staged = new_workspace("anneal-cfg-src-guards-").stage().unwrap();
    let work = staged.work_dir();
    let base_req = write_scalar_baseline(work);
    fs::write(work.join("outside.rs"), b"pub fn out() -> usize { 1 }\n").unwrap();
    fs::write(work.join("rust/other.rs"), b"pub fn o() -> usize { 0 }\n").unwrap();
    let bad = |tag: &str, key: &str, val: serde_json::Value, code: i32, ph: &str, sub: &str| {
        let mut req = base_req.clone();
        req["compilation"][key] = val;
        let req_path = write_json_file(&work.join(format!("{tag}.json")), &req);
        let art = work.join(format!("art-{tag}"));
        let res = run_verify_strs(
            &staged,
            &["--request", req_path.to_str().unwrap(), "--artifacts", art.to_str().unwrap()],
        );
        let st = if code == 2 { "compiler_failed" } else { "unsupported" };
        expect_failed(&res, code, st, Some(ph), sub);
        if code == 2 {
            let stderr = String::from_utf8_lossy(&res.process.stderr);
            assert!(stderr.contains("invalid `--cfg` argument"), "{tag} missing stderr: {stderr}");
            let diag = fs::read_to_string(art.join("capture.stderr")).unwrap();
            assert!(diag.contains("invalid `--cfg` argument"), "{tag} missing diag: {diag}");
        }
        assert!(!art.join("capture/capture.json").exists(), "{tag} wrote capture.json");
    };
    let bad_s =
        |tag: &str, f: &[&str], ph: &str, s: &str| bad(tag, "source_files", json!(f), 1, ph, s);

    bad("miri-bare", "cfg", json!(["miri"]), 1, "capture", "cfg(miri) is forbidden");
    bad("miri-kv", "cfg", json!([r#"miri="1""#]), 1, "capture", "cfg(miri) is forbidden");
    bad("cfg-e", "cfg", json!([""]), 2, "capture", "rustc rejected");
    bad("cfg-sp", "cfg", json!(["a b"]), 2, "capture", "rustc rejected");
    bad("cfg-ex", "cfg", json!(["--extern=e"]), 2, "capture", "rustc rejected");
    bad("cfg-z", "cfg", json!(["-Zfoo"]), 2, "capture", "rustc rejected");
    bad("cfg-nl", "cfg", json!(["a\n--cfg=b"]), 2, "capture", "rustc rejected");
    bad_s("src-up", &["../outside.rs"], "inputs", "clean relative paths");
    bad_s("src-dup", &["lib.rs", "lib.rs"], "inputs", "duplicate source input");
    bad_s("src-root", &["other.rs"], "inputs", "crate_root is not a declared");
    bad_s("src-empty", &[], "request", "empty compilation request");
    bad("env-eq", "env", json!({"A=B": "C"}), 1, "request", "must not contain '='");
    bad("env-nul", "env", json!({"A": "x\0y"}), 1, "request", "must not contain NUL bytes");
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(work.join("outside.rs"), work.join("rust/sym.rs")).unwrap();
        bad_s("src-sym", &["lib.rs", "sym.rs"], "inputs", "declared regular file");
    }
}
