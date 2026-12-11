// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

fn bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
}

#[test]
fn response_files_separator_and_driver_flag_edges() {
    // Empty argv and short/long help/version avoid callback execution and
    // dynamic version literals remain forward-compatible.
    for (flag, prefix) in [
        (None, "Usage: anneal-rustc-capture"),
        (Some("-h"), "Usage: anneal-rustc-capture"),
        (Some("--help"), "Usage: anneal-rustc-capture"),
        (Some("-V"), "anneal-rustc-capture "),
        (Some("--version"), "anneal-rustc-capture "),
    ] {
        let mut cmd = bin();
        if let Some(arg) = flag {
            cmd.arg(arg);
        }
        let out = cmd.output().expect("run informational driver command");
        assert!(out.status.success(), "{flag:?}: {out:?}");
        assert!(stderr(&out).is_empty(), "{flag:?}: {out:?}");
        assert!(stdout(&out).contains(prefix), "{flag:?}: {out:?}");
        assert!(!stdout(&out).contains(CALLBACK), "{flag:?}: {out:?}");
    }

    // Multiple response files forward sysroot and compile options cleanly;
    // nested `@` entries inside a response file stay literal arguments.
    let session = Session::new("pub async fn ok() -> u8 { 7 }\n");
    let dir = session.directory.path();
    std::fs::write(
        dir.join("first.args"),
        format!("--sysroot\n{}\n--edition=2024\n--crate-type=lib\n", sysroot().display()),
    )
    .unwrap();
    std::fs::write(dir.join("second.args"), "input.rs\n--emit=metadata\n-o\nout.rmeta\n").unwrap();
    let multi_resp =
        bin().current_dir(dir).args(["@first.args", "@second.args"]).output().expect("run @args");
    assert_callback(&multi_resp);
    assert!(std::fs::metadata(dir.join("out.rmeta")).unwrap().len() > 0);

    // Non-UTF-8 response file and nested `@` inside a response file fail.
    std::fs::write(dir.join("bad_utf8.args"), [0xff, b'\n']).unwrap();
    std::fs::write(dir.join("nested.args"), "@first.args\n").unwrap();
    for (flag, needle) in
        [("@bad_utf8.args", "argument file"), ("@nested.args", "multiple input filenames")]
    {
        for json in [false, true] {
            let mut cmd = session.command();
            cmd.arg(flag);
            if json {
                cmd.arg("--error-format=json");
            }
            let out = cmd.output().expect("run bad response file");
            assert_failed(&out, needle);
            assert!(stdout(&out).is_empty(), "{out:?}");
        }
    }

    // `--` separator forwards compiler info queries without claiming callback.
    let v_fwd = bin().args(["--", "--version"]).output().expect("run -- --version");
    assert_failed(&v_fwd, "without reaching a clean analysis callback");
    assert!(stdout(&v_fwd).starts_with("rustc "), "{v_fwd:?}");

    let cname = bin()
        .current_dir(dir)
        .args(["--", "--print=crate-name", "--crate-name=custom_name", "input.rs", "--sysroot"])
        .arg(sysroot())
        .output()
        .expect("run --print=crate-name");
    assert_failed(&cname, "without reaching a clean analysis callback");
    assert_eq!(stdout(&cname).trim(), "custom_name");
    let dup_cname = session.command().arg("--crate-name=dup").output().unwrap();
    assert_failed(&dup_cname, "Option 'crate-name' given more than once");

    let cfg_out = session.command().arg("--print=cfg").output().expect("run --print=cfg");
    assert_failed(&cfg_out, "without reaching a clean analysis callback");
    assert!(stdout(&cfg_out).contains("target_arch="), "{cfg_out:?}");

    let spec = session
        .command()
        .args(["-Zunstable-options", "--print=target-spec-json", "--error-format=json"])
        .output()
        .expect("run --print=target-spec-json");
    assert_failed(&spec, "without reaching a clean analysis callback");
    json_diagnostics(&spec);
    let parsed: serde_json::Value = serde_json::from_str(&stdout(&spec)).expect("target spec JSON");
    assert_eq!(parsed["arch"], "x86_64");

    // `-- capture` escapes subcommand dispatch and routes to compiler session.
    let esc = bin()
        .current_dir(dir)
        .args(["--", "capture", "--sysroot"])
        .arg(sysroot())
        .output()
        .expect("run -- capture");
    assert_failed(&esc, "couldn't read");
    assert!(!stdout(&esc).contains("\"tool_failed\""), "{esc:?}");

    // `capture` subcommand dispatch + invalid `--edition` / `--crate-type`.
    let cap_help = bin().args(["capture", "--help"]).output().expect("capture --help");
    assert!(cap_help.status.success(), "{cap_help:?}");
    assert!(stdout(&cap_help).contains("anneal-rustc-capture capture"));
    let cap_bad = bin().arg("capture").output().expect("capture missing args");
    assert_eq!(cap_bad.status.code(), Some(2), "{cap_bad:?}");
    assert!(stdout(&cap_bad).contains("\"tool_failed\""), "{cap_bad:?}");

    let bad_ed = bin()
        .current_dir(dir)
        .args(["input.rs", "--edition=2099", "--error-format=json", "--sysroot"])
        .arg(sysroot())
        .output()
        .unwrap();
    assert_failed(&bad_ed, "argument for `--edition` must be one of");
    let bad_ct =
        session.command().args(["--crate-type=bogus", "--error-format=json"]).output().unwrap();
    assert_failed(&bad_ct, "unknown crate type");
}

#[test]
fn sysroot_discovery_fallback_and_validation_edges() {
    let session = Session::new("pub fn valid() {}\n");
    let dir = session.directory.path();

    // Nonexistent path, regular file, and empty dir as explicit `--sysroot`.
    let reg_file = dir.join("sysroot_file");
    std::fs::write(&reg_file, "not a dir\n").unwrap();
    let empty_dir = dir.join("empty_sysroot");
    std::fs::create_dir(&empty_dir).unwrap();
    let missing_dir = dir.join("missing_sysroot");

    for bad_sysroot in [&missing_dir, &reg_file, &empty_dir] {
        for json in [false, true] {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"));
            cmd.current_dir(dir).args([
                "input.rs",
                "--crate-type=lib",
                "--emit=metadata",
                "--color=never",
                "--sysroot",
            ]);
            cmd.arg(bad_sysroot);
            if json {
                cmd.arg("--error-format=json");
            }
            let out = cmd.output().expect("run with invalid explicit sysroot");
            assert_failed(&out, "can't find crate");
            assert!(!stderr(&out).contains("packaged Rust sysroot is missing"), "{out:?}");
            if json {
                json_diagnostics(&out);
            }
        }
    }

    // Env `SYSROOT` does not bypass packaged sysroot lookup, and
    // `--error-format=json` is preserved when it is missing.
    let env_only = bin()
        .current_dir(dir)
        .env("SYSROOT", sysroot())
        .args(["input.rs", "--crate-type=lib", "--error-format=json"])
        .output()
        .expect("run unbundled with SYSROOT env");
    assert_failed(&env_only, "packaged Rust sysroot is missing");
    json_diagnostics(&env_only);
}

#[test]
fn multi_emit_json_diagnostics_errors_and_ice_hook_edges() {
    // Multiple `--emit=` flags emit all requested artifacts + callback note.
    let session = Session::new("pub fn add1(x: u32) -> u32 { x.wrapping_add(1) }\n");
    let out_dir = session.directory.path().join("multi");
    std::fs::create_dir(&out_dir).unwrap();
    let multi = Command::new(env!("CARGO_BIN_EXE_anneal-rustc-capture-test-bin"))
        .current_dir(session.directory.path())
        .args([
            "input.rs",
            "--crate-name=multi_mod",
            "--edition=2024",
            "--crate-type=lib",
            "--emit=metadata,llvm-ir",
            "--color=never",
            "--error-format=json",
            "--out-dir",
        ])
        .arg(&out_dir)
        .arg("--sysroot")
        .arg(sysroot())
        .output()
        .expect("run multi-emit session");
    assert!(multi.status.success(), "{multi:?}");
    let notes = json_diagnostics(&multi);
    assert!(notes.iter().any(|d| d["level"] == "note" && d["message"] == CALLBACK), "{notes:?}");
    assert!(std::fs::metadata(out_dir.join("libmulti_mod.rmeta")).unwrap().len() > 0);
    assert!(std::fs::metadata(out_dir.join("multi_mod.ll")).unwrap().len() > 0);

    // Duplicate `--error-format` is refused before callback execution.
    let dup_fmt = session
        .command()
        .args(["--error-format=human", "--error-format=json"])
        .output()
        .expect("run duplicate error-format");
    assert_failed(&dup_fmt, "Option 'error-format' given more than once");

    // Macro expansion errors and unresolved imports fail without callback.
    let macro_src = "macro_rules! boom { () => { compile_error!(\"macro_boom\") }; } boom!();\n";
    for (src, needle) in
        [(macro_src, "macro_boom"), ("use missing_mod::Missing;\npub fn f() {}\n", "missing_mod")]
    {
        for json in [false, true] {
            let s = Session::new(src);
            let mut cmd = s.command();
            if json {
                cmd.arg("--error-format=json");
            }
            let out = cmd.output().expect("run failing compile");
            assert_failed(&out, needle);
            if json {
                json_diagnostics(&out);
            }
        }
    }

    // Warning + error together under JSON emits both and zero callback note.
    let mix = Session::new("pub fn w() { let unused_var = 1; }\npub fn f() -> u8 { \"bad\" }\n")
        .command()
        .arg("--error-format=json")
        .output()
        .expect("run warning+error");
    assert_failed(&mix, "E0308");
    let diags = json_diagnostics(&mix);
    assert!(diags.iter().any(|d| d["level"] == "warning"), "{diags:?}");
    assert!(diags.iter().any(|d| d["level"] == "error"), "{diags:?}");
    assert!(!diags.iter().any(|d| d["message"] == CALLBACK), "{diags:?}");

    // `-Ztreat-err-as-bug` with JSON hits the ICE hook without callback.
    let ice = Session::new("pub fn bad() -> u8 { \"nope\" }\n")
        .command()
        .args(["-Ztreat-err-as-bug=1", "--error-format=json"])
        .env("RUST_BACKTRACE", "0")
        .env("RUSTC_ICE", "0")
        .output()
        .expect("run ICE hook");
    assert_failed(&ice, "https://github.com/google/zerocopy/issues/new?template=anneal.yml");
    assert!(stderr(&ice).contains("query stack during panic"));
}
