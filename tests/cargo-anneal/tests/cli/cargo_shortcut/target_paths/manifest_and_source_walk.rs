// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Tests Cargo shortcut dependency, feature, walkdir, LCA, and target errors.

use std::fs;

use serde_json::json;

use super::{super::run_cargo_shortcut_probe, *};

fn expect_compiler_failed(proj: &Path, pkg: &Path, tag: &str) {
    let (out, rec) = run_cargo_shortcut_probe(proj, pkg, &proj.join(tag), &[]);
    assert_result(&out, 2, "", "");
    assert_eq!(
        (rec["status"].as_str(), rec["phase"].as_str()),
        (Some("compiler_failed"), Some("cargo")),
        "{rec}"
    );
}

#[test]
fn renamed_optional_deps_dev_deps_and_cli_feature_edges() {
    let proj = tempfile::tempdir().unwrap();
    let root = proj.path();
    let _dep = mk(root, "dep", "[features]\nstd = []\n", &[("src/lib.rs", "")]);

    let dev_pkg = mk(
        root,
        "dev_only",
        "[dev-dependencies]\ndep = { path = \"../dep\" }\n",
        &[("src/lib.rs", "")],
    );
    let dev_req = req(root, &dev_pkg, "ev-dev", &[]);
    assert_eq!(dev_req["compilation"]["crate_name"], "dev_only");

    let opt_toml = concat!(
        "[dependencies]\n",
        "alias = { package = \"dep\", path = \"../dep\", optional = true }\n",
        "[features]\ndefault = [\"weak\"]\nweak = [\"alias?/std\"]\n",
        "use_alias = [\"dep:alias\"]\nslash_alias = [\"alias/std\"]\n",
        "a = [\"b\"]\nb = []\nc = []\n",
    );
    let opt = mk(root, "opt_renamed", opt_toml, &[("src/lib.rs", "")]);

    // Default enables `default -> weak`; `--features c` keeps `default`.
    let def_req = req(root, &opt, "ev-def", &[]);
    assert_eq!(def_req["compilation"]["cfg"], json!(["feature=\"default\"", "feature=\"weak\""]));
    let both_req = req(root, &opt, "ev-both", &["--features", "c"]);
    assert_eq!(
        both_req["compilation"]["cfg"],
        json!(["feature=\"c\"", "feature=\"default\"", "feature=\"weak\""])
    );

    // Repeated `--features` with empty comma segments and whitespace resolves.
    let rep_req = req(
        root,
        &opt,
        "ev-rep",
        &["--no-default-features", "--features", "a,,  b", "--features", "c"],
    );
    assert_eq!(
        rep_req["compilation"]["cfg"],
        json!(["feature=\"a\"", "feature=\"b\"", "feature=\"c\""])
    );

    bad(
        root,
        &opt,
        "ev-use",
        &["--no-default-features", "--features", "use_alias"],
        "activates dependency `alias`",
    );
    bad(
        root,
        &opt,
        "ev-slash",
        &["--no-default-features", "--features", "dep/std"],
        "cannot activate dependency feature",
    );
    bad(
        root,
        &opt,
        "ev-feat-slash",
        &["--no-default-features", "--features", "slash_alias"],
        "activates dependency",
    );
    bad(
        root,
        &opt,
        "ev-cli-dep",
        &["--no-default-features", "--features", "dep:alias"],
        "cannot activate dependency feature",
    );
    bad(root, &opt, "ev-all", &["--all-features"], "activates dependency");

    let build_opt = mk(
        root,
        "opt_build",
        "[build-dependencies]\nbdep = { path = \"../dep\", optional = true }\n\
         [features]\nweak_b = [\"bdep?/std\"]\n",
        &[("src/lib.rs", "")],
    );
    let bld_req = req(root, &build_opt, "ev-bld-weak", &["--features", "weak_b"]);
    assert_eq!(bld_req["compilation"]["cfg"], json!(["feature=\"weak_b\""]));
    bad(root, &build_opt, "ev-bld-all", &["--all-features"], "activates dependency");

    let build_req = mk(
        root,
        "req_build",
        "[build-dependencies]\ndep = { path = \"../dep\" }\n",
        &[("src/lib.rs", "")],
    );
    bad(root, &build_req, "ev-bld-req", &[], "dependency-free");

    let multi_req = mk(
        root,
        "multi_req",
        "[features]\na = []\nb = []\n\
         [[bin]]\nname = \"b\"\npath = \"src/main.rs\"\nrequired-features = [\"a\", \"b\"]\n",
        &[("src/main.rs", "fn main() {}\n")],
    );
    bad(root, &multi_req, "ev-mreq", &["--features", "a"], "requires Cargo feature `b`");
}

#[test]
fn source_walk_filters_dot_non_rs_depth_and_symlinks_and_builds_scope() {
    let proj = tempfile::tempdir().unwrap();
    let root = proj.path();
    let files = [
        ("src/z.rs", "pub fn z() -> u32 { 0 }\n"),
        ("src/lib.rs", "pub fn id(x: u64) -> u64 { x }\n"),
        ("src/a.rs", "pub fn a() -> u32 { 1 }\n"),
        ("src/m.rs", "pub fn m() -> u32 { 2 }\n"),
        ("src/tests/helper.rs", "pub fn th() {}\n"),
        ("src/benches/helper.rs", "pub fn bh() {}\n"),
        ("src/examples/helper.rs", "pub fn eh() {}\n"),
        ("src/README.md", "docs\n"),
        ("src/data.bin", "bin"),
        (".hidden.rs", "fn hidden() {}\n"),
        (".hidden/a.rs", "fn hidden_dir() {}\n"),
        ("target/gen.rs", "fn generated() {}\n"),
        ("tests/other.rs", "#[test] fn other() {}\n"),
        ("benches/other.rs", "fn main() {}\n"),
        ("examples/other.rs", "fn main() {}\n"),
        ("src/in_src_ex.rs", "fn main() {}\n"),
    ];
    let pkg = mk(root, "my-lib", "", &files);
    // Rewrite `Cargo.toml` with `edition = "2021"`, a non-primary `src/`
    // target, and a `[[test]]` aliasing `src/lib.rs`.
    fs::write(
        pkg.join("Cargo.toml"),
        concat!(
            "[package]\nname = \"my-lib\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n",
            "[lib]\n",
            "[[example]]\nname = \"in_src_ex\"\npath = \"src/in_src_ex.rs\"\n",
            "[[test]]\nname = \"lib_self\"\npath = \"src/lib.rs\"\nharness = false\n",
        ),
    )
    .unwrap();

    #[cfg(unix)]
    {
        let out_rs = root.join("outside.rs");
        fs::write(&out_rs, "pub fn linked() {}\n").unwrap();
        std::os::unix::fs::symlink(&out_rs, pkg.join("src/link.rs")).unwrap();

        let out_dir = root.join("outside-dir");
        fs::create_dir_all(&out_dir).unwrap();
        fs::write(out_dir.join("extra.rs"), "pub fn extra() {}\n").unwrap();
        std::os::unix::fs::symlink(&out_dir, pkg.join("src/sym_dir")).unwrap();
    }

    let r_crate = req(root, &pkg, "ev-crate", &["--exclude-trait", "core::fmt::Debug"]);
    assert_eq!(r_crate["compilation"]["crate_name"], "my_lib");
    assert_eq!(r_crate["compilation"]["edition"], "2021");
    assert_eq!(r_crate["compilation"]["crate_type"], "lib");
    assert_eq!(r_crate["compilation"]["panic"], "unwind");
    assert!(r_crate["compilation"].get("overflow_checks").is_none());
    assert_eq!(r_crate["compilation"]["env"], json!({}));
    assert_eq!(
        r_crate["compilation"]["source_files"],
        json!([
            "src/a.rs",
            "src/benches/helper.rs",
            "src/examples/helper.rs",
            "src/lib.rs",
            "src/m.rs",
            "src/tests/helper.rs",
            "src/z.rs",
        ])
    );
    assert_eq!(r_crate["scope"]["kind"], "crate");
    assert_eq!(r_crate["scope"]["excluded_traits"], json!(["core::fmt::Debug"]));

    let inst = r#"{"path":"my_lib::id","args":["u8"]}"#;
    let r_sel = req(root, &pkg, "ev-sel", &["--select", "my_lib::id", "--instantiate", inst]);
    assert_eq!(r_sel["scope"]["kind"], "selected_unit");
    assert_eq!(r_sel["scope"]["roots"], json!(["my_lib::id"]));
    assert_eq!(r_sel["scope"]["instantiations"], json!([{"path": "my_lib::id", "args": ["u8"]}]));

    let r_sel_only = req(root, &pkg, "ev-sel-only", &["--select", "my_lib::id"]);
    assert_eq!(r_sel_only["scope"]["kind"], "selected_unit");
    assert_eq!(r_sel_only["scope"]["roots"], json!(["my_lib::id"]));
    assert!(r_sel_only["scope"].get("instantiations").is_none());

    let r_inst_only = req(root, &pkg, "ev-inst-only", &["--instantiate", inst]);
    assert_eq!(r_inst_only["scope"]["kind"], "selected_unit");
    assert_eq!(r_inst_only["scope"]["roots"], json!([]));
    assert_eq!(
        r_inst_only["scope"]["instantiations"],
        json!([{"path": "my_lib::id", "args": ["u8"]}])
    );

    let top_file = mk(
        root,
        "top-file",
        "",
        &[("src/lib.rs", ""), ("tests", "plain file\n"), ("helper.rs", "pub fn h() {}\n")],
    );
    let r_top = req(root, &top_file, "ev-top", &[]);
    assert_eq!(r_top["compilation"]["source_files"], json!(["helper.rs", "src/lib.rs"]));

    let ex_bin = mk(
        root,
        "ex_bin",
        "[[bin]]\nname = \"ex_bin\"\npath = \"examples/ex_bin.rs\"\n",
        &[
            ("examples/ex_bin.rs", "fn main() {}\n"),
            ("examples/ex_bin/h.rs", "pub fn ok() {}\n"),
            ("tests/ignored.rs", "#[test] fn t() {}\n"),
            ("benches/ignored.rs", "fn main() {}\n"),
        ],
    );
    let r_ex = req(root, &ex_bin, "ev-ex-bin", &[]);
    assert_eq!(r_ex["compilation"]["crate_type"], "bin");
    assert_eq!(r_ex["compilation"]["crate_root"], "examples/ex_bin.rs");
    assert_eq!(
        r_ex["compilation"]["source_files"],
        json!(["examples/ex_bin/h.rs", "examples/ex_bin.rs"])
    );
}

#[test]
fn workspace_lca_override_zoning_probe_cwd_and_target_failures() {
    let proj = tempfile::tempdir().unwrap();
    let root = proj.path();

    // `env/top` is strictly above LCA `env/top/sib`; `sib` itself is
    // `InWorkspace`.
    let mem = mk(root, "env/top/sib/mem", "workspace = \"../ws\"\n", &[("src/lib.rs", "")]);
    let deep_mem =
        mk(root, "env/top/sib/nested/mem2", "workspace = \"../../ws\"\n", &[("src/lib.rs", "")]);
    fs::create_dir_all(root.join("env/top/sib/ws")).unwrap();
    fs::write(
        root.join("env/top/sib/ws/Cargo.toml"),
        "[workspace]\nmembers = [\"../mem\", \"../nested/mem2\"]\n",
    )
    .unwrap();
    fs::create_dir_all(root.join("env/top/sib/nested/.cargo")).unwrap();
    fs::write(root.join("env/top/sib/nested/.cargo/config.toml"), "[net]\nretry = 1\n").unwrap();
    bad(root, &deep_mem, "ev-mid-net", &[], "table [net]");
    fs::remove_dir_all(root.join("env/top/sib/nested/.cargo")).unwrap();

    fs::create_dir_all(root.join("env/top/sib/.cargo")).unwrap();
    fs::write(root.join("env/top/sib/.cargo/config.toml"), "[net]\nretry = 1\n").unwrap();
    bad(root, &mem, "ev-lca-net", &[], "table [net]");

    fs::remove_dir_all(root.join("env/top/sib/.cargo")).unwrap();
    fs::create_dir_all(root.join("env/top/sib/ws/.cargo")).unwrap();
    fs::write(root.join("env/top/sib/ws/.cargo/config.toml"), "[net]\nretry = 1\n").unwrap();
    bad(root, &mem, "ev-ws-net", &[], "table [net]");

    fs::remove_dir_all(root.join("env/top/sib/ws/.cargo")).unwrap();
    fs::create_dir_all(root.join("env/top/.cargo")).unwrap();
    fs::write(root.join("env/top/.cargo/config.toml"), "[net]\nretry = 1\n").unwrap();
    let above_req = req(root, &mem, "ev-above-net", &[]);
    assert_eq!(above_req["compilation"]["crate_name"], "mem");

    let probe_with_env = |extra_env: &[(&str, &std::ffi::OsStr)]| -> (Output, serde_json::Value) {
        let mut cmd = command(Route::Direct, root);
        let mut paths = vec![Path::new(env!("CARGO")).parent().unwrap().to_path_buf()];
        if let Some(existing) = env::var_os("PATH") {
            paths.extend(env::split_paths(&existing));
        }
        cmd.env("PATH", env::join_paths(paths).unwrap());
        for &(k, v) in extra_env {
            cmd.env(k, v);
        }
        cmd.args(["verify", "--format", "json", "--manifest-path"])
            .arg(mem.join("Cargo.toml"))
            .arg("--proof-dir")
            .arg(mem.join("proof"))
            .arg("--capture")
            .arg(root.join("missing-capture"))
            .arg("--sysroot")
            .arg(root);
        #[cfg(not(feature = "setup"))]
        cmd.arg("--lean").arg(root.join("missing-lean"));
        let out = cmd.output().unwrap();
        let rec: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        (out, rec)
    };

    // `cargo metadata` clears caller env (`CARGO_TERM_COLOR=bogus` fails if
    // preserved by `cargo_package_metadata`).
    let no_rustc = root.join("no-rustc");
    let no_wrapper = root.join("no-wrapper");
    let no_target = root.join("no-target");
    let (env_out, env_rec) = probe_with_env(&[
        ("CARGO_TERM_COLOR", std::ffi::OsStr::new("bogus")),
        ("RUSTC", no_rustc.as_os_str()),
        ("RUSTC_WRAPPER", no_wrapper.as_os_str()),
        ("CARGO_TARGET_DIR", no_target.as_os_str()),
    ]);
    assert_result(&env_out, 2, "", "");
    assert_eq!(env_rec["phase"], "capture-tool", "{env_rec}");

    // Ancestor of `TMPDIR` with `rust-toolchain.toml` fails before cargo.
    let probe_parent = root.join("probe-parent");
    let probe_sub = probe_parent.join("sub");
    fs::create_dir_all(&probe_sub).unwrap();
    fs::write(probe_parent.join("rust-toolchain.toml"), "[toolchain]\nchannel = \"stable\"\n")
        .unwrap();
    let (out, rec) = probe_with_env(&[("TMPDIR", probe_sub.as_os_str())]);
    assert_result(&out, 1, "", "");
    assert!(rec["detail"].as_str().unwrap_or("").contains("rust-toolchain.toml"), "{rec}");

    // Malformed `Cargo.toml` yields `compiler_failed`; multiple bins fail
    // single-target selection.
    let malformed = mk(root, "bad_toml", "", &[("src/lib.rs", "")]);
    fs::write(malformed.join("Cargo.toml"), "[package\nname = \"bad_toml\"\n").unwrap();
    expect_compiler_failed(root, &malformed, "ev-bad-toml");

    let multi_bin = mk(
        root,
        "multi_bin",
        "[[bin]]\nname = \"b1\"\npath = \"src/b1.rs\"\n\
         [[bin]]\nname = \"b2\"\npath = \"src/b2.rs\"\n",
        &[("src/b1.rs", "fn main() {}\n"), ("src/b2.rs", "fn main() {}\n")],
    );
    bad(root, &multi_bin, "ev-multi-bin", &[], "single library or binary target");

    let pm = mk(root, "pm", "[lib]\nproc-macro = true\n", &[("src/lib.rs", "")]);
    bad(root, &pm, "ev-pm", &[], "explicit configured compilation");
}
