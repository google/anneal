// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::fs;
#[cfg(all(unix, feature = "setup"))]
use std::path::PathBuf;

use super::*;

fn clean_cmd(route: Route, workdir: &Path) -> Command {
    let mut cmd = command(route, workdir);
    cmd.env_remove("NO_COLOR").env_remove("TERM");
    cmd
}

#[cfg(unix)]
fn direct_bin(workdir: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"));
    for k in ["CARGO_TERM_COLOR", "CLICOLOR_FORCE", "FORCE_COLOR", "NO_COLOR", "TERM"] {
        cmd.env_remove(k);
    }
    cmd.env("CARGO_HOME", workdir.join("cargo-home")).current_dir(workdir);
    cmd
}

fn assert_arg_err(route: Route, workdir: &Path, args: &[&str], err_needle: &str) {
    let out = clean_cmd(route, workdir).args(args).output().unwrap();
    assert!(out.status.code() == Some(2) && out.stdout.is_empty(), "{route:?} {args:?}: {out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(err_needle), "{route:?} {args:?} missing {err_needle:?}:\n{stderr}");
}

fn assert_arg_err_str(route: Route, workdir: &Path, line: &str, err_needle: &str) {
    let args: Vec<&str> = line.split_whitespace().collect();
    assert_arg_err(route, workdir, &args, err_needle);
}

#[cfg(not(feature = "setup"))]
fn tool_flags() -> [&'static str; 6] {
    ["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]
}

#[cfg(feature = "setup")]
fn tool_flags() -> [&'static str; 0] {
    []
}

#[test]
fn argv_cargo_subcommand_stripping_and_dispatch_validation_edges() {
    let p = tempfile::tempdir().unwrap();
    let d = p.path();

    // Only a single leading `anneal` argument is stripped for `cargo anneal`.
    let ver = format!("cargo-anneal {}", cargo_anneal::cli::PKG_VERSION);
    let stripped = clean_cmd(Route::Direct, d).args(["anneal", "--version"]).output().unwrap();
    assert_result(&stripped, 0, &ver, "");
    assert!(stripped.stderr.is_empty());
    let sk = clean_cmd(Route::Direct, d).args(["anneal", "skill", "list"]).output().unwrap();
    assert_result(&sk, 0, "Bundled skills", "");

    for bad in [
        "anneal anneal --version",
        "anneal anneal skill",
        "--color always anneal --version",
        "skill anneal",
    ] {
        assert_arg_err_str(Route::Direct, d, bad, "error:");
    }

    // `cli::parse` dispatches subcommand `.validate()` before handlers run.
    let fc_rustc = "verify --fast-check rustc lib.rs --crate-name c \
                    --spec-file S=S.lean --proof-file P=P.lean --receipt-out r.json";
    for rt in [Route::Direct, Route::Cargo] {
        assert_arg_err_str(rt, d, "inspect --diff - -", "cannot read both `--diff`");
        assert_arg_err_str(
            rt,
            d,
            "verify --fast-check --format json --request r.json",
            "cannot be used with `--format json`",
        );
        assert_arg_err_str(rt, d, fc_rustc, "`--fast-check` cannot be used with `--receipt-out`");
    }

    let r_head = "verify rustc lib.rs --spec-file S=S.lean";
    let cases = [
        ("verify --no-cache --olean-cache-dir c --request r", "cannot be used with"),
        ("verify --no-cache --no-rebuild-bundled --request r", "cannot be used with"),
        ("verify --no-cache --prebuilt-dir p --request r", "cannot be used with"),
        ("verify --capture cap --request r", "must be passed together"),
        ("verify --sysroot sys --request r", "must be passed together"),
        ("verify --allow-unpinned-lean --request r", "requires an explicit"),
        ("verify --export-lean-lib --request r", "requires `--artifacts <DIR>`"),
        ("verify --overwrite-artifacts --request r", "requires `--artifacts <DIR>`"),
        ("shard-plan --capture cap --request r", "must be passed together"),
        ("shard-plan --sysroot sys --request r", "must be passed together"),
        (
            &format!("{r_head} --crate-name= --proof-file P=P.lean"),
            "--crate-name must not be empty",
        ),
        (&format!("{r_head} --crate-name c --proof-file S=P.lean"), "duplicate Lean module `S`"),
        (
            &format!(
                "{r_head} --crate-name c --stdlib-crate core \
                 --allow-unstable-feature asm_const --proof-file P=P.lean"
            ),
            "--allow-unstable-feature cannot be used with --stdlib-crate",
        ),
    ];
    for (line, needle) in cases {
        assert_arg_err_str(Route::Direct, d, line, needle);
    }

    // Global `--color`, `-q`, and `-v`/`--verbose` apply after subcommands.
    for init_flags in ["init -v", "init --verbose", "init -q"] {
        let out = clean_cmd(Route::Direct, d).args(init_flags.split(' ')).output().unwrap();
        assert_result(&out, 1, "", "error: no Cargo.toml found");
    }
    assert_arg_err_str(Route::Direct, d, "verify --request r -q -v", "cannot be used");
    let sk_after =
        clean_cmd(Route::Direct, d).args("skill -v --color never list".split(' ')).output();
    assert_result(&sk_after.unwrap(), 0, "cargo-anneal", "");
}

#[test]
fn cli_flag_bounds_conflicts_and_setup_feature_gating() {
    let p = tempfile::tempdir().unwrap();
    let d = p.path();
    let rustc_base =
        "verify rustc lib.rs --crate-name c --spec-file S=S.lean --proof-file P=P.lean";
    for (extra, needle) in [
        ("--edition 2012", "invalid value '2012'"),
        ("--stdlib-crate alloc", "invalid value 'alloc'"),
        ("--crate-type dylib", "invalid value 'dylib'"),
        ("--panic unwindx", "invalid value 'unwindx'"),
        ("--exclude-trait core::fmt::Binary", "closed --exclude-trait allowlist"),
        ("--allow-unstable-feature *", "invalid feature name"),
        ("--allow-unstable-feature Foo", "invalid feature name"),
        ("--allow-unstable-feature 1bar", "invalid feature name"),
        ("--allow-unstable-feature ,asm_const", "invalid feature name"),
        ("--spec-decl Unqualified", "qualified Lean declaration"),
        ("--spec-decl A:B:C", "expected [MODULE:]DECL"),
        ("--theorem :Verify", "expected [MODULE:]DECL"),
        ("--env =VAL", "must not be empty"),
    ] {
        assert_arg_err_str(Route::Direct, d, &format!("{rustc_base} {extra}"), needle);
    }
    assert_arg_err_str(
        Route::Direct,
        d,
        "verify rustc lib.rs --crate-name c --spec-file S= --proof-file P=P.lean",
        "missing file path",
    );

    // Accepted boundary values pass clap parsing and reach request loading.
    fs::write(d.join("bad.json"), b"not JSON\n").unwrap();
    let ok_bound = clean_cmd(Route::Direct, d)
        .args(
            "verify --format json --request bad.json --max-inspector-output-bytes 1 \
             --child-timeout-secs 86400 --lean-memory-mb 1"
                .split_whitespace(),
        )
        .args(tool_flags())
        .output()
        .unwrap();
    assert_eq!(ok_bound.status.code(), Some(1), "{ok_bound:?}");
    let rec: serde_json::Value = serde_json::from_slice(&ok_bound.stdout).unwrap();
    assert_eq!(rec["phase"], "request", "{rec}");

    #[cfg(feature = "setup")]
    {
        let top_help = clean_cmd(Route::Direct, d).arg("--help").output().unwrap();
        assert_result(&top_help, 0, "\n  setup ", "");

        let miss = d.join("missing-archive.tar.zst");
        let colored_err = clean_cmd(Route::Direct, d)
            .args(["setup", "--color", "always", "--local-archive"])
            .arg(&miss)
            .output()
            .unwrap();
        assert_result(&colored_err, 1, "", "\x1b[1;31merror:\x1b[0m failed to install");

        let plain_err = clean_cmd(Route::Direct, d)
            .env("CARGO_TERM_COLOR", "always")
            .args(["setup", "--color", "never", "--local-archive"])
            .arg(&miss)
            .output()
            .unwrap();
        assert_result(&plain_err, 1, "", "error: failed to install");
        assert!(!plain_err.stderr.contains(&0x1b));
    }

    #[cfg(all(unix, feature = "setup"))]
    {
        // Reinstalling with `-q` suppresses the non-TTY `--clear-old` note.
        let cache = tempfile::tempdir().unwrap();
        let archive = d.join("local.tar.zst");
        let file = fs::File::create(&archive).unwrap();
        let encoder = zstd::Encoder::new(file, 1).unwrap();
        let mut tar = tar::Builder::new(encoder);
        let bytes = b"ok";
        let mut hdr = tar::Header::new_gnu();
        hdr.set_size(bytes.len() as u64);
        hdr.set_mode(0o644);
        hdr.set_cksum();
        tar.append_data(&mut hdr, "marker.txt", &bytes[..]).unwrap();
        tar.into_inner().unwrap().finish().unwrap();

        let setup_cmd = |extra: &[&str]| {
            clean_cmd(Route::Direct, d)
                .env("XDG_CACHE_HOME", cache.path())
                .env("HOME", cache.path())
                .args(extra)
                .arg(&archive)
                .output()
                .unwrap()
        };
        let first = setup_cmd(&["setup", "--local-archive"]);
        assert_result(&first, 0, "Installed Anneal toolchain at ", "");
        let inst = PathBuf::from(
            String::from_utf8_lossy(&first.stdout)
                .trim_end()
                .strip_prefix("Installed Anneal toolchain at ")
                .unwrap(),
        );
        fs::create_dir_all(inst.parent().unwrap().join("0.0.1-old")).unwrap();
        fs::write(inst.parent().unwrap().join("0.0.1-old.lock"), b"").unwrap();
        let noisy_out = setup_cmd(&["setup", "--local-archive"]);
        assert_result(&noisy_out, 0, "Installed Anneal toolchain at ", "--clear-old");
        let quiet_out = setup_cmd(&["setup", "-q", "--local-archive"]);
        assert_result(&quiet_out, 0, "Installed Anneal toolchain at ", "");
        assert!(quiet_out.stderr.is_empty(), "quiet setup emitted stderr: {quiet_out:?}");
    }

    #[cfg(not(feature = "setup"))]
    {
        let top_help = clean_cmd(Route::Direct, d).arg("--help").output().unwrap();
        assert_eq!(top_help.status.code(), Some(0));
        assert!(!String::from_utf8_lossy(&top_help.stdout).contains("\n  setup "));
        assert_arg_err_str(Route::Direct, d, "setup", "unrecognized subcommand 'setup'");
        assert_arg_err_str(Route::Direct, d, "verify --request r.json", "missing --capture");
        assert_arg_err_str(Route::Direct, d, "shard-plan --request r.json", "missing --capture");
    }
}

#[test]
fn cli_operation_errors_and_inspect_dispatch_color_quiet_verbose_edges() {
    let p = tempfile::tempdir().unwrap();
    let d = p.path();

    // `Failure::Operation` (`init` failure) obeys `--color` and env precedence.
    for rt in [Route::Direct, Route::Cargo] {
        let plain = clean_cmd(rt, d).arg("init").output().unwrap();
        assert_result(&plain, 1, "", "error: no Cargo.toml found");
        assert!(!plain.stderr.contains(&0x1b));

        for args in [&["--color", "always", "init"][..], &["init", "--color", "always"]] {
            let colored = clean_cmd(rt, d).args(args).output().unwrap();
            assert_result(&colored, 1, "", "\x1b[1;31merror:\x1b[0m no Cargo.toml found");
        }

        let override_never = clean_cmd(rt, d)
            .env("CARGO_TERM_COLOR", "always")
            .env("CLICOLOR_FORCE", "1")
            .args(["init", "--color", "never"])
            .output()
            .unwrap();
        assert_result(&override_never, 1, "", "error: no Cargo.toml found");
        assert!(!override_never.stderr.contains(&0x1b));
    }

    for (envs, expect_ansi) in [
        (&[("CARGO_TERM_COLOR", "always"), ("NO_COLOR", "1"), ("TERM", "dumb")][..], true),
        (&[("CARGO_TERM_COLOR", "NEVER"), ("CLICOLOR_FORCE", "1")], false),
        (&[("NO_COLOR", "1"), ("CLICOLOR_FORCE", "1")], false),
        (&[("NO_COLOR", ""), ("CLICOLOR_FORCE", "1")], true),
        (&[("FORCE_COLOR", "1")], true),
        (&[("TERM", "dumb"), ("FORCE_COLOR", "1")], false),
        (&[("CLICOLOR_FORCE", "0"), ("FORCE_COLOR", "0")], false),
    ] {
        let mut cmd = clean_cmd(Route::Direct, d);
        for &(k, v) in envs {
            cmd.env(k, v);
        }
        let out = cmd.arg("init").output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{envs:?}: {out:?}");
        assert_eq!(out.stderr.contains(&0x1b), expect_ansi, "{envs:?}: {out:?}");
    }

    // `inspect` subcommand routes `(color, quiet, verbose)` through main.
    let rec = d.join("rec.json");
    let rec_json = concat!(
        r#"{"schema_version":3,"status":"proof_failed","taint_reasons":[],"#,
        r#""phase":"audit","detail":"failed proof check","assurance_stage":"stage1_audited","#,
        r#""horizon":{"kind":"unbounded"}}"#,
    );
    fs::write(&rec, rec_json).unwrap();
    let rec_s = rec.to_str().unwrap();
    let ins_c =
        clean_cmd(Route::Direct, d).args(["inspect", rec_s, "--color", "always"]).output().unwrap();
    assert_eq!(ins_c.status.code(), Some(1));
    assert!(ins_c.stdout.contains(&0x1b), "{ins_c:?}");

    let ins_p = clean_cmd(Route::Direct, d)
        .env("CLICOLOR_FORCE", "1")
        .args(["inspect", rec_s, "--color", "never"])
        .output()
        .unwrap();
    assert_eq!(ins_p.status.code(), Some(1));
    assert!(!ins_p.stdout.contains(&0x1b), "{ins_p:?}");

    let ins_q = clean_cmd(Route::Direct, d).args(["inspect", rec_s, "-q"]).output().unwrap();
    let ins_n = clean_cmd(Route::Direct, d).args(["inspect", rec_s]).output().unwrap();
    assert_eq!((ins_q.status.code(), ins_n.status.code()), (Some(1), Some(1)));
    let ins_qs = String::from_utf8(ins_q.stdout).unwrap();
    let ins_ns = String::from_utf8(ins_n.stdout).unwrap();
    assert!(ins_ns.contains("Assurance Profile:") && !ins_qs.contains("Assurance Profile:"));
    let md_n = clean_cmd(Route::Direct, d)
        .args(["inspect", rec_s, "--format", "markdown"])
        .output()
        .unwrap();
    let md_v = clean_cmd(Route::Direct, d)
        .args(["inspect", rec_s, "--format", "markdown", "-v"])
        .output()
        .unwrap();
    assert_result(&md_n, 1, "| Phase |", "");
    assert!(!String::from_utf8_lossy(&md_n.stdout).contains("### Failure Detail"));
    assert_result(&md_v, 1, "### Failure Detail", "");
}

#[cfg(unix)]
#[test]
fn cli_print_stdout_write_failure_and_broken_pipe_edges() {
    let p = tempfile::tempdir().unwrap();
    let d = p.path();
    let bin = env!("CARGO_BIN_EXE_cargo-anneal-test-bin");

    // Broken stdout pipe on help, version, and empty invocation exits `0`.
    for (idx, sub) in ["", "--help", "--version"].into_iter().enumerate() {
        let rc_file = d.join(format!("rc_{idx}"));
        let err_file = d.join(format!("err_{idx}"));
        let sh = format!("(\"$1\" {sub} 2>\"$2\"; printf '%d' \"$?\" > \"$3\") | true");
        let pipe = Command::new("/bin/sh")
            .args(["-c", &sh, "sh", bin])
            .arg(&err_file)
            .arg(&rc_file)
            .output()
            .unwrap();
        assert!(pipe.status.success(), "{sub}: {pipe:?}");
        assert_eq!(fs::read_to_string(&rc_file).unwrap(), "0");
        assert!(fs::read(&err_file).unwrap().is_empty());
    }

    if Path::new("/dev/full").exists() {
        // `Action::Print` commands respect `--color` on `stdout write failed:`.
        for (idx, sub_args) in [vec![], vec!["skill", "list"], vec!["init"]].into_iter().enumerate()
        {
            let wd = d.join(format!("full_{idx}"));
            fs::create_dir_all(&wd).unwrap();
            let pkg = "[package]\nname = \"p\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
            fs::write(wd.join("Cargo.toml"), pkg).unwrap();

            let mut c_always = direct_bin(&wd);
            c_always.args(&sub_args).args(["--color", "always"]);
            let o_always =
                c_always.stdout(fs::File::create("/dev/full").unwrap()).output().unwrap();
            assert_result(&o_always, 2, "", "\x1b[1;31merror:\x1b[0m stdout write failed:");
            let _ = fs::remove_dir_all(wd.join("proof"));

            let mut c_never = direct_bin(&wd);
            c_never.env("CARGO_TERM_COLOR", "always").args(&sub_args).args(["--color", "never"]);
            let o_never = c_never.stdout(fs::File::create("/dev/full").unwrap()).output().unwrap();
            assert_result(&o_never, 2, "", "error: stdout write failed:");
            assert!(!o_never.stderr.contains(&0x1b));
        }

        // Help/version `Action::Print` uses `ColorChoice::Auto` via env.
        let mut h_force = direct_bin(d);
        h_force.env("CLICOLOR_FORCE", "1").arg("--help");
        let ho_force = h_force.stdout(fs::File::create("/dev/full").unwrap()).output().unwrap();
        assert_result(&ho_force, 2, "", "\x1b[1;31merror:\x1b[0m stdout write failed:");

        let mut h_no = direct_bin(d);
        h_no.env("NO_COLOR", "1").env("CLICOLOR_FORCE", "1").arg("--version");
        let ho_no = h_no.stdout(fs::File::create("/dev/full").unwrap()).output().unwrap();
        assert_result(&ho_no, 2, "", "error: stdout write failed:");
        assert!(!ho_no.stderr.contains(&0x1b));
    }
}
