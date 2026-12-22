// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Edge tests for top-level CLI dispatch, skill output, and arg validation.

use std::path::Path;

use super::*;

fn clean_cmd(route: Route, dir: &Path) -> Command {
    let mut c = command(route, dir);
    for k in ["NO_COLOR", "CARGO_TERM_COLOR", "CLICOLOR_FORCE", "FORCE_COLOR", "CLICOLOR"] {
        c.env_remove(k);
    }
    c
}

fn chk_err(route: Route, dir: &Path, args: &[&str], rc: i32, err_k: &str) -> Vec<u8> {
    let out = clean_cmd(route, dir).args(args).output().unwrap();
    assert!(out.stdout.is_empty(), "{route:?} {args:?} wrote stdout: {out:?}");
    assert_result(&out, rc, "", err_k);
    out.stderr
}

#[test]
fn skill_subcommand_topics_example_and_direct_cargo_byte_parity() {
    let d = tempfile::tempdir().unwrap();
    let run_ok = |route, args: &[&str]| {
        let out = clean_cmd(route, d.path()).args(args).output().unwrap();
        assert_eq!(out.status.code(), Some(0), "{route:?} {args:?}: {out:?}");
        assert!(out.stderr.is_empty(), "{route:?} {args:?} stderr: {out:?}");
        out.stdout
    };

    // Direct and Cargo routes produce identical stdout for skill/help/ver.
    let cases: &[&[&str]] = &[
        &[],
        &["--help"],
        &["-V"],
        &["--version"],
        &["skill"],
        &["skill", "list"],
        &["skill", "cargo-anneal"],
        &["skill", "spec-authoring"],
        &["skill", "proof-scaling"],
        &["skill", "--example"],
    ];
    for args in cases {
        let a = run_ok(Route::Direct, args);
        let b = run_ok(Route::Cargo, args);
        assert_eq!(a, b, "route mismatch for {args:?}");
    }

    let help = String::from_utf8(run_ok(Route::Direct, &[])).unwrap();
    assert!(help.contains("Usage: cargo anneal") && help.contains("Also accepts direct"));
    let ver = String::from_utf8(run_ok(Route::Direct, &["-V"])).unwrap();
    assert_eq!(ver, format!("cargo-anneal {}\n", cargo_anneal::cli::PKG_VERSION));
    assert_eq!(
        run_ok(Route::Direct, &["skill"]),
        run_ok(Route::Direct, &["skill", "cargo-anneal"])
    );

    let list = String::from_utf8(run_ok(Route::Direct, &["skill", "list"])).unwrap();
    assert!(list.starts_with("Bundled skills (print one with `cargo anneal skill <TOPIC>`):\n"));
    for topic in ["cargo-anneal", "spec-authoring", "proof-scaling"] {
        assert!(list.contains(topic), "missing {topic} in:\n{list}");
    }

    // `skill --example` embeds all four scalar assets verbatim.
    let ex = String::from_utf8(run_ok(Route::Direct, &["skill", "--example"])).unwrap();
    for asset in [
        include_str!("../../../../../trusted/cargo-anneal/assets/scalar/lib.rs"),
        include_str!("../../../../../trusted/cargo-anneal/assets/scalar/request.json"),
        include_str!("../../../../../trusted/cargo-anneal/assets/scalar/Spec.lean"),
        include_str!("../../../../../trusted/cargo-anneal/assets/scalar/Proof.lean"),
    ] {
        assert!(ex.contains(asset), "missing bundled scalar asset in example");
    }

    for route in [Route::Direct, Route::Cargo] {
        chk_err(route, d.path(), &["skill", "cargo-anneal", "--example"], 2, "cannot be used with");
        chk_err(route, d.path(), &["skill", "unknown-topic"], 2, "invalid value");
    }
}

#[test]
fn cli_dispatch_double_anneal_global_flags_and_operation_colors() {
    let d = tempfile::tempdir().unwrap();

    // Only one leading `anneal` token is stripped on Direct; a second fails.
    let one =
        clean_cmd(Route::Direct, d.path()).args(["anneal", "skill", "list"]).output().unwrap();
    assert_result(&one, 0, "Bundled skills", "");
    assert!(one.stderr.is_empty());
    chk_err(Route::Direct, d.path(), &["anneal", "anneal", "skill"], 2, "unrecognized subcommand");
    chk_err(Route::Cargo, d.path(), &["anneal", "skill"], 2, "unrecognized subcommand 'anneal'");

    // Global -q/-v conflicts and --color checks work before/after subcommands.
    for route in [Route::Direct, Route::Cargo] {
        for (args, nd) in [
            (&["-q", "-v", "skill"][..], "'--quiet' cannot be used with '--verbose'"),
            (&["--quiet", "--verbose", "init"], "'--quiet' cannot be used with '--verbose'"),
            (&["skill", "-q", "-v"], "'--quiet' cannot be used with '--verbose'"),
            (&["init", "--quiet", "--verbose"], "'--quiet' cannot be used with '--verbose'"),
            (&["init", "--color", "bogus"], "invalid value 'bogus' for '--color <WHEN>'"),
            (&["bogus"], "unrecognized subcommand 'bogus'"),
        ] {
            chk_err(route, d.path(), args, 2, nd);
        }

        // Failure::Operation (init error) honors --color always/never.
        let _ =
            chk_err(route, d.path(), &["--color", "always", "init"], 1, "\x1b[1;31merror:\x1b[0m");
        let no_col = clean_cmd(route, d.path())
            .env("CARGO_TERM_COLOR", "always")
            .env("CLICOLOR_FORCE", "1")
            .args(["--color", "never", "init"])
            .output()
            .unwrap();
        assert_result(&no_col, 1, "", "error:");
        assert!(!no_col.stderr.contains(&0x1b), "unexpected ANSI escape under --color never");

        #[cfg(not(feature = "setup"))]
        chk_err(
            route,
            d.path(),
            &["setup", "--local-archive", "a.tar.zst"],
            2,
            "unrecognized subcommand 'setup'",
        );

        #[cfg(feature = "setup")]
        {
            let dir_arg = d.path().join("not_a_file");
            std::fs::create_dir_all(&dir_arg).unwrap();
            let ds = dir_arg.to_str().unwrap();
            let se = chk_err(
                route,
                d.path(),
                &["--color", "always", "setup", "--local-archive", ds],
                1,
                "\x1b[1;31merror:\x1b[0m",
            );
            assert!(String::from_utf8_lossy(&se).contains("failed to install Anneal toolchain"));
        }
    }
}

#[test]
fn verify_and_rustc_validate_conflicts_and_value_bounds() {
    let d = tempfile::tempdir().unwrap();
    let req = d.path().join("r.json");
    let rs = req.to_str().unwrap();

    for route in [Route::Direct, Route::Cargo] {
        // Basic missing source/proof-dir errors and ABI pair checks.
        chk_err(route, d.path(), &["verify"], 2, "specify one of `--request <JSON>`");
        chk_err(
            route,
            d.path(),
            &["verify", "--manifest-path", "Cargo.toml"],
            2,
            "--proof-dir <PROOF_DIR>",
        );
        chk_err(
            route,
            d.path(),
            &["verify", "--request", rs, "--capture", "c", "--lean", "l"],
            2,
            "must be passed together",
        );
        chk_err(
            route,
            d.path(),
            &["verify", "--request", rs, "--sysroot", "s", "--lean", "l"],
            2,
            "must be passed together",
        );

        #[cfg(not(feature = "setup"))]
        chk_err(
            route,
            d.path(),
            &["verify", "--request", rs],
            2,
            "missing --capture, --sysroot, --lean",
        );

        // `verify ... rustc` conflicts across all parent cargo-mode flags.
        let rustc_tail = [
            "rustc",
            "lib.rs",
            "--crate-name",
            "foo",
            "--spec-file",
            "Spec=S.lean",
            "--proof-file",
            "Proof=P.lean",
            "--capture",
            "c",
            "--sysroot",
            "s",
            "--lean",
            "l",
        ];
        for conflict in [
            &["--request", rs][..],
            &["--manifest-path", "Cargo.toml"],
            &["--proof-dir", "proof"],
            &["--panic", "unwind"],
            &["--overflow-checks"],
            &["--select", "m::f"],
            &["--instantiate", r#"{"path":"m::f","args":["u32"]}"#],
            &["--exclude-trait", "core::fmt::Debug"],
            &["--features", "std"],
            &["--all-features"],
            &["--no-default-features"],
        ] {
            let mut args = vec!["verify"];
            args.extend_from_slice(conflict);
            args.extend_from_slice(&rustc_tail);
            chk_err(route, d.path(), &args, 2, "cannot be used with the `rustc` subcommand");
        }
        let mut sc = vec!["verify", "--allow-unstable-feature", "specialization"];
        sc.extend_from_slice(&rustc_tail);
        sc.extend(["--stdlib-crate", "core"]);
        chk_err(
            route,
            d.path(),
            &sc,
            2,
            "--allow-unstable-feature cannot be used with --stdlib-crate",
        );

        // `--fast-check` conflicts across --request and `rustc`, plus guards.
        let tools = ["--capture", "c", "--sysroot", "s", "--lean", "l"];
        for fc in [
            &["--receipt-out", "out.json"][..],
            &["--artifacts", "art"],
            &["--export-lean-lib"],
            &["--overwrite-artifacts"],
            &["--paranoid-quorum"],
            &["--format", "json"],
        ] {
            let mut req_a = vec!["verify", "--request", rs, "--fast-check"];
            req_a.extend_from_slice(&tools);
            req_a.extend_from_slice(fc);
            chk_err(route, d.path(), &req_a, 2, "cannot be used with");

            let mut ru_a = vec!["verify", "--fast-check"];
            ru_a.extend_from_slice(&rustc_tail);
            ru_a.extend_from_slice(fc);
            let ru_nd = if fc.contains(&"json") {
                "unverified dev-only mode and cannot be used with `--format json`"
            } else {
                "`--fast-check` cannot be used with"
            };
            chk_err(route, d.path(), &ru_a, 2, ru_nd);
        }
        for flag in ["--export-lean-lib", "--overwrite-artifacts"] {
            let mut args = vec!["verify", "--request", rs, flag];
            args.extend_from_slice(&tools);
            chk_err(route, d.path(), &args, 2, "requires `--artifacts <DIR>`");
        }
        chk_err(
            route,
            d.path(),
            &[
                "verify",
                "--request",
                rs,
                "--allow-unpinned-lean",
                "--capture",
                "c",
                "--sysroot",
                "s",
            ],
            2,
            "`--allow-unpinned-lean` requires an explicit `--lean <BIN>` path",
        );
        for conflict in
            [&["--no-rebuild-bundled"][..], &["--olean-cache-dir", "c"], &["--prebuilt-dir", "p"]]
        {
            let mut args = vec!["verify", "--request", rs, "--no-cache"];
            args.extend_from_slice(&tools);
            args.extend_from_slice(conflict);
            chk_err(route, d.path(), &args, 2, "cannot be used with");
        }

        // Numeric and rustc subcommand value parsers.
        for (args, nd) in [
            (&["verify", "--request", rs, "--lean-memory-mb", "0"][..], "is not in 1.."),
            (&["verify", "--request", rs, "--max-inspector-output-bytes", "0"], "at least 1"),
            (&["verify", "--request", rs, "--child-timeout-secs", "0"], "1..=86400"),
            (&["verify", "--request", rs, "--child-timeout-secs", "86401"], "1..=86400"),
            (&["verify", "rustc", "lib.rs", "--edition", "2012"], "invalid value '2012'"),
            (&["verify", "rustc", "lib.rs", "--env", "NOEQ"], "expected KEY=VALUE"),
            (&["verify", "rustc", "lib.rs", "--env", "=VAL"], "must not be empty"),
            (&["verify", "rustc", "lib.rs", "--spec-file", "NoEq"], "expected <MOD>=<PATH>"),
            (&["verify", "rustc", "lib.rs", "--spec-file", "Mod="], "missing file path"),
            (&["verify", "rustc", "lib.rs", "--spec-file", "1Bad=a.lean"], "invalid Lean module"),
            (&["verify", "rustc", "lib.rs", "--spec-decl", "unqualified"], "qualified Lean"),
            (&["verify", "rustc", "lib.rs", "--theorem", "A:B:C"], "expected [MODULE:]DECL"),
        ] {
            chk_err(route, d.path(), args, 2, nd);
        }
    }
}

#[test]
fn shard_plan_init_and_inspect_dispatch_validation_edges() {
    let d = tempfile::tempdir().unwrap();
    let miss = d.path().join("missing-receipt.json");
    let ms = miss.to_str().unwrap();

    for route in [Route::Direct, Route::Cargo] {
        // ShardPlanArgs::validate checks.
        chk_err(route, d.path(), &["shard-plan"], 2, "specify one of `--request <JSON>`");
        chk_err(
            route,
            d.path(),
            &["shard-plan", "--request", "r.json", "--capture", "c"],
            2,
            "must be passed together",
        );
        chk_err(
            route,
            d.path(),
            &["shard-plan", "--request", "r.json", "--sysroot", "s"],
            2,
            "must be passed together",
        );
        #[cfg(not(feature = "setup"))]
        chk_err(
            route,
            d.path(),
            &["shard-plan", "--request", "r.json"],
            2,
            "missing --capture, --sysroot",
        );

        // InitArgs CLI conflicts and value checks.
        for args in [
            &["init", "--standalone", "--manifest-path", "Cargo.toml"][..],
            &["init", "--standalone", "--select", "foo::bar"],
            &["init", "--standalone", "--profile", "v2"],
        ] {
            chk_err(route, d.path(), args, 2, "cannot be used with");
        }
        chk_err(route, d.path(), &["init", "--profile", "bogus"], 2, "invalid value 'bogus'");

        // Inspect dispatch validates args and reports errors cleanly.
        chk_err(route, d.path(), &["-q", "inspect", ms], 2, "error:");
        chk_err(
            route,
            d.path(),
            &["-q", "inspect", "--diff", "-", "-"],
            2,
            "cannot read both `--diff` inputs from stdin",
        );
    }
}
