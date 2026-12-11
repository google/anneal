// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust edge tests for `check_cargo_boundary`: `root-manifest.sha256`,
//! `Cargo.lock` v4 provenance, `validate_dep_table`, `[[bin]]`/`[[test]]`/
//! `[[bench]]` target checks, excluded-crate overrides, and case variants.

#![forbid(unsafe_code)]

#[cfg(unix)]
use std::os::unix::fs::symlink;
use std::{fs, path::Path};

use anneal_audit::{check_cargo_boundary, sha256_file};

fn write_file(path: &Path, content: &[u8]) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    fs::write(path, content).unwrap();
}

fn seed_minimal_workspace(root: &Path) {
    write_file(
        &root.join("Cargo.toml"),
        b"[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"trusted/cargo-anneal\",\n    \"tests/audit\",\n]\n",
    );
    write_file(
        &root.join("trusted/rustc-capture/Cargo.toml"),
        b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &root.join("trusted/cargo-anneal/Cargo.toml"),
        b"[package]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(&root.join("trusted/cargo-anneal/build.rs"), b"fn main() {}\n");
    write_file(
        &root.join("tests/audit/Cargo.toml"),
        b"[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    );
    write_file(
        &root.join("Cargo.lock"),
        b"version = 4\n\
          [[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
          [[package]]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\n\
          [[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n",
    );
    write_file(&root.join("flake.nix"), b"{ }\n");
    write_file(&root.join("flake.lock"), b"{ }\n");
    write_root_manifest(root, &["Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock"]);
}

fn root_manifest_lines(root: &Path, entries: &[&str]) -> String {
    let mut out = String::new();
    for rel in entries {
        let hex = sha256_file(&root.join(rel), "test").unwrap();
        out.push_str(&format!("{hex}  {rel}\n"));
    }
    out
}

fn write_root_manifest(root: &Path, entries: &[&str]) {
    let text = root_manifest_lines(root, entries);
    write_file(&root.join("trusted/root-manifest.sha256"), text.as_bytes());
}

fn assert_cargo_err(root: &Path, expected_code: i32, needle: &str, label: &str) {
    let err = check_cargo_boundary(root).unwrap_err();
    assert_eq!(err.code, expected_code, "{label}: {err}");
    assert_eq!(err.phase, "cargo-boundary", "{label}: {err}");
    assert!(err.message.contains(needle), "{label}: expected {needle:?} in {err}");
}

#[test]
fn root_manifest_sha256_edge_guards() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("ws");
    seed_minimal_workspace(&root);
    check_cargo_boundary(&root).unwrap();

    // 1. Symlinked `trusted/` directory fails before reading the manifest.
    #[cfg(unix)]
    {
        let outside_trusted = tmp.path().join("outside-trusted");
        fs::rename(root.join("trusted"), &outside_trusted).unwrap();
        symlink(&outside_trusted, root.join("trusted")).unwrap();
        assert_cargo_err(&root, 1, "trusted/ must be a regular directory", "symlinked trusted/");
        fs::remove_file(root.join("trusted")).unwrap();
        fs::rename(&outside_trusted, root.join("trusted")).unwrap();
        check_cargo_boundary(&root).unwrap();
    }

    // 2. Duplicate path entry in `trusted/root-manifest.sha256` fails.
    let base_manifest =
        root_manifest_lines(&root, &["Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock"]);
    let flake_hex = sha256_file(&root.join("flake.nix"), "test").unwrap();
    write_file(
        &root.join("trusted/root-manifest.sha256"),
        format!("{base_manifest}{flake_hex} *flake.nix\n").as_bytes(),
    );
    assert_cargo_err(
        &root,
        1,
        "invalid or duplicate entry in root-manifest.sha256",
        "duplicate root-manifest path",
    );

    // 3. Individually omitting each of the 4 required entries fails.
    let required = ["Cargo.toml", "Cargo.lock", "flake.nix", "flake.lock"];
    for omitted in required {
        let subset: Vec<&str> = required.iter().copied().filter(|&p| p != omitted).collect();
        write_root_manifest(&root, &subset);
        assert_cargo_err(
            &root,
            1,
            &format!("root-manifest.sha256 missing required entry: {omitted}"),
            omitted,
        );
    }
    write_root_manifest(&root, &required);

    // 4. Covered entry (`flake.nix`) missing or symlinked maps to code 1.
    let orig_flake = fs::read(root.join("flake.nix")).unwrap();
    fs::remove_file(root.join("flake.nix")).unwrap();
    assert_cargo_err(&root, 1, "flake.nix", "missing covered flake.nix");
    #[cfg(unix)]
    {
        let outside_flake = tmp.path().join("outside-flake.nix");
        fs::write(&outside_flake, &orig_flake).unwrap();
        symlink(&outside_flake, root.join("flake.nix")).unwrap();
        assert_cargo_err(&root, 1, "flake.nix", "symlinked covered flake.nix");
        fs::remove_file(root.join("flake.nix")).unwrap();
    }
    fs::write(root.join("flake.nix"), &orig_flake).unwrap();
    check_cargo_boundary(&root).unwrap();

    // 5. Non-UTF-8 bytes in `trusted/root-manifest.sha256` map to code 1.
    write_file(&root.join("trusted/root-manifest.sha256"), b"\xff\xfe\xfd");
    assert_cargo_err(&root, 1, "UTF-8", "non-UTF-8 root-manifest.sha256");
}

#[test]
fn cargo_lock_version_checksum_and_local_package_edge_guards() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("ws");
    seed_minimal_workspace(&root);
    // Drop `root-manifest.sha256` so `Cargo.lock` edits do not trip manifest
    // digest mismatches first.
    fs::remove_file(root.join("trusted/root-manifest.sha256")).unwrap();
    check_cargo_boundary(&root).unwrap();

    let lock_path = root.join("Cargo.lock");
    let local_pkgs = "[[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
                      [[package]]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\n\
                      [[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n";

    // 1. Omitted `version` and `version = 3` are rejected.
    write_file(&lock_path, local_pkgs.as_bytes());
    assert_cargo_err(&root, 1, "Cargo.lock must have version = 4", "omitted version");

    write_file(&lock_path, format!("version = 3\n{local_pkgs}").as_bytes());
    assert_cargo_err(&root, 1, "Cargo.lock must have version = 4", "version = 3");

    // 2. Malformed TOML and non-UTF-8 `Cargo.lock` fail with code 1.
    write_file(&lock_path, b"version = 4\n[[package]\n");
    assert_cargo_err(&root, 1, "malformed Cargo.lock", "malformed Cargo.lock");

    write_file(&lock_path, b"\xff\xfe\x00");
    assert_cargo_err(&root, 1, "UTF-8", "non-UTF-8 Cargo.lock");

    // 3. `crates.io-index` checksum validation: valid lowercase 64-hex passes,
    // while missing, uppercase, or wrong-length checksums fail.
    let valid_hex = "0123456789abcdef".repeat(4);
    let crates_io_src = "registry+https://github.com/rust-lang/crates.io-index";
    write_file(
        &lock_path,
        format!(
            "version = 4\n{local_pkgs}\
             [[package]]\nname = \"serde\"\nversion = \"1.0.0\"\n\
             source = \"{crates_io_src}\"\nchecksum = \"{valid_hex}\"\n"
        )
        .as_bytes(),
    );
    check_cargo_boundary(&root).unwrap();

    for (label, checksum_line) in [
        ("missing checksum", String::new()),
        ("uppercase checksum", format!("checksum = \"{}\"\n", valid_hex.to_ascii_uppercase())),
        ("short checksum", format!("checksum = \"{}\"\n", &valid_hex[..63])),
    ] {
        write_file(
            &lock_path,
            format!(
                "version = 4\n{local_pkgs}\
                 [[package]]\nname = \"serde\"\nversion = \"1.0.0\"\n\
                 source = \"{crates_io_src}\"\n{checksum_line}"
            )
            .as_bytes(),
        );
        assert_cargo_err(&root, 1, "missing or invalid checksum in Cargo.lock for serde", label);
    }

    // 4. Local member package without `source` must not carry a `checksum`.
    write_file(
        &lock_path,
        format!(
            "version = 4\n\
             [[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n\
             checksum = \"{valid_hex}\"\n\
             [[package]]\nname = \"cargo-anneal\"\nversion = \"0.1.0\"\n\
             [[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n"
        )
        .as_bytes(),
    );
    assert_cargo_err(
        &root,
        1,
        "untrusted local package without source in Cargo.lock: anneal-rustc-capture",
        "local package with checksum",
    );
}

#[test]
fn root_manifest_and_dep_table_edge_guards() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("ws");
    seed_minimal_workspace(&root);
    fs::remove_file(root.join("trusted/root-manifest.sha256")).unwrap();
    check_cargo_boundary(&root).unwrap();

    // 1. Malformed root `Cargo.toml` TOML syntax and non-UTF-8 bytes fail.
    let orig_root_toml = fs::read(root.join("Cargo.toml")).unwrap();
    write_file(&root.join("Cargo.toml"), b"[workspace\n");
    assert_cargo_err(
        &root,
        1,
        "root Cargo.toml may contain only [workspace]",
        "malformed root toml",
    );

    write_file(&root.join("Cargo.toml"), b"\xff\xfe\xfd");
    assert_cargo_err(&root, 1, "malformed Cargo manifest", "non-UTF-8 root toml");
    write_file(&root.join("Cargo.toml"), &orig_root_toml);

    // 2. `validate_dep_table`: non-string `path` and nonexistent target fail.
    let orig_capture = fs::read(root.join("trusted/rustc-capture/Cargo.toml")).unwrap();
    write_file(
        &root.join("trusted/rustc-capture/Cargo.toml"),
        b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
          [dependencies]\nhelper = { path = 123 }\n",
    );
    assert_cargo_err(&root, 1, "non-string path dependency", "non-string path dep");

    write_file(
        &root.join("trusted/rustc-capture/Cargo.toml"),
        b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
          [dependencies]\nhelper = { path = \"../does-not-exist\" }\n",
    );
    assert_cargo_err(&root, 1, "path dependency target does not exist", "missing path dep target");

    // 3. `validate_dep_table`: target member directory whose `Cargo.toml` is
    // missing or symlinked fails `regular(&resolved.join("Cargo.toml"), phase)`
    // before subsequent broken members (`trusted/z_mid`) are processed.
    write_file(
        &root.join("Cargo.toml"),
        b"[workspace]\nresolver = \"2\"\nmembers = [\n    \"trusted/rustc-capture\",\n    \"trusted/z_mid\",\n    \"trusted/cargo-anneal\",\n    \"tests/audit\",\n    \"trusted/helper\",\n]\n",
    );
    fs::create_dir_all(root.join("trusted/z_mid")).unwrap();
    write_file(
        &root.join("trusted/rustc-capture/Cargo.toml"),
        b"[package]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
          [dependencies]\nhelper = { path = \"../helper\" }\n",
    );
    fs::create_dir_all(root.join("trusted/helper")).unwrap();
    assert_cargo_err(&root, 2, "trusted/helper/Cargo.toml", "dep target missing Cargo.toml");

    #[cfg(unix)]
    {
        let outside_toml = tmp.path().join("helper-Cargo.toml");
        fs::write(
            &outside_toml,
            b"[package]\nname = \"helper\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
        )
        .unwrap();
        symlink(&outside_toml, root.join("trusted/helper/Cargo.toml")).unwrap();
        assert_cargo_err(&root, 1, "expected a regular file", "dep target symlinked Cargo.toml");
    }

    fs::remove_dir_all(root.join("trusted/z_mid")).unwrap();

    write_file(&root.join("trusted/rustc-capture/Cargo.toml"), &orig_capture);
    write_file(&root.join("Cargo.toml"), &orig_root_toml);
}

#[test]
fn member_targets_cross_zone_edges_excluded_overrides_and_case_variants() {
    let tmp = tempfile::tempdir().unwrap();
    let root = tmp.path().join("ws");
    seed_minimal_workspace(&root);
    fs::remove_file(root.join("trusted/root-manifest.sha256")).unwrap();
    check_cargo_boundary(&root).unwrap();

    // 1. `[[bin]]`, `[[test]]`, and `[[bench]]` path escape and proc-macro
    // rejections.
    let orig_test_toml = fs::read(root.join("tests/audit/Cargo.toml")).unwrap();
    for section in ["bin", "test", "bench"] {
        write_file(
            &root.join("tests/audit/Cargo.toml"),
            format!(
                "[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\
                 [[{section}]]\nname = \"probe\"\npath = \"../escape.rs\"\n"
            )
            .as_bytes(),
        );
        assert_cargo_err(
            &root,
            1,
            &format!("tests/audit target {section}.path escapes member directory: ../escape.rs"),
            &format!("{section} escape"),
        );

        for (pm_key, pm_val, needle) in [
            ("proc-macro", "true", format!("disallowed proc-macro target ({section}.proc-macro)")),
            ("proc_macro", "true", format!("disallowed proc-macro target ({section}.proc_macro)")),
            (
                "crate-type",
                "[\"proc-macro\"]",
                format!("disallowed proc-macro crate-type ({section}.crate-type)"),
            ),
        ] {
            write_file(
                &root.join("tests/audit/Cargo.toml"),
                format!(
                    "[package]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\
                     [[{section}]]\nname = \"probe\"\n{pm_key} = {pm_val}\n"
                )
                .as_bytes(),
            );
            assert_cargo_err(&root, 1, &needle, &format!("{section}.{pm_key}"));
        }
    }
    write_file(&root.join("tests/audit/Cargo.toml"), &orig_test_toml);
    check_cargo_boundary(&root).unwrap();

    // 2. Positive `crates/ -> trusted/` and excluded `tools/ -> tests/`
    // edges, plus `tools/` sub-workspace non-member path dep rejection.
    write_file(
        &root.join("Cargo.toml"),
        b"[workspace]\nresolver = \"2\"\n\
          members = [\n    \"trusted/rustc-capture\",\n    \"trusted/cargo-anneal\",\n    \"tests/audit\",\n]\n\
          exclude = [\n    \"crates/exo\",\n    \"tools/single\",\n    \"tools/sub\",\n]\n",
    );
    write_file(
        &root.join("crates/exo/Cargo.toml"),
        b"[package]\nname = \"exo\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
          [dependencies]\nanneal-rustc-capture = { path = \"../../trusted/rustc-capture\" }\n",
    );
    write_file(
        &root.join("crates/exo/Cargo.lock"),
        b"version = 4\n\
          [[package]]\nname = \"exo\"\nversion = \"0.1.0\"\n\
          [[package]]\nname = \"anneal-rustc-capture\"\nversion = \"0.1.0\"\n",
    );
    write_file(
        &root.join("tools/single/Cargo.toml"),
        b"[package]\nname = \"tools-single\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\
          [dependencies]\nanneal-audit-tests = { path = \"../../tests/audit\" }\n",
    );
    write_file(
        &root.join("tools/single/Cargo.lock"),
        b"version = 4\n\
          [[package]]\nname = \"tools-single\"\nversion = \"0.1.0\"\n\
          [[package]]\nname = \"anneal-audit-tests\"\nversion = \"0.1.0\"\n",
    );
    write_file(
        &root.join("tools/sub/Cargo.toml"),
        b"[workspace]\nresolver = \"2\"\nmembers = [\"cli\"]\n",
    );
    write_file(
        &root.join("tools/sub/cli/Cargo.toml"),
        b"[package]\nname = \"sub-cli\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    );
    write_file(
        &root.join("tools/sub/Cargo.lock"),
        b"version = 4\n[[package]]\nname = \"sub-cli\"\nversion = \"0.1.0\"\n",
    );
    check_cargo_boundary(&root).unwrap();

    // `tools/sub/cli` depending on non-member `tools/sub/unlisted` fails.
    write_file(
        &root.join("tools/sub/unlisted/Cargo.toml"),
        b"[package]\nname = \"unlisted\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    );
    write_file(
        &root.join("tools/sub/cli/Cargo.toml"),
        b"[package]\nname = \"sub-cli\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n\
          [dependencies]\nunlisted = { path = \"../unlisted\" }\n",
    );
    assert_cargo_err(
        &root,
        1,
        "tools/sub/cli path dependency points to non-member crate: tools/sub/unlisted",
        "tools sub-workspace non-member dep",
    );
    fs::remove_dir_all(root.join("tools/sub/unlisted")).unwrap();
    fs::remove_dir_all(root.join("tools/single")).unwrap();
    write_file(
        &root.join("tools/sub/cli/Cargo.toml"),
        b"[package]\nname = \"sub-cli\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    );

    // 3. Excluded single-crate `reject_cargo_toolchain_overrides`:
    // `tests/excl/.cargo`, `crates/excl/rust-toolchain`,
    // `tools/sub/.gitmodules`.
    write_file(
        &root.join("Cargo.toml"),
        b"[workspace]\nresolver = \"2\"\n\
          members = [\n    \"trusted/rustc-capture\",\n    \"trusted/cargo-anneal\",\n    \"tests/audit\",\n]\n\
          exclude = [\n    \"tests/excl\",\n    \"crates/excl\",\n    \"tools/sub\",\n]\n",
    );
    write_file(
        &root.join("tests/excl/Cargo.toml"),
        b"[package]\nname = \"tests-excl\"\nversion = \"0.1.0\"\nedition = \"2024\"\npublish = false\n",
    );
    write_file(
        &root.join("tests/excl/Cargo.lock"),
        b"version = 4\n[[package]]\nname = \"tests-excl\"\nversion = \"0.1.0\"\n",
    );
    write_file(
        &root.join("crates/excl/Cargo.toml"),
        b"[package]\nname = \"crates-excl\"\nversion = \"0.1.0\"\nedition = \"2024\"\n",
    );
    write_file(
        &root.join("crates/excl/Cargo.lock"),
        b"version = 4\n[[package]]\nname = \"crates-excl\"\nversion = \"0.1.0\"\n",
    );
    fs::remove_dir_all(root.join("crates/exo")).unwrap();
    check_cargo_boundary(&root).unwrap();

    write_file(&root.join("tests/excl/.cargo/config.toml"), b"[build]\n");
    assert_cargo_err(&root, 1, "forbidden Cargo/toolchain override", "tests/excl/.cargo");
    fs::remove_dir_all(root.join("tests/excl/.cargo")).unwrap();

    write_file(&root.join("crates/excl/rust-toolchain"), b"stable\n");
    assert_cargo_err(&root, 1, "forbidden Cargo/toolchain override", "crates/excl/rust-toolchain");
    fs::remove_file(root.join("crates/excl/rust-toolchain")).unwrap();

    write_file(&root.join("tools/sub/.gitmodules"), b"");
    assert_cargo_err(&root, 1, "forbidden Cargo/toolchain override", "tools/sub/.gitmodules");
    fs::remove_file(root.join("tools/sub/.gitmodules")).unwrap();
    check_cargo_boundary(&root).unwrap();

    // 4. Case-variant `cargo.toml` in `trusted/` and `Cargo.LOCK` in `tests/`.
    write_file(&root.join("trusted/extra/cargo.toml"), b"[package]\nname = \"extra\"\n");
    assert_cargo_err(
        &root,
        1,
        "unregistered Cargo manifest under trusted/: trusted/extra/cargo.toml",
        "case-variant cargo.toml in trusted/",
    );
    fs::remove_dir_all(root.join("trusted/extra")).unwrap();

    write_file(&root.join("tests/extra/Cargo.LOCK"), b"version = 4\n");
    assert_cargo_err(
        &root,
        1,
        "unregistered Cargo.lock under tests/: tests/extra/Cargo.LOCK",
        "case-variant Cargo.LOCK in tests/",
    );
}
