// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust CLI edge tests for `anneal-ndjson-merge` covering `merge` flag
//! validation, `--stats`/`--threads`, `--help` across subcommands,
//! uncompressed `pack-chunks`, and `suffix-modules` output/error edges.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    fs,
    path::Path,
    process::{Command, Output},
};

use anneal_ndjson_merge::{
    exit_code,
    ndjson::{CanonName, parse_ndjson_bytes},
};
use tempfile::TempDir;

fn bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_anneal-ndjson-merge"))
}

fn run_cli(args: &[&str]) -> Output {
    bin().args(args).output().unwrap()
}

fn meta_line() -> &'static str {
    "{\"meta\":{\"exporter\":{\"name\":\"leanexport\",\"version\":\"3.1.0\"},\
     \"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0123456789abcdef\",\
     \"version\":\"4.35.0\"}}}"
}

fn write_sample_pair(dir: &Path) -> (String, String) {
    let prefix = dir.join("prefix.ndjson");
    let suffix = dir.join("suffix.ndjson");
    let prefix_txt = [
        meta_line(),
        r#"{"in":1,"str":{"pre":0,"str":"Init"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"Foo"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"Base"}}"#,
        r#"{"in":4,"str":{"pre":3,"str":"unused"}}"#,
        r#"{"il":1,"succ":0}"#,
        r#"{"ie":0,"sort":1}"#,
        r#"{"ie":1,"sort":0}"#,
        r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":0}}"#,
        r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":1,"value":1}}"#,
    ]
    .join("\n")
        + "\n";
    let suffix_txt = [
        meta_line(),
        r#"{"in":1,"str":{"pre":0,"str":"Init"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"Foo"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"Proof"}}"#,
        r#"{"in":4,"str":{"pre":3,"str":"main"}}"#,
        r#"{"il":1,"succ":0}"#,
        r#"{"ie":0,"sort":1}"#,
        r#"{"ie":1,"const":{"name":2,"us":[]}}"#,
        r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":0,"value":1}}"#,
    ]
    .join("\n")
        + "\n";
    fs::write(&prefix, prefix_txt).unwrap();
    fs::write(&suffix, suffix_txt).unwrap();
    (prefix.to_str().unwrap().to_owned(), suffix.to_str().unwrap().to_owned())
}

fn assert_usage_failure(args: &[&str], expected_err_substr: &str) {
    let out = run_cli(args);
    let usage_rc = i32::from(exit_code::POLICY_OR_USAGE);
    assert_eq!(out.status.code(), Some(usage_rc), "args={args:?}");
    let js: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!("invalid JSON on stdout for args={args:?}: {e}");
    });
    assert_eq!(js["exit_code"], usage_rc, "stdout={js}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("error:"), "missing error prefix on stderr for {args:?}: {stderr}");
    assert!(
        stderr.contains(expected_err_substr),
        "stderr `{stderr}` missing `{expected_err_substr}` for {args:?}"
    );
}

#[test]
fn cli_merge_flag_validation_rejections() {
    let cases: &[(&[&str], &str)] = &[
        (&["merge", "--threads", "0", "--cache", "c", "--suffix", "s", "--out", "o"], ">= 1"),
        (
            &["--threads", "nonnum", "--cache", "c", "--suffix", "s", "--out", "o"],
            "invalid integer",
        ),
        (
            &["--cache", "c", "--expect-seal-sha256", "aa", "--suffix", "s", "--out", "o"],
            "--expect-seal-sha256",
        ),
        (
            &["--seal", "s", "--expect-zstd-sha256", "aa", "--suffix", "x", "--out", "o"],
            "--expect-zstd-sha256",
        ),
        (
            &[
                "--cache",
                "c",
                "--suffix",
                "s",
                "--out",
                "o",
                "--expect-sysroot-inventory-sha256",
                "aa",
            ],
            "--sysroot-inventory",
        ),
        (
            &["--cache", "c", "--suffix", "s", "--out", "o", "--sysroot-inventory", "inv"],
            "all three",
        ),
        (
            &[
                "--cache",
                "c",
                "--suffix",
                "s",
                "--out",
                "o",
                "--leanexport",
                "le",
                "--stdlib",
                "sd",
            ],
            "all three",
        ),
        (&["--seal", "s", "--cache", "c", "--suffix", "s", "--out", "o"], "not both"),
        (&["--suffix", "s", "--out", "o"], "missing required"),
        (&["--cache", "c", "--out", "o"], "--suffix"),
        (&["--cache", "c", "--suffix", "s"], "--out"),
        (&["--cache", "c", "--suffix", "s", "--out", "o", "--unknown-flag"], "unrecognized"),
        (&["--cache", "c", "--threads"], "missing value"),
    ];
    for (args, substr) in cases {
        assert_usage_failure(args, substr);
    }
}

#[test]
fn cli_merge_stats_threads_and_help_all_subcommands() {
    for args in [
        vec![],
        vec!["-h"],
        vec!["--help"],
        vec!["merge", "--help"],
        vec!["merge", "-h"],
        vec!["import-artifacts", "--help"],
        vec!["import-artifacts", "-h"],
        vec!["suffix-modules", "--help"],
        vec!["suffix-modules", "-h"],
        vec!["pack-chunks", "--help"],
        vec!["pack-chunks", "-h"],
    ] {
        let out = run_cli(&args);
        assert!(out.status.success(), "help failed for {args:?}: {:?}", out.status);
        assert!(out.stderr.is_empty(), "unexpected stderr for {args:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("Usage:"), "missing Usage for {args:?}: {stdout}");
    }

    let dir = TempDir::new().unwrap();
    let (prefix, suffix) = write_sample_pair(dir.path());
    let out_file = dir.path().join("merged.ndjson");
    let stats_file = dir.path().join("stats.json");
    let run = run_cli(&[
        "merge",
        "--cache",
        &prefix,
        "--suffix",
        &suffix,
        "--out",
        out_file.to_str().unwrap(),
        "--stats",
        stats_file.to_str().unwrap(),
        "--threads",
        "3",
    ]);
    assert!(run.status.success(), "stderr: {}", String::from_utf8_lossy(&run.stderr));

    let stdout_json: serde_json::Value = serde_json::from_slice(&run.stdout).unwrap();
    assert_eq!(stdout_json["threads"], 3);
    assert_eq!(stdout_json["selected_prefix_decls"], 1);
    let stats_raw = fs::read_to_string(&stats_file).unwrap();
    assert!(stats_raw.contains("\n  \""), "expected indented JSON: {stats_raw}");
    let file_json: serde_json::Value = serde_json::from_str(&stats_raw).unwrap();
    assert_eq!(file_json, stdout_json);

    let actual_files: BTreeSet<String> = fs::read_dir(dir.path())
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    let expected_files: BTreeSet<String> =
        ["merged.ndjson", "prefix.ndjson", "stats.json", "suffix.ndjson"]
            .into_iter()
            .map(str::to_owned)
            .collect();
    assert_eq!(actual_files, expected_files);
}

#[test]
fn cli_pack_chunks_uncompressed_and_suffix_modules_csv_edges() {
    let dir = TempDir::new().unwrap();
    let (prefix, suffix) = write_sample_pair(dir.path());
    let seal_dir = dir.path().join("seal_out");
    let pack = run_cli(&[
        "pack-chunks",
        "--input",
        &prefix,
        "--out-dir",
        seal_dir.to_str().unwrap(),
        "--uncompressed",
        "--prefix-module-count",
        "2",
        "--root-count",
        "5",
        "--toolchain",
        "tc",
        "--lean-version",
        "4.35.0",
    ]);
    assert!(pack.status.success(), "stderr: {}", String::from_utf8_lossy(&pack.stderr));
    let pack_json: serde_json::Value = serde_json::from_slice(&pack.stdout).unwrap();
    assert!(pack_json["n_chunks"].as_u64().unwrap() >= 1);
    let seal_sha = pack_json["seal_sha256"].as_str().unwrap();

    let seal_path = seal_dir.join("prefix-seal.json");
    let seal_doc: serde_json::Value =
        serde_json::from_slice(&fs::read(&seal_path).unwrap()).unwrap();
    assert_eq!(seal_doc["toolchain"], "tc");
    assert_eq!(seal_doc["lean_version"], "4.35.0");
    assert_eq!(seal_doc["prefix_ndjson_cache"]["prefix_module_count"], 2);
    assert_eq!(seal_doc["prefix_ndjson_cache"]["root_count"], 5);
    let chunks = seal_doc["prefix_ndjson_cache"]["chunks"].as_array().unwrap();
    assert!(!chunks.is_empty());
    for c in chunks {
        let rel = c["file"].as_str().unwrap();
        assert!(rel.ends_with(".ndjson"), "expected uncompressed chunk path, got {rel}");
        assert!(seal_dir.join(rel).is_file(), "missing chunk file {rel}");
    }

    let merged = dir.path().join("merged_from_seal.ndjson");
    let merge = run_cli(&[
        "--seal",
        seal_path.to_str().unwrap(),
        "--expect-seal-sha256",
        seal_sha,
        "--suffix",
        &suffix,
        "--out",
        merged.to_str().unwrap(),
    ]);
    assert!(merge.status.success(), "stderr: {}", String::from_utf8_lossy(&merge.stderr));
    let parsed = parse_ndjson_bytes(&fs::read(&merged).unwrap(), "merged", 1024 * 1024).unwrap();
    assert!(parsed.decl_of.contains_key(&CanonName::from_dotted("Init.Foo")));
    assert!(parsed.decl_of.contains_key(&CanonName::from_dotted("Proof.main")));
    assert!(!parsed.decl_of.contains_key(&CanonName::from_dotted("Base.unused")));

    let unit_out = dir.path().join("unit_out");
    fs::create_dir_all(unit_out.join("Proof")).unwrap();
    fs::create_dir_all(unit_out.join("Captured")).unwrap();
    fs::write(unit_out.join("Alpha.olean"), b"a").unwrap();
    fs::write(unit_out.join("Captured/Shard_000.olean"), b"b").unwrap();
    fs::write(unit_out.join("Proof/IdTree.olean"), b"c").unwrap();
    fs::write(unit_out.join("ignored.txt"), b"x").unwrap();

    let csv =
        run_cli(&["suffix-modules", "--out-dir", unit_out.to_str().unwrap(), "--format", "csv"]);
    assert!(csv.status.success(), "stderr: {}", String::from_utf8_lossy(&csv.stderr));
    assert_eq!(String::from_utf8(csv.stdout).unwrap(), "Alpha,Captured.Shard_000,Proof.IdTree\n");

    let json_mods = run_cli(&["suffix-modules", "--out-dir", unit_out.to_str().unwrap()]);
    assert!(json_mods.status.success());
    let arr: serde_json::Value = serde_json::from_slice(&json_mods.stdout).unwrap();
    assert_eq!(arr, serde_json::json!(["Alpha", "Captured.Shard_000", "Proof.IdTree"]));

    assert_usage_failure(
        &["suffix-modules", "--out-dir", unit_out.to_str().unwrap(), "--format", "xml"],
        "unsupported --format",
    );
}
