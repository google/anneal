// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `anneal-ndjson-merge` CLI subcommands, artifact
//! discovery, structured `Unresolved` error rendering, and seal validation.

#![forbid(unsafe_code)]

use std::{fs, path::Path, process::Command};

use anneal_ndjson_merge::{
    MAX_CHUNK_RAW_BYTES, MergeError, PrefixChunkEntry, PrefixNdjsonCache, PrefixSealV2,
    SUPPORTED_EXPORT_FORMAT_VERSION, build_import_artifacts_map, discover_suffix_modules,
    exit_code,
    seal::{
        is_valid_sha256_hex, load_and_validate_seal, sha256_regular_file, validate_seal_policy,
        validate_single_filename,
    },
};
use serde_json::{Value, json};
use tempfile::TempDir;

const META_LINE: &str = concat_meta();

const fn concat_meta() -> &'static str {
    "{\"meta\":{\"exporter\":{\"name\":\"leanexport\",\"version\":\"3.1.0\"},\
     \"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0123456789abcdef\",\
     \"version\":\"4.35.0\"}}}"
}

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-ndjson-merge")
}

fn write_lines(path: &Path, lines: &[&str]) {
    fs::write(path, format!("{}\n", lines.join("\n"))).unwrap();
}

#[cfg(unix)]
fn write_stub_script(path: &Path, body: &str) {
    let args = ["-c", "printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"", "--", body];
    assert!(Command::new("/bin/sh").args(args).arg(path).status().unwrap().success());
}

fn minimal_prefix_lines() -> [&'static str; 5] {
    [
        META_LINE,
        r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"Base"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
    ]
}

#[test]
fn cli_merge_subcommand_accepts_explicit_merge_verb() {
    let tmp = TempDir::new().unwrap();
    let cache = tmp.path().join("prefix.ndjson");
    let suffix = tmp.path().join("suffix.ndjson");
    let out = tmp.path().join("out.ndjson");
    write_lines(&cache, &minimal_prefix_lines());
    write_lines(
        &suffix,
        &[
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Base"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"top"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":0,"value":1}}"#,
        ],
    );

    let run = Command::new(bin_path())
        .args([
            "merge",
            "--cache",
            cache.to_str().unwrap(),
            "--suffix",
            suffix.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(run.status.success(), "stderr: {}", String::from_utf8_lossy(&run.stderr));
    let stats: Value = serde_json::from_slice(&run.stdout).unwrap();
    assert_eq!(stats["out_decls"], 2);
    assert!(out.is_file());
}

#[cfg(unix)]
#[test]
fn cli_merge_runs_clean_sysroot_supplement_with_all_three_flags() {
    let tmp = TempDir::new().unwrap();
    let cache = tmp.path().join("prefix.ndjson");
    let suffix = tmp.path().join("suffix.ndjson");
    let out = tmp.path().join("out_supp.ndjson");
    let inv = tmp.path().join("sysroot_inv.json");
    let stdlib = tmp.path().join("stdlib");
    let supp_ndjson = tmp.path().join("supp.ndjson");
    let leanexport = tmp.path().join("leanexport");
    fs::create_dir_all(&stdlib).unwrap();

    write_lines(&cache, &minimal_prefix_lines());
    write_lines(
        &suffix,
        &[
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"extra"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"top"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":0,"value":1}}"#,
        ],
    );
    fs::write(&inv, r#"{"Nat.extra":"Init.Extra"}"#).unwrap();
    write_lines(
        &supp_ndjson,
        &[
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"extra"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
        ],
    );
    let script = format!(
        "#!/bin/sh\nwhile IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"{}\"\nexit 0\n",
        supp_ndjson.display()
    );
    write_stub_script(&leanexport, &script);

    let run = Command::new(bin_path())
        .args([
            "merge",
            "--cache",
            cache.to_str().unwrap(),
            "--suffix",
            suffix.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
            "--sysroot-inventory",
            inv.to_str().unwrap(),
            "--leanexport",
            leanexport.to_str().unwrap(),
            "--stdlib",
            stdlib.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(run.status.success(), "stderr: {}", String::from_utf8_lossy(&run.stderr));
    let stats: Value = serde_json::from_slice(&run.stdout).unwrap();
    assert_eq!(stats["sysroot_supplement"]["invoked"], true);
    assert_eq!(stats["sysroot_supplement"]["supp_emitted"], 1);
    assert!(out.is_file());
}

#[test]
fn cli_import_artifacts_and_suffix_modules_end_to_end_and_error_paths() {
    let tmp = TempDir::new().unwrap();
    let unit_out = tmp.path().join("unit_out");
    let sdk = tmp.path().join("sdk");
    fs::create_dir_all(unit_out.join("Sub")).unwrap();
    fs::create_dir_all(&sdk).unwrap();
    fs::write(unit_out.join("Alpha.olean"), b"a").unwrap();
    fs::write(unit_out.join("Alpha.olean.server"), b"s").unwrap();
    fs::write(unit_out.join("Sub/Beta.olean"), b"b").unwrap();
    fs::write(sdk.join("Gamma.olean"), b"g").unwrap();

    // `import-artifacts` writing `--out` summary and stdout JSON array.
    let arts_out = tmp.path().join("arts.json");
    let run_out = Command::new(bin_path())
        .args([
            "import-artifacts",
            "--dir",
            unit_out.to_str().unwrap(),
            "--dir",
            sdk.to_str().unwrap(),
            "--out",
            arts_out.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(run_out.status.success(), "stderr: {}", String::from_utf8_lossy(&run_out.stderr));
    let summary: Value = serde_json::from_slice(&run_out.stdout).unwrap();
    assert_eq!(summary["modules"], 3);
    let written: Value = serde_json::from_str(&fs::read_to_string(&arts_out).unwrap()).unwrap();
    assert_eq!(written.as_array().unwrap().len(), 3);

    let run_stdout = Command::new(bin_path())
        .args(["import-artifacts", "--dir", unit_out.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(run_stdout.status.success());
    let entries: Value = serde_json::from_slice(&run_stdout.stdout).unwrap();
    assert_eq!(entries.as_array().unwrap().len(), 2);

    // `suffix-modules` in `json` and `csv` modes plus invalid format check.
    let sm_json = Command::new(bin_path())
        .args(["suffix-modules", "--out-dir", unit_out.to_str().unwrap(), "--format", "json"])
        .output()
        .unwrap();
    assert!(sm_json.status.success());
    let mods: Vec<String> = serde_json::from_slice(&sm_json.stdout).unwrap();
    assert_eq!(mods, vec!["Alpha", "Sub.Beta"]);

    let sm_csv = Command::new(bin_path())
        .args(["suffix-modules", "--out-dir", unit_out.to_str().unwrap(), "--format", "csv"])
        .output()
        .unwrap();
    assert!(sm_csv.status.success());
    assert_eq!(String::from_utf8(sm_csv.stdout).unwrap().trim(), "Alpha,Sub.Beta");

    for bad_args in [
        &["import-artifacts", "--bogus"][..],
        &["suffix-modules", "--out-dir", unit_out.to_str().unwrap(), "--format", "xml"][..],
    ] {
        let bad = Command::new(bin_path()).args(bad_args).output().unwrap();
        assert_eq!(bad.status.code(), Some(i32::from(exit_code::POLICY_OR_USAGE)));
    }
}

#[test]
fn artifacts_rejects_regular_file_root_empty_stem_and_dot_in_stem() {
    let tmp = TempDir::new().unwrap();
    let reg = tmp.path().join("not_a_dir");
    fs::write(&reg, b"x").unwrap();

    let err = build_import_artifacts_map(std::slice::from_ref(&reg)).unwrap_err();
    assert!(matches!(err, MergeError::SealPolicy(_)), "got: {err:?}");
    assert!(err.to_string().contains("regular directory"), "got: {err}");

    let err = discover_suffix_modules(&reg).unwrap_err();
    assert!(matches!(err, MergeError::SealPolicy(_)), "got: {err:?}");

    let dot_olean_dir = tmp.path().join("dot_olean");
    fs::create_dir_all(&dot_olean_dir).unwrap();
    fs::write(dot_olean_dir.join(".olean"), b"x").unwrap();
    let err = build_import_artifacts_map(&[dot_olean_dir]).unwrap_err();
    assert!(matches!(err, MergeError::SealPolicy(_)), "got: {err:?}");
    assert!(err.to_string().contains("invalid Lean module path"), "got: {err}");

    let dot_stem_dir = tmp.path().join("dot_stem");
    fs::create_dir_all(&dot_stem_dir).unwrap();
    fs::write(dot_stem_dir.join("Foo.bar.olean"), b"x").unwrap();
    let err = discover_suffix_modules(&dot_stem_dir).unwrap_err();
    assert!(matches!(err, MergeError::SealPolicy(_)), "got: {err:?}");
    assert!(err.to_string().contains("invalid Lean module path"), "got: {err}");
}

#[test]
fn merge_error_unresolved_to_json_value_emits_structured_fields() {
    let err = MergeError::Unresolved {
        missing: vec!["Anneal.A".into(), "Nat.B".into()],
        non_sysroot_missing: vec!["Anneal.A".into()],
        supplement_invoked: true,
        detail: "2 unresolved constants".into(),
    };
    let v = err.to_json_value();
    assert_eq!(v["exit_code"], exit_code::UNRESOLVED_OR_CONFLICT);
    assert_eq!(v["missing_from_cache"], json!(["Anneal.A", "Nat.B"]));
    assert_eq!(v["non_sysroot_missing"], json!(["Anneal.A"]));
    assert_eq!(v["sysroot_supplement"], json!({ "invoked": true }));
    assert_eq!(v["detail"], "2 unresolved constants");
    assert_eq!(v["error"], "2 unresolved constants");

    let plain = MergeError::SealPolicy("bad seal".into()).to_json_value();
    assert_eq!(plain["exit_code"], exit_code::POLICY_OR_USAGE);
    assert!(plain.get("missing_from_cache").is_none());
}

fn sample_seal(chunk_max_raw_bytes: u64, zstd_sha: String, raw_sha: String) -> PrefixSealV2 {
    let top_hex = "a".repeat(64);
    PrefixSealV2 {
        schema_version: 2,
        toolchain: None,
        lean_version: None,
        prefix_ndjson_cache: PrefixNdjsonCache {
            file: None,
            chunk_max_raw_bytes,
            chunks: vec![PrefixChunkEntry {
                file: "chunk000.ndjson.zst".into(),
                zstd_sha256: zstd_sha,
                raw_sha256: raw_sha,
                zstd_bytes: 10,
                raw_bytes: 20,
            }],
            export_format_version: SUPPORTED_EXPORT_FORMAT_VERSION.into(),
            root_policy: None,
            zstd_sha256: top_hex.clone(),
            raw_sha256: top_hex,
            zstd_bytes: 10,
            raw_bytes: 20,
            prefix_module_count: None,
            root_count: None,
            decl_count: 1,
            decl_count_semantics: None,
            trusted: false,
        },
        sysroot_inventory: None,
    }
}

#[test]
fn seal_policy_hex_filename_directory_rejection_and_exact_cap_edges() {
    assert_eq!(MAX_CHUNK_RAW_BYTES, 128 * 1024 * 1024);
    let hex_ok = "0123456789abcdef".repeat(4);
    assert!(is_valid_sha256_hex(&hex_ok));
    assert!(!is_valid_sha256_hex(&"g".repeat(64)));
    assert!(!is_valid_sha256_hex(&"A".repeat(64)));
    assert!(!is_valid_sha256_hex("0123abcd"));

    let tmp = TempDir::new().unwrap();
    let dir = tmp.path().join("a_dir");
    fs::create_dir_all(&dir).unwrap();

    let err = sha256_regular_file(&dir).unwrap_err();
    assert!(matches!(err, MergeError::SealPolicy(_)), "got: {err:?}");
    assert!(err.to_string().contains("regular file"), "got: {err}");

    let err = load_and_validate_seal(&dir, None).unwrap_err();
    assert!(matches!(err, MergeError::SealPolicy(_)), "got: {err:?}");
    assert!(err.to_string().contains("symlinks are disallowed"), "got: {err}");

    assert!(validate_single_filename("chunk000.ndjson.zst", "chunks[0]").is_ok());
    for unsafe_name in ["", "foo/", "foo\\bar", ".", "..", "a/b"] {
        let err = validate_single_filename(unsafe_name, "chunks[0]").unwrap_err();
        assert!(matches!(err, MergeError::SealPolicy(_)), "{unsafe_name:?}: {err:?}");
    }

    let ok_seal = sample_seal(MAX_CHUNK_RAW_BYTES, hex_ok.clone(), hex_ok.clone());
    assert!(validate_seal_policy(&ok_seal).is_ok());

    let bad_raw_hex = sample_seal(MAX_CHUNK_RAW_BYTES, hex_ok.clone(), "bad".into());
    assert!(matches!(validate_seal_policy(&bad_raw_hex), Err(MergeError::SealPolicy(_))));

    let bad_zstd_hex = sample_seal(MAX_CHUNK_RAW_BYTES, "bad".into(), hex_ok.clone());
    assert!(matches!(validate_seal_policy(&bad_zstd_hex), Err(MergeError::SealPolicy(_))));

    let zero_cap = sample_seal(0, hex_ok.clone(), hex_ok.clone());
    let zero_err = validate_seal_policy(&zero_cap).unwrap_err();
    assert!(
        matches!(zero_err, MergeError::SealPolicy(_))
            && zero_err.to_string().contains("or is zero"),
        "expected zero-cap SealPolicy error, got: {zero_err}"
    );

    let over_cap = sample_seal(MAX_CHUNK_RAW_BYTES + 1, hex_ok.clone(), hex_ok);
    assert!(matches!(validate_seal_policy(&over_cap), Err(MergeError::SealPolicy(_))));
}
