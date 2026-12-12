// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit and edge-case tests for `seal` chunk policy and `pack_ndjson_chunks`.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    fs::{self, File},
    io::Write,
    path::Path,
};

use anneal_ndjson_merge::{
    MAX_CHUNK_RAW_BYTES, MergeError, PackChunksConfig, PrefixChunkEntry, PrefixNdjsonCache,
    PrefixSealV2, SUPPORTED_EXPORT_FORMAT_VERSION, load_and_validate_seal, pack_ndjson_chunks,
    validate_seal_policy,
};
use tempfile::TempDir;

fn write_exact_lines(path: &Path, lens: &[usize]) {
    let mut f = File::create(path).expect("create input stream");
    for (idx, &len) in lens.iter().enumerate() {
        let prefix = format!("{{\"k\":{idx},\"pad\":\"");
        let suffix = "\"}\n";
        assert!(len >= prefix.len() + suffix.len(), "line len {len} too short");
        let pad_len = len - prefix.len() - suffix.len();
        let line = format!("{prefix}{}{suffix}", "x".repeat(pad_len));
        assert_eq!(line.len(), len);
        f.write_all(line.as_bytes()).expect("write line");
    }
    f.flush().expect("flush input stream");
}

fn pack_cfg(
    input: &Path,
    out_dir: &Path,
    max_chunk_raw_bytes: u64,
    uncompressed: bool,
) -> PackChunksConfig {
    PackChunksConfig {
        input: input.to_path_buf(),
        out_dir: out_dir.to_path_buf(),
        max_chunk_raw_bytes,
        zstd_level: 3,
        uncompressed,
        toolchain: "test-tc".to_owned(),
        lean_version: "4.35.0".to_owned(),
        prefix_module_count: Some(2),
        root_count: Some(1),
    }
}

fn sample_raw_seal(chunk_max: u64, chunk_raw: u64, zstd_sha: &str, raw_sha: &str) -> PrefixSealV2 {
    PrefixSealV2 {
        schema_version: 2,
        toolchain: Some("test".to_owned()),
        lean_version: Some("4.35.0".to_owned()),
        prefix_ndjson_cache: PrefixNdjsonCache {
            file: None,
            chunk_max_raw_bytes: chunk_max,
            chunks: vec![PrefixChunkEntry {
                file: "part00.ndjson".to_owned(),
                zstd_sha256: zstd_sha.to_owned(),
                raw_sha256: raw_sha.to_owned(),
                zstd_bytes: chunk_raw,
                raw_bytes: chunk_raw,
            }],
            export_format_version: SUPPORTED_EXPORT_FORMAT_VERSION.to_owned(),
            root_policy: None,
            zstd_sha256: zstd_sha.to_owned(),
            raw_sha256: raw_sha.to_owned(),
            zstd_bytes: chunk_raw,
            raw_bytes: chunk_raw,
            prefix_module_count: None,
            root_count: None,
            decl_count: 0,
            decl_count_semantics: None,
            trusted: false,
        },
        sysroot_inventory: None,
    }
}

#[test]
fn seal_policy_exact_chunk_cap_and_raw_digest_mismatch() {
    let hex_a = "a".repeat(64);
    let hex_b = "b".repeat(64);

    // Exact equality `chunk.raw_bytes == chunk_max_raw_bytes` must pass.
    let valid = sample_raw_seal(100, 100, &hex_a, &hex_a);
    assert!(validate_seal_policy(&valid).is_ok());

    // Uncompressed `.ndjson` chunk with matching lengths but different
    // `zstd_sha256` and `raw_sha256` must fail closed.
    let mismatch = sample_raw_seal(100, 100, &hex_a, &hex_b);
    match validate_seal_policy(&mismatch) {
        Err(MergeError::SealPolicy(msg)) => {
            assert!(msg.contains("zstd_sha256 == raw_sha256"), "unexpected msg: {msg}");
        }
        other => panic!("expected SealPolicy error, got {other:?}"),
    }
}

#[test]
fn pack_chunks_rejects_dir_input_and_invalid_max_chunk_bounds() {
    let tmp = TempDir::new().expect("tempdir");
    let dir_input = tmp.path().join("dir_input");
    fs::create_dir_all(&dir_input).expect("create dir input");

    let out_dir_1 = tmp.path().join("out_dir_1");
    match pack_ndjson_chunks(&pack_cfg(&dir_input, &out_dir_1, 100, true)) {
        Err(MergeError::SealPolicy(msg)) => {
            assert!(msg.contains("must be a regular file"), "unexpected msg: {msg}");
        }
        other => panic!("expected SealPolicy for directory input, got {other:?}"),
    }

    let missing_input = tmp.path().join("unused.ndjson");
    match pack_ndjson_chunks(&pack_cfg(&missing_input, &tmp.path().join("out_zero"), 0, true)) {
        Err(MergeError::SealPolicy(msg)) => {
            assert!(msg.contains("must be in 1..="), "unexpected msg: {msg}");
        }
        other => panic!("expected SealPolicy for zero max_chunk_raw_bytes, got {other:?}"),
    }

    match pack_ndjson_chunks(&pack_cfg(
        &missing_input,
        &tmp.path().join("out_over"),
        MAX_CHUNK_RAW_BYTES + 1,
        true,
    )) {
        Err(MergeError::SealPolicy(msg)) => {
            assert!(msg.contains("must be in 1..="), "unexpected msg: {msg}");
        }
        other => panic!("expected SealPolicy for oversized max_chunk_raw_bytes, got {other:?}"),
    }

    // Exact upper cap `MAX_CHUNK_RAW_BYTES` must succeed.
    let small_in = tmp.path().join("small.ndjson");
    write_exact_lines(&small_in, &[32]);
    let out_cap = tmp.path().join("out_cap");
    let report = pack_ndjson_chunks(&pack_cfg(&small_in, &out_cap, MAX_CHUNK_RAW_BYTES, true))
        .expect("exact MAX_CHUNK_RAW_BYTES must be accepted");
    assert_eq!(report.n_chunks, 1);
    assert_eq!(report.raw_bytes, 32);
}

#[test]
fn pack_chunks_slack_increment_and_single_line_limit_edges() {
    let tmp = TempDir::new().expect("tempdir");

    // Exact single-line length == max_chunk_raw_bytes succeeds; +1 fails.
    let line_exact = tmp.path().join("exact_line.ndjson");
    write_exact_lines(&line_exact, &[100]);
    let rep_exact =
        pack_ndjson_chunks(&pack_cfg(&line_exact, &tmp.path().join("out_exact"), 100, true))
            .expect("exact line == max_chunk_raw_bytes must pass");
    assert_eq!(rep_exact.n_chunks, 1);
    assert_eq!(rep_exact.max_line_bytes, 100);

    let line_over = tmp.path().join("over_line.ndjson");
    write_exact_lines(&line_over, &[101]);
    match pack_ndjson_chunks(&pack_cfg(&line_over, &tmp.path().join("out_over_line"), 100, true)) {
        Err(MergeError::SealPolicy(msg)) => {
            assert!(msg.contains("exceeds max_chunk_raw_bytes"), "unexpected msg: {msg}");
        }
        other => panic!("expected SealPolicy for oversized line, got {other:?}"),
    }

    // Exact multiple with `n_chunks > 1` (`200B / 100 = 2`) increments to 3.
    let mult_200 = tmp.path().join("mult_200.ndjson");
    write_exact_lines(&mult_200, &[50, 50, 50, 50]);
    let out_200 = tmp.path().join("out_200");
    let rep_200 = pack_ndjson_chunks(&pack_cfg(&mult_200, &out_200, 100, true)).unwrap();
    let seal_200 = load_and_validate_seal(&rep_200.seal_path, Some(&rep_200.seal_sha256)).unwrap();
    let sizes_200: Vec<u64> =
        seal_200.seal.prefix_ndjson_cache.chunks.iter().map(|c| c.raw_bytes).collect();
    assert_eq!(sizes_200, vec![100, 50, 50]);

    // Single chunk exact fit (`100B / 100 = 1`) must NOT increment to 2.
    let exact_100 = tmp.path().join("exact_100.ndjson");
    write_exact_lines(&exact_100, &[50, 50]);
    let rep_100 =
        pack_ndjson_chunks(&pack_cfg(&exact_100, &tmp.path().join("out_100"), 100, true)).unwrap();
    assert_eq!(rep_100.n_chunks, 1);

    // Pre-write overflow triggers 3 chunks on [60, 60, 60] at max 100.
    let even_180 = tmp.path().join("even_180.ndjson");
    write_exact_lines(&even_180, &[60, 60, 60]);
    let out_180 = tmp.path().join("out_180");
    let rep_180 = pack_ndjson_chunks(&pack_cfg(&even_180, &out_180, 100, true)).unwrap();
    let seal_180 = load_and_validate_seal(&rep_180.seal_path, Some(&rep_180.seal_sha256)).unwrap();
    let sizes_180: Vec<u64> =
        seal_180.seal.prefix_ndjson_cache.chunks.iter().map(|c| c.raw_bytes).collect();
    assert_eq!(sizes_180, vec![60, 60, 60], "overflow triggers 3 chunks");

    // Non-exact multiple (`150B / 100 = 2, target = 75 != 100`) must stay 2
    // chunks (`[100, 50]`); an extra planned chunk yields `[50, 50, 50]`.
    let non_exact_150 = tmp.path().join("non_exact_150.ndjson");
    write_exact_lines(&non_exact_150, &[50, 50, 50]);
    let out_150 = tmp.path().join("out_150");
    let rep_150 = pack_ndjson_chunks(&pack_cfg(&non_exact_150, &out_150, 100, true)).unwrap();
    let seal_150 = load_and_validate_seal(&rep_150.seal_path, Some(&rep_150.seal_sha256)).unwrap();
    let sizes_150: Vec<u64> =
        seal_150.seal.prefix_ndjson_cache.chunks.iter().map(|c| c.raw_bytes).collect();
    assert_eq!(sizes_150, vec![100, 50]);

    // Non-overflow non-exact multiple (`180B`: 30 + 70 stays together -> 100).
    let stay_180 = tmp.path().join("stay_180.ndjson");
    write_exact_lines(&stay_180, &[30, 70, 80]);
    let out_stay = tmp.path().join("out_stay");
    let rep_stay = pack_ndjson_chunks(&pack_cfg(&stay_180, &out_stay, 100, true)).unwrap();
    let seal_stay =
        load_and_validate_seal(&rep_stay.seal_path, Some(&rep_stay.seal_sha256)).unwrap();
    let sizes_stay: Vec<u64> =
        seal_stay.seal.prefix_ndjson_cache.chunks.iter().map(|c| c.raw_bytes).collect();
    assert_eq!(sizes_stay, vec![100, 80]);
}

#[test]
fn pack_chunks_rollover_filenames_and_balanced_cut_point_guards() {
    let tmp = TempDir::new().expect("tempdir");

    // Pre-write overflow rollover advances `chunk_idx` cleanly (`part00..02`).
    let roll_in = tmp.path().join("roll.ndjson");
    write_exact_lines(&roll_in, &[60, 60, 60]);
    let out_roll = tmp.path().join("out_roll");
    let rep_roll = pack_ndjson_chunks(&pack_cfg(&roll_in, &out_roll, 100, false)).unwrap();
    let seal_roll =
        load_and_validate_seal(&rep_roll.seal_path, Some(&rep_roll.seal_sha256)).unwrap();
    let names_roll: Vec<&str> =
        seal_roll.seal.prefix_ndjson_cache.chunks.iter().map(|c| c.file.as_str()).collect();
    assert_eq!(
        names_roll,
        vec![
            "prefix_segment.part00.ndjson.zst",
            "prefix_segment.part01.ndjson.zst",
            "prefix_segment.part02.ndjson.zst",
        ]
    );

    // Exact cut-point equality and first-chunk target `[40, 50, 90]` (`180B`).
    let cut_in = tmp.path().join("cut.ndjson");
    write_exact_lines(&cut_in, &[40, 50, 90]);
    let out_cut = tmp.path().join("out_cut");
    let rep_cut = pack_ndjson_chunks(&pack_cfg(&cut_in, &out_cut, 100, false)).unwrap();
    let seal_cut = load_and_validate_seal(&rep_cut.seal_path, Some(&rep_cut.seal_sha256)).unwrap();
    let sizes_cut: Vec<u64> =
        seal_cut.seal.prefix_ndjson_cache.chunks.iter().map(|c| c.raw_bytes).collect();
    assert_eq!(sizes_cut, vec![90, 90]);

    // 3-chunk balanced cut `[90, 90, 20]` exercises intermediate cut math.
    let three_in = tmp.path().join("three.ndjson");
    write_exact_lines(&three_in, &[90, 90, 20]);
    let out_three = tmp.path().join("out_three");
    let rep_three = pack_ndjson_chunks(&pack_cfg(&three_in, &out_three, 100, true)).unwrap();
    let seal_three =
        load_and_validate_seal(&rep_three.seal_path, Some(&rep_three.seal_sha256)).unwrap();
    let sizes_three: Vec<u64> =
        seal_three.seal.prefix_ndjson_cache.chunks.iter().map(|c| c.raw_bytes).collect();
    assert_eq!(sizes_three, vec![90, 90, 20]);

    // `[100, 100]` sets `n_chunks = 3`: last line must NOT open `part02`.
    let eof_in = tmp.path().join("eof_two.ndjson");
    write_exact_lines(&eof_in, &[100, 100]);
    let out_eof = tmp.path().join("out_eof");
    let rep_eof = pack_ndjson_chunks(&pack_cfg(&eof_in, &out_eof, 100, true)).unwrap();
    assert_eq!(rep_eof.n_chunks, 2);
    let dir_entries: BTreeSet<String> = fs::read_dir(&out_eof)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    let expected: BTreeSet<String> = [
        "prefix-seal.json".to_owned(),
        "prefix_segment.part00.ndjson".to_owned(),
        "prefix_segment.part01.ndjson".to_owned(),
    ]
    .into_iter()
    .collect();
    assert_eq!(dir_entries, expected);
}
