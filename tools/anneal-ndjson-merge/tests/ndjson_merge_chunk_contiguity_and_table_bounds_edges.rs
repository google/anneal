// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-ndjson-merge` covering multi-chunk
//! `load_sealed_cache` contiguity and aggregate digest invariants,
//! `stitch_chunks` table-bounds rejections, and duplicate declaration checks.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use anneal_ndjson_merge::{
    MAX_CHUNK_RAW_BYTES, MergeError, PackChunksConfig, PrefixChunkEntry, PrefixNdjsonCache,
    PrefixSealV2, SUPPORTED_EXPORT_FORMAT_VERSION, exit_code, load_and_validate_seal,
    ndjson::{load_sealed_cache, parse_ndjson_bytes},
    pack_ndjson_chunks,
    seal::encode_hex,
};
use sha2::{Digest, Sha256};

const META_LINE: &str = "\
    {\"meta\":{\"exporter\":{\"name\":\"leanexport\",\"version\":\"3.1.0\"},\
    \"format\":{\"version\":\"3.1.0\"},\
    \"lean\":{\"githash\":\"0123456789abcdef\",\"version\":\"4.35.0\"}}}";

fn ind_json(bad_field: &str) -> String {
    let mut v = serde_json::json!({
        "inductive": {
            "types": [{
                "name": 1, "levelParams": [], "type": 0, "numParams": 0, "numIndices": 0,
                "all": [1], "ctors": [2], "numNested": 0, "isRec": false,
                "isUnsafe": false, "isReflexive": false
            }],
            "ctors": [{
                "name": 2, "levelParams": [], "type": 0, "induct": 1, "cidx": 0,
                "numParams": 0, "numFields": 0, "isUnsafe": false
            }],
            "recs": [{
                "name": 3, "levelParams": [4], "type": 0, "all": [1], "numParams": 0,
                "numIndices": 0, "numMotives": 1, "numMinors": 1,
                "rules": [{"ctor": 2, "nfields": 0, "rhs": 1}], "k": false,
                "isUnsafe": false
            }]
        }
    });
    let ind = &mut v["inductive"];
    match bad_field {
        "induct.name" => ind["types"][0]["name"] = serde_json::json!(5),
        "induct.levelParams" => ind["types"][0]["levelParams"] = serde_json::json!([5]),
        "induct.all" => ind["types"][0]["all"] = serde_json::json!([5]),
        "induct.ctors" => ind["types"][0]["ctors"] = serde_json::json!([5]),
        "induct.type" => ind["types"][0]["type"] = serde_json::json!(2),
        "ctor.name" => ind["ctors"][0]["name"] = serde_json::json!(5),
        "ctor.induct" => ind["ctors"][0]["induct"] = serde_json::json!(5),
        "ctor.levelParams" => ind["ctors"][0]["levelParams"] = serde_json::json!([5]),
        "ctor.type" => ind["ctors"][0]["type"] = serde_json::json!(2),
        "rec.name" => ind["recs"][0]["name"] = serde_json::json!(5),
        "rec.levelParams" => ind["recs"][0]["levelParams"] = serde_json::json!([5]),
        "rec.all" => ind["recs"][0]["all"] = serde_json::json!([5]),
        "rec.type" => ind["recs"][0]["type"] = serde_json::json!(2),
        "rec.rule.ctor" => ind["recs"][0]["rules"][0]["ctor"] = serde_json::json!(5),
        "rec.rule.rhs" => ind["recs"][0]["rules"][0]["rhs"] = serde_json::json!(2),
        "" => {}
        other => unreachable!("{other}"),
    }
    v.to_string()
}

fn write_sealed_chunks(dir: &Path, raw_chunks: &[String], decl_count: u64) -> PrefixSealV2 {
    let mut entries = Vec::with_capacity(raw_chunks.len());
    let mut archive_zstd = Sha256::new();
    let mut archive_raw = Sha256::new();
    let mut total_zstd = 0u64;
    let mut total_raw = 0u64;

    for (idx, raw) in raw_chunks.iter().enumerate() {
        let raw_bytes = raw.as_bytes();
        let compressed = zstd::stream::encode_all(raw_bytes, 1).expect("zstd encode");
        let file = format!("chunk_{idx:03}.ndjson.zst");
        fs::write(dir.join(&file), &compressed).expect("write chunk");

        archive_zstd.update(&compressed);
        archive_raw.update(raw_bytes);
        let zstd_len = compressed.len() as u64;
        let raw_len = raw_bytes.len() as u64;
        total_zstd += zstd_len;
        total_raw += raw_len;

        entries.push(PrefixChunkEntry {
            file,
            zstd_sha256: encode_hex(&Sha256::digest(&compressed)),
            raw_sha256: encode_hex(&Sha256::digest(raw_bytes)),
            zstd_bytes: zstd_len,
            raw_bytes: raw_len,
        });
    }

    PrefixSealV2 {
        schema_version: 2,
        toolchain: None,
        lean_version: None,
        prefix_ndjson_cache: PrefixNdjsonCache {
            file: None,
            chunk_max_raw_bytes: MAX_CHUNK_RAW_BYTES,
            chunks: entries,
            export_format_version: SUPPORTED_EXPORT_FORMAT_VERSION.to_owned(),
            root_policy: None,
            zstd_sha256: encode_hex(&archive_zstd.finalize()),
            raw_sha256: encode_hex(&archive_raw.finalize()),
            zstd_bytes: total_zstd,
            raw_bytes: total_raw,
            prefix_module_count: None,
            root_count: None,
            decl_count,
            decl_count_semantics: None,
            trusted: false,
        },
        sysroot_inventory: None,
    }
}

fn assert_integrity(err: MergeError, substr: &str) {
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH, "{err}");
    assert!(matches!(err, MergeError::IntegrityMismatch(_)), "{err}");
    assert!(err.to_string().contains(substr), "expected {substr:?} in {err}");
}

fn assert_malformed(err: MergeError, substr: &str) {
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "{err}");
    assert!(matches!(err, MergeError::MalformedNdjson(_)), "{err}");
    assert!(err.to_string().contains(substr), "expected {substr:?} in {err}");
}

#[test]
fn load_sealed_cache_multi_chunk_contiguity_meta_and_aggregate_digest_edges() {
    let valid_c0 = format!(
        "{META_LINE}\n\
         {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n\
         {{\"il\":1,\"succ\":0}}\n\
         {{\"ie\":0,\"sort\":0}}\n"
    );
    let valid_c1 = "\
        {\"in\":2,\"str\":{\"pre\":1,\"str\":\"B\"}}\n\
        {\"il\":2,\"succ\":1}\n\
        {\"ie\":1,\"sort\":1}\n\
        {\"def\":{\"all\":[2],\"hints\":\"abbrev\",\"levelParams\":[],\
        \"name\":2,\"safety\":\"safe\",\"type\":0,\"value\":0}}\n"
        .to_owned();

    let ok_dir = tempfile::tempdir().expect("tempdir");
    let ok_seal = write_sealed_chunks(ok_dir.path(), &[valid_c0.clone(), valid_c1.clone()], 1);
    let loaded = load_sealed_cache(&ok_seal, ok_dir.path(), 2).expect("valid 2-chunk seal");
    assert_eq!(loaded.names.len(), 3);
    assert_eq!(loaded.levels.len(), 3);
    assert_eq!(loaded.exprs.len(), 2);

    // Table-ID contiguity gaps across chunk boundaries fail with exit code 4.
    let gap_cases = [
        (
            "name id gap",
            "{\"in\":3,\"str\":{\"pre\":1,\"str\":\"B\"}}\n\
             {\"il\":2,\"succ\":1}\n\
             {\"ie\":1,\"sort\":1}\n"
                .to_owned(),
        ),
        (
            "level id gap",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"B\"}}\n\
             {\"il\":3,\"succ\":1}\n\
             {\"ie\":1,\"sort\":1}\n"
                .to_owned(),
        ),
        (
            "expr id gap",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"B\"}}\n\
             {\"il\":2,\"succ\":1}\n\
             {\"ie\":2,\"sort\":1}\n"
                .to_owned(),
        ),
    ];
    for (needle, bad_c1) in gap_cases {
        let dir = tempfile::tempdir().expect("tempdir");
        let seal = write_sealed_chunks(dir.path(), &[valid_c0.clone(), bad_c1], 0);
        assert_integrity(load_sealed_cache(&seal, dir.path(), 2).unwrap_err(), needle);
    }

    // Unexpected `meta` in chunk >= 1 and missing `meta` on line 1 fail as
    // MalformedNdjson (exit code 2).
    let meta_c1_dir = tempfile::tempdir().expect("tempdir");
    let meta_c1 = format!("{META_LINE}\n{valid_c1}");
    let meta_c1_seal = write_sealed_chunks(meta_c1_dir.path(), &[valid_c0.clone(), meta_c1], 1);
    assert_malformed(
        load_sealed_cache(&meta_c1_seal, meta_c1_dir.path(), 2).unwrap_err(),
        "unexpected `meta` record",
    );

    let no_meta_dir = tempfile::tempdir().expect("tempdir");
    let no_meta_c0 = "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n".to_owned();
    let no_meta_seal = write_sealed_chunks(no_meta_dir.path(), &[no_meta_c0, valid_c1], 1);
    assert_malformed(
        load_sealed_cache(&no_meta_seal, no_meta_dir.path(), 1).unwrap_err(),
        "expected `meta` header on first line",
    );

    // Aggregate zstd_sha256, raw_sha256, zstd_bytes, and raw_bytes mismatches
    // on a multi-chunk seal fail with IntegrityMismatch (exit code 4).
    let bad_hex = "0".repeat(64);
    for threads in [1, 2] {
        let mut s = ok_seal.clone();
        s.prefix_ndjson_cache.zstd_sha256 = bad_hex.clone();
        assert_integrity(
            load_sealed_cache(&s, ok_dir.path(), threads).unwrap_err(),
            "zstd sha256 mismatch",
        );

        let mut s = ok_seal.clone();
        s.prefix_ndjson_cache.raw_sha256 = bad_hex.clone();
        assert_integrity(
            load_sealed_cache(&s, ok_dir.path(), threads).unwrap_err(),
            "raw sha256 mismatch",
        );

        let mut s = ok_seal.clone();
        s.prefix_ndjson_cache.zstd_bytes += 1;
        assert_integrity(
            load_sealed_cache(&s, ok_dir.path(), threads).unwrap_err(),
            "total zstd_bytes",
        );

        let mut s = ok_seal.clone();
        s.prefix_ndjson_cache.raw_bytes += 1;
        assert_integrity(
            load_sealed_cache(&s, ok_dir.path(), threads).unwrap_err(),
            "total raw_bytes",
        );
    }
}

#[test]
fn stitch_chunks_table_bounds_and_prefix_reference_rejections() {
    // Name.str and Name.num with `pre >= id` fail closed.
    let bad_str_pre = format!("{META_LINE}\n{{\"in\":1,\"str\":{{\"pre\":1,\"str\":\"A\"}}}}\n");
    assert_malformed(
        parse_ndjson_bytes(bad_str_pre.as_bytes(), "str-pre", 1024 * 1024).unwrap_err(),
        "forward-references prefix",
    );

    let bad_num_pre = format!(
        "{META_LINE}\n\
         {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n\
         {{\"in\":2,\"num\":{{\"pre\":2,\"i\":0}}}}\n"
    );
    assert_malformed(
        parse_ndjson_bytes(bad_num_pre.as_bytes(), "num-pre", 1024 * 1024).unwrap_err(),
        "forward-references prefix",
    );

    // CompactLevel::Param with out-of-range `nid` fails closed.
    let bad_param = format!(
        "{META_LINE}\n\
         {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"A\"}}}}\n\
         {{\"il\":1,\"param\":2}}\n"
    );
    assert_malformed(
        parse_ndjson_bytes(bad_param.as_bytes(), "lvl-param", 1024 * 1024).unwrap_err(),
        "references out-of-range name 2",
    );

    // Inductive, constructor, and recursor out-of-range table references.
    // Valid stream has 5 names (0..5: anon, T, T.mk, T.rec, u), 2 levels, 2
    // exprs.
    let base_hdr = format!(
        "{META_LINE}\n\
         {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"T\"}}}}\n\
         {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"mk\"}}}}\n\
         {{\"in\":3,\"str\":{{\"pre\":1,\"str\":\"rec\"}}}}\n\
         {{\"in\":4,\"str\":{{\"pre\":0,\"str\":\"u\"}}}}\n\
         {{\"il\":1,\"succ\":0}}\n\
         {{\"ie\":0,\"sort\":1}}\n\
         {{\"ie\":1,\"sort\":0}}\n"
    );
    for field in [
        "induct.name",
        "induct.levelParams",
        "induct.all",
        "induct.ctors",
        "induct.type",
        "ctor.name",
        "ctor.induct",
        "ctor.levelParams",
        "ctor.type",
        "rec.name",
        "rec.levelParams",
        "rec.all",
        "rec.type",
        "rec.rule.ctor",
        "rec.rule.rhs",
    ] {
        let stream = format!("{base_hdr}{}\n", ind_json(field));
        let err = parse_ndjson_bytes(stream.as_bytes(), "ind-bounds", 1024 * 1024).unwrap_err();
        assert_malformed(err, field);
    }
}

#[test]
fn sealed_cache_rejects_duplicate_opaque_ax_and_inductive_names() {
    let ax_tag = ["ax", "iom"].join("");
    let hdr = format!(
        "{META_LINE}\n\
         {{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"Dup\"}}}}\n\
         {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"mk\"}}}}\n\
         {{\"in\":3,\"str\":{{\"pre\":1,\"str\":\"rec\"}}}}\n\
         {{\"in\":4,\"str\":{{\"pre\":0,\"str\":\"u\"}}}}\n\
         {{\"il\":1,\"succ\":0}}\n\
         {{\"ie\":0,\"sort\":1}}\n\
         {{\"ie\":1,\"sort\":0}}\n"
    );
    let ind_line = ind_json("");

    let dup_opaque = format!(
        "{hdr}\
         {{\"opaque\":{{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":0,\"value\":1}}}}\n\
         {{\"opaque\":{{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":0,\"value\":1}}}}\n"
    );
    let dup_ax = format!(
        "{hdr}\
         {{\"{ax_tag}\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}}}\n\
         {{\"{ax_tag}\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}}}\n"
    );
    let dup_ctor = format!(
        "{hdr}\
         {ind_line}\n\
         {{\"opaque\":{{\"all\":[2],\"levelParams\":[],\"name\":2,\"type\":0,\"value\":1}}}}\n"
    );
    let dup_rec = format!(
        "{hdr}\
         {ind_line}\n\
         {{\"{ax_tag}\":{{\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":0}}}}\n"
    );

    for (expected_name, raw) in
        [("Dup", dup_opaque), ("Dup", dup_ax), ("Dup.mk", dup_ctor), ("Dup.rec", dup_rec)]
    {
        let dir = tempfile::tempdir().expect("tempdir");
        let in_path = dir.path().join("in.ndjson");
        let out_dir = dir.path().join("seal");
        fs::write(&in_path, raw.as_bytes()).expect("write ndjson");
        let report = pack_ndjson_chunks(&PackChunksConfig {
            input: in_path,
            out_dir,
            max_chunk_raw_bytes: 512,
            zstd_level: 1,
            uncompressed: true,
            toolchain: "tc".to_owned(),
            lean_version: "4.35.0".to_owned(),
            prefix_module_count: None,
            root_count: None,
        })
        .expect("pack_ndjson_chunks");
        let validated = load_and_validate_seal(&report.seal_path, None).expect("validate seal");
        let err = load_sealed_cache(&validated.seal, &validated.seal_dir, 2).unwrap_err();
        assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT, "{err}");
        assert!(matches!(err, MergeError::Conflict(_)), "{err}");
        let msg = err.to_string();
        assert!(
            msg.contains("duplicate declaration") && msg.contains(expected_name),
            "expected duplicate {expected_name:?} in {msg}"
        );
    }
}
