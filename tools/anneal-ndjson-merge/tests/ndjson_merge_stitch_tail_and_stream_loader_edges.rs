// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use anneal_ndjson_merge::{
    MergeError, PrefixChunkEntry, PrefixNdjsonCache, PrefixSealV2, SUPPORTED_EXPORT_FORMAT_VERSION,
    exit_code,
    ndjson::{
        CompactExpr, MAX_NAME_BYTES, MAX_NAME_DEPTH, NdjsonSource, load_sealed_cache,
        load_single_stream, parse_ndjson_bytes,
    },
};
use sha2::{Digest, Sha256};
use tempfile::TempDir;

fn meta_line() -> String {
    format!(
        "{}{}",
        r#"{"meta":{"exporter":{"name":"leanexport","version":"3.1.0"},"#,
        r#""format":{"version":"3.1.0"},"lean":{"githash":"0123456789abcdef","version":"4.35.0"}}}"#
    )
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(64);
    for b in Sha256::digest(bytes) {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

fn write_sealed_chunks(
    dir: &Path,
    chunk_max_raw_bytes: u64,
    chunks_data: &[(&str, Vec<u8>, Vec<u8>)],
    decl_count: u64,
) -> PrefixSealV2 {
    let mut entries = Vec::with_capacity(chunks_data.len());
    let (mut all_zstd, mut all_raw) = (Vec::new(), Vec::new());
    for (file, raw, stored) in chunks_data {
        fs::write(dir.join(file), stored).unwrap();
        all_zstd.extend_from_slice(stored);
        all_raw.extend_from_slice(raw);
        entries.push(PrefixChunkEntry {
            file: (*file).to_owned(),
            zstd_sha256: sha256_hex(stored),
            raw_sha256: sha256_hex(raw),
            zstd_bytes: stored.len() as u64,
            raw_bytes: raw.len() as u64,
        });
    }
    PrefixSealV2 {
        schema_version: 2,
        toolchain: Some("test".to_owned()),
        lean_version: Some("4.35.0".to_owned()),
        prefix_ndjson_cache: PrefixNdjsonCache {
            file: None,
            chunk_max_raw_bytes,
            chunks: entries,
            export_format_version: SUPPORTED_EXPORT_FORMAT_VERSION.to_owned(),
            root_policy: None,
            zstd_sha256: sha256_hex(&all_zstd),
            raw_sha256: sha256_hex(&all_raw),
            zstd_bytes: all_zstd.len() as u64,
            raw_bytes: all_raw.len() as u64,
            prefix_module_count: Some(1),
            root_count: Some(1),
            decl_count,
            decl_count_semantics: None,
            trusted: false,
        },
        sysroot_inventory: None,
    }
}

fn zst_encode(raw: &[u8]) -> Vec<u8> {
    zstd::stream::encode_all(raw, 1).unwrap()
}

fn build_two_chunk_seal(
    root: &Path,
    sub: &str,
    max_raw: u64,
    zst: bool,
    c0: &[u8],
    c1: &[u8],
    decl_count: u64,
) -> (std::path::PathBuf, PrefixSealV2) {
    let dir = root.join(sub);
    fs::create_dir_all(&dir).unwrap();
    let (ext, s0, s1) = if zst {
        ("ndjson.zst", zst_encode(c0), zst_encode(c1))
    } else {
        ("ndjson", c0.to_vec(), c1.to_vec())
    };
    let seal = write_sealed_chunks(
        &dir,
        max_raw,
        &[(&format!("part00.{ext}"), c0.to_vec(), s0), (&format!("part01.{ext}"), c1.to_vec(), s1)],
        decl_count,
    );
    (dir, seal)
}

fn load_pair(root: &Path, sub: &str, c0: String, c1: String) -> NdjsonSource {
    let (dir, seal) = build_two_chunk_seal(root, sub, 4096, false, c0.as_bytes(), c1.as_bytes(), 0);
    load_sealed_cache(&seal, &dir, 1).unwrap()
}

#[test]
fn stitch_chunks_remaps_pool_offsets_independently() {
    let tmp = TempDir::new().unwrap();
    let meta = meta_line();

    // Case 1: us_offset > 0 while nat_offset == 0 and str_offset == 0.
    let c1_0 = format!(
        "{meta}\n{}\n{}\n{}\n",
        r#"{"in":1,"str":{"pre":0,"str":"A"}}"#,
        r#"{"il":1,"succ":0}"#,
        r#"{"const":{"name":1,"us":[0]},"ie":0}"#,
    );
    let c1_1 = format!(
        "{}\n{}\n",
        r#"{"const":{"name":1,"us":[1]},"ie":1}"#, r#"{"const":{"name":1,"us":[1,0]},"ie":2}"#,
    );
    let src1 = load_pair(tmp.path(), "us", c1_0, c1_1);
    assert_eq!(src1.const_us_pool, vec![0, 1, 1, 0]);
    assert_eq!(src1.exprs[0], CompactExpr::Const { name: 1, us_start: 0, us_len: 1 });
    assert_eq!(src1.exprs[1], CompactExpr::Const { name: 1, us_start: 1, us_len: 1 });
    assert_eq!(src1.exprs[2], CompactExpr::Const { name: 1, us_start: 2, us_len: 2 });

    // Case 2: nat_offset > 0 while us_offset == 0 and str_offset == 0.
    let src2 = load_pair(
        tmp.path(),
        "nat",
        format!("{meta}\n{{\"ie\":0,\"natVal\":\"10\"}}\n"),
        "{\"ie\":1,\"natVal\":\"20\"}\n{\"ie\":2,\"natVal\":\"30\"}\n".to_owned(),
    );
    assert_eq!(src2.exprs[0], CompactExpr::NatVal(0));
    assert_eq!(src2.exprs[1], CompactExpr::NatVal(1));
    assert_eq!(src2.exprs[2], CompactExpr::NatVal(2));
    assert_eq!(src2.nat_lits.iter().map(|s| &**s).collect::<Vec<_>>(), ["10", "20", "30"]);

    // Case 3: str_offset > 0 while us_offset == 0 and nat_offset == 0.
    let src3 = load_pair(
        tmp.path(),
        "str",
        format!("{meta}\n{{\"ie\":0,\"strVal\":\"a\"}}\n"),
        "{\"ie\":1,\"strVal\":\"b\"}\n{\"ie\":2,\"strVal\":\"c\"}\n".to_owned(),
    );
    assert_eq!(src3.exprs[0], CompactExpr::StrVal(0));
    assert_eq!(src3.exprs[1], CompactExpr::StrVal(1));
    assert_eq!(src3.exprs[2], CompactExpr::StrVal(2));
    assert_eq!(src3.str_lits.iter().map(|s| &**s).collect::<Vec<_>>(), ["a", "b", "c"]);
}

#[test]
fn stitch_chunks_name_depth_and_byte_caps() {
    let meta = meta_line();
    let build_chain = |depth: usize| -> Vec<u8> {
        let mut lines = vec![meta.clone()];
        for i in 1..=depth {
            let pre = i - 1;
            lines.push(format!(r#"{{"in":{i},"str":{{"pre":{pre},"str":"a"}}}}"#));
        }
        (lines.join("\n") + "\n").into_bytes()
    };

    let ok_depth = build_chain(MAX_NAME_DEPTH);
    let src = parse_ndjson_bytes(&ok_depth, "depth_ok", ok_depth.len() as u64).unwrap();
    assert_eq!(src.names.len(), MAX_NAME_DEPTH + 1);

    let bad_depth = build_chain(MAX_NAME_DEPTH + 1);
    let err = parse_ndjson_bytes(&bad_depth, "depth_bad", bad_depth.len() as u64).unwrap_err();
    assert!(matches!(err, MergeError::MalformedNdjson(_)), "got: {err:?}");
    assert!(err.to_string().contains("maximum depth"), "got: {err}");

    let exact_root = format!(
        "{meta}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{}\"}}}}\n",
        "x".repeat(MAX_NAME_BYTES)
    );
    assert!(parse_ndjson_bytes(exact_root.as_bytes(), "bytes_ok", 1024 * 1024).is_ok());

    let over_root = format!(
        "{meta}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{}\"}}}}\n",
        "x".repeat(MAX_NAME_BYTES + 1)
    );
    let err = parse_ndjson_bytes(over_root.as_bytes(), "bytes_bad", 1024 * 1024).unwrap_err();
    assert!(matches!(err, MergeError::MalformedNdjson(_)), "got: {err:?}");
    assert!(err.to_string().contains("maximum byte length"), "got: {err}");

    // 16375 + 1 + 8 == 16384 (ok) vs 16376 + 1 + 8 == 16385 (err) via Num.
    let num_line = r#"{"in":2,"num":{"i":10000000,"pre":1}}"#;
    let ok_num = format!(
        "{meta}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{}\"}}}}\n{num_line}\n",
        "p".repeat(MAX_NAME_BYTES - 9)
    );
    assert!(parse_ndjson_bytes(ok_num.as_bytes(), "num_ok", 1024 * 1024).is_ok());

    let over_num = format!(
        "{meta}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{}\"}}}}\n{num_line}\n",
        "p".repeat(MAX_NAME_BYTES - 8)
    );
    let err = parse_ndjson_bytes(over_num.as_bytes(), "num_bad", 1024 * 1024).unwrap_err();
    assert!(matches!(err, MergeError::MalformedNdjson(_)), "got: {err:?}");
    assert!(err.to_string().contains("maximum byte length"), "got: {err}");
}

#[test]
fn stitch_chunks_table_bounds_and_valid_const_levels() {
    let meta = meta_line();
    let a = r#"{"in":1,"str":{"pre":0,"str":"A"}}"#;
    let s0 = r#"{"ie":0,"sort":0}"#;
    let ok_stream = [
        meta.as_str(),
        a,
        r#"{"il":1,"succ":0}"#,
        r#"{"il":2,"param":1}"#,
        r#"{"const":{"name":1,"us":[0]},"ie":0}"#,
        r#"{"ie":1,"lam":{"binderInfo":"default","body":0,"name":1,"type":0}}"#,
        r#"{"ie":2,"proj":{"idx":0,"struct":0,"typeName":1}}"#,
        r#"{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}"#,
    ]
    .join("\n")
        + "\n";
    let src = parse_ndjson_bytes(ok_stream.as_bytes(), "ok", 64 * 1024).unwrap();
    assert_eq!(src.decls.len(), 1);

    let lam_oob = r#"{"ie":1,"lam":{"binderInfo":"default","body":0,"name":2,"type":0}}"#;
    let proj_oob = r#"{"ie":1,"proj":{"idx":0,"struct":0,"typeName":2}}"#;
    let d_name = r#"{"thm":{"all":[],"levelParams":[],"name":2,"type":0,"value":0}}"#;
    let d_type = r#"{"thm":{"all":[],"levelParams":[],"name":1,"type":1,"value":0}}"#;
    let cases: [(&str, Vec<&str>); 9] = [
        ("level_param_oob", vec![&meta, r#"{"il":1,"param":1}"#]),
        ("sort_oob", vec![&meta, r#"{"ie":0,"sort":1}"#]),
        ("const_us_oob", vec![&meta, a, r#"{"const":{"name":1,"us":[1]},"ie":0}"#]),
        (
            "const_us_slice",
            vec![
                &meta,
                a,
                r#"{"const":{"name":1,"us":[0]},"ie":0}"#,
                r#"{"const":{"name":1,"us":[99]},"ie":1}"#,
            ],
        ),
        ("const_name_oob", vec![&meta, a, r#"{"const":{"name":2,"us":[]},"ie":0}"#]),
        ("lam_name_oob", vec![&meta, a, s0, lam_oob]),
        ("proj_type_oob", vec![&meta, a, s0, proj_oob]),
        ("decl_name_oob", vec![&meta, a, s0, d_name]),
        ("decl_type_oob", vec![&meta, a, s0, d_type]),
    ];

    for (tag, lines) in cases {
        let raw = lines.join("\n") + "\n";
        let err = parse_ndjson_bytes(raw.as_bytes(), tag, 64 * 1024).unwrap_err();
        assert!(matches!(err, MergeError::MalformedNdjson(_)), "{tag}: {err:?}");
        assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "{tag}: {err}");
    }
}

#[test]
fn open_regular_no_symlink_rejects_directory_as_seal_policy() {
    let tmp = TempDir::new().unwrap();
    let err = load_single_stream(tmp.path(), None, "suffix", None).unwrap_err();
    assert!(matches!(err, MergeError::SealPolicy(_)), "got: {err:?}");
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE);
    assert!(err.to_string().contains("must be a regular file"), "got: {err}");

    let missing = tmp.path().join("missing.ndjson");
    let err_io = load_single_stream(&missing, None, "suffix", None).unwrap_err();
    assert!(matches!(err_io, MergeError::Io(_)), "got: {err_io:?}");
}

#[test]
fn verify_archive_digests_tail_exact_max_raw_and_digest_checks() {
    let tmp = TempDir::new().unwrap();
    let c0 = format!("{}\n", meta_line()).into_bytes();
    let c1_raw = [
        r#"{"in":1,"str":{"pre":0,"str":"Tail"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"ie":1,"strVal":"exact_tail_padding_to_exceed_header_size"}"#,
        r#"{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}"#,
    ]
    .join("\n")
        + "\n";
    let c1 = c1_raw.into_bytes();
    assert!(c1.len() > c0.len());
    let max_raw = c1.len() as u64;

    // 1. Compressed tail chunk with raw_bytes == chunk_max_raw_bytes.
    let (d_zst, s_zst) = build_two_chunk_seal(tmp.path(), "tail_zst", max_raw, true, &c0, &c1, 1);
    assert_eq!(load_sealed_cache(&s_zst, &d_zst, 2).unwrap().decls.len(), 1);

    // 2. Uncompressed tail chunk with raw_bytes == chunk_max_raw_bytes.
    let (d_raw, s_raw) = build_two_chunk_seal(tmp.path(), "tail_raw", max_raw, false, &c0, &c1, 1);
    assert_eq!(load_sealed_cache(&s_raw, &d_raw, 2).unwrap().decls.len(), 1);

    // 3. Compressed tail chunk strictly below chunk_max_raw_bytes.
    let (d_sub, s_sub) =
        build_two_chunk_seal(tmp.path(), "tail_sub", max_raw + 1024, true, &c0, &c1, 1);
    assert_eq!(load_sealed_cache(&s_sub, &d_sub, 2).unwrap().decls.len(), 1);

    // 4. Tail archive mismatch and missing chunk return IntegrityMismatch.
    let mut bad_arch = s_sub.clone();
    bad_arch.prefix_ndjson_cache.raw_sha256 = "0".repeat(64);
    let err_arch = load_sealed_cache(&bad_arch, &d_sub, 2).unwrap_err();
    assert!(matches!(err_arch, MergeError::IntegrityMismatch(_)), "got: {err_arch:?}");

    fs::remove_file(d_sub.join("part01.ndjson.zst")).unwrap();
    let err_miss = load_sealed_cache(&s_sub, &d_sub, 2).unwrap_err();
    assert!(matches!(err_miss, MergeError::IntegrityMismatch(_)), "got: {err_miss:?}");
}

#[test]
fn load_sealed_cache_five_chunks_two_threads() {
    let tmp = TempDir::new().unwrap();
    let dir = tmp.path().join("five");
    fs::create_dir_all(&dir).unwrap();
    let p4 = br#"{"thm":{"all":[1],"levelParams":[],"name":1,"type":0,"value":1}}"#.to_vec();
    let mut p4_nl = p4;
    p4_nl.push(b'\n');
    let parts = [
        ("part00.ndjson", format!("{}\n", meta_line()).into_bytes()),
        ("part01.ndjson", b"{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Five\"}}\n".to_vec()),
        ("part02.ndjson", b"{\"ie\":0,\"sort\":0}\n".to_vec()),
        ("part03.ndjson", b"{\"ie\":1,\"natVal\":\"7\"}\n".to_vec()),
        ("part04.ndjson", p4_nl),
    ];
    let chunks: Vec<(&str, Vec<u8>, Vec<u8>)> =
        parts.iter().map(|(f, b)| (*f, b.clone(), b.clone())).collect();
    let seal = write_sealed_chunks(&dir, 4096, &chunks, 1);
    let src = load_sealed_cache(&seal, &dir, 2).unwrap();
    assert_eq!(src.decls.len(), 1);
    assert_eq!(src.name_str(1), "Five");
}

#[test]
fn load_single_stream_role_and_parse_ndjson_bytes_caps() {
    let tmp = TempDir::new().unwrap();

    // Corrupt .ndjson.zst routes to IntegrityMismatch for "cache" and
    // MalformedNdjson for "suffix".
    let bad_zst = tmp.path().join("corrupt.ndjson.zst");
    fs::write(&bad_zst, b"not-a-valid-zstd-frame").unwrap();
    let err_cache = load_single_stream(&bad_zst, None, "cache", None).unwrap_err();
    assert!(matches!(err_cache, MergeError::IntegrityMismatch(_)), "got: {err_cache:?}");
    assert_eq!(err_cache.exit_code(), exit_code::INTEGRITY_MISMATCH);

    let err_suffix = load_single_stream(&bad_zst, None, "suffix", None).unwrap_err();
    assert!(matches!(err_suffix, MergeError::MalformedNdjson(_)), "got: {err_suffix:?}");
    assert_eq!(err_suffix.exit_code(), exit_code::POLICY_OR_USAGE);

    // Empty 0-byte .ndjson.zst also respects role distinction.
    let empty_zst = tmp.path().join("empty.ndjson.zst");
    fs::write(&empty_zst, b"").unwrap();
    let err_empty = load_single_stream(&empty_zst, None, "suffix", None).unwrap_err();
    assert!(matches!(err_empty, MergeError::MalformedNdjson(_)), "got: {err_empty:?}");

    // Corrupt >128 KiB .ndjson.zst drains past Decoder's internal buffer before
    // comparing expect_zstd_sha256, surfacing decode failure not hash mismatch.
    let raw = format!("{}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"S\"}}}}\n", meta_line());
    let mut corrupt_long = b"not-a-valid-zstd-frame".to_vec();
    corrupt_long.extend(vec![0u8; 256 * 1024]);
    let long_zst = tmp.path().join("corrupt_long.ndjson.zst");
    fs::write(&long_zst, &corrupt_long).unwrap();
    let long_sha = sha256_hex(&corrupt_long);
    let err_long = load_single_stream(&long_zst, Some(&long_sha), "cache", None).unwrap_err();
    assert!(matches!(err_long, MergeError::IntegrityMismatch(_)), "got: {err_long:?}");
    assert!(err_long.to_string().contains("stream decode failed"), "got: {err_long}");

    // parse_ndjson_bytes accepts exact max_raw_bytes and rejects len - 1.
    let bytes = raw.as_bytes();
    let src_exact = parse_ndjson_bytes(bytes, "supp", bytes.len() as u64).unwrap();
    assert_eq!(src_exact.name_str(1), "S");

    let err_over = parse_ndjson_bytes(bytes, "supp", (bytes.len() - 1) as u64).unwrap_err();
    assert!(matches!(err_over, MergeError::SupplementFailed(_)), "got: {err_over:?}");
    assert_eq!(err_over.exit_code(), exit_code::SUPPLEMENT_OR_IO);
}
