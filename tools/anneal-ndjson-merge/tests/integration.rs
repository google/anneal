// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit and negative-control integration tests for `anneal-ndjson-merge`.

use std::{
    fs,
    os::unix::fs::{PermissionsExt, symlink},
    path::{Path, PathBuf},
    process::Command,
};

use anneal_ndjson_merge::{
    MAX_CHUNK_RAW_BYTES, MergeConfig, MergeError, PackChunksConfig, PrefixInput, PrefixSealV2,
    SysrootSupplementConfig, build_import_artifacts_map, discover_suffix_modules, exit_code,
    merge_ndjson, ndjson::load_single_stream, pack_ndjson_chunks, sha256_regular_file,
};
use sha2::{Digest, Sha256};
use tempfile::TempDir;

const META_LINE: &str = r#"{"meta":{"exporter":{"name":"leanexport","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"0123456789abcdef","version":"4.35.0"}}}"#;

const OTHER_META_LINE: &str = r#"{"meta":{"exporter":{"name":"leanexport","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"fedcba9876543210","version":"4.35.0"}}}"#;

/// Build a rich synthetic prefix NDJSON stream containing:
/// - `Nat`, `Nat.zero`, `Nat.succ`, `Nat.rec` (inductive)
/// - `String`, `Char.ofNat`, `String.ofList` (axiom/defs)
/// - `Eq` (inductive)
/// - `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` (quot primitives)
/// - `Trusted.Model.f` (safe def), `Trusted.Model.opaqueHelper` (opaque without
///   `isUnsafe`)
/// - `Anneal.Helper.lem` (thm referencing `Trusted.Model.f`, `lam`, `forallE`,
///   `letE`, `mdata`, `proj`)
/// - `Anneal.Batch2.dep` (unreached initially, reachable via clean-sysroot
///   supplement)
/// - `Anneal.Unused.thm` (unreached decl excluded from slice)
fn build_prefix_ndjson() -> String {
    let lines = [
        META_LINE,
        // Names (1-based)
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"zero"}}"#,
        r#"{"in":3,"str":{"pre":1,"str":"succ"}}"#,
        r#"{"in":4,"str":{"pre":1,"str":"rec"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"Char"}}"#,
        r#"{"in":6,"str":{"pre":5,"str":"ofNat"}}"#,
        r#"{"in":7,"str":{"pre":0,"str":"String"}}"#,
        r#"{"in":8,"str":{"pre":7,"str":"ofList"}}"#,
        r#"{"in":9,"str":{"pre":0,"str":"Eq"}}"#,
        r#"{"in":10,"str":{"pre":9,"str":"refl"}}"#,
        r#"{"in":11,"str":{"pre":9,"str":"rec"}}"#,
        r#"{"in":12,"str":{"pre":0,"str":"Quot"}}"#,
        r#"{"in":13,"str":{"pre":12,"str":"mk"}}"#,
        r#"{"in":14,"str":{"pre":12,"str":"lift"}}"#,
        r#"{"in":15,"str":{"pre":12,"str":"ind"}}"#,
        r#"{"in":16,"str":{"pre":0,"str":"Trusted"}}"#,
        r#"{"in":17,"str":{"pre":16,"str":"Model"}}"#,
        r#"{"in":18,"str":{"pre":17,"str":"f"}}"#,
        r#"{"in":19,"str":{"pre":17,"str":"opaqueHelper"}}"#,
        r#"{"in":20,"str":{"pre":0,"str":"Anneal"}}"#,
        r#"{"in":21,"str":{"pre":20,"str":"Helper"}}"#,
        r#"{"in":22,"str":{"pre":21,"str":"lem"}}"#,
        r#"{"in":23,"str":{"pre":20,"str":"Batch2"}}"#,
        r#"{"in":24,"str":{"pre":23,"str":"dep"}}"#,
        r#"{"in":25,"str":{"pre":20,"str":"Unused"}}"#,
        r#"{"in":26,"str":{"pre":25,"str":"thm"}}"#,
        r#"{"in":27,"str":{"pre":0,"str":"x"}}"#,
        r#"{"in":28,"str":{"pre":0,"str":"u"}}"#,
        // Levels (1-based)
        r#"{"il":1,"succ":0}"#,
        r#"{"il":2,"param":28}"#,
        r#"{"il":3,"max":[1,2]}"#,
        r#"{"il":4,"imax":[0,1]}"#,
        // Exprs (0-based)
        r#"{"ie":0,"sort":1}"#,                   // Type 0
        r#"{"ie":1,"sort":0}"#,                   // Prop
        r#"{"const":{"name":1,"us":[]},"ie":2}"#, // Nat
        r#"{"bvar":0,"ie":3}"#,
        r#"{"forallE":{"binderInfo":"default","body":2,"name":27,"type":2},"ie":4}"#, // Nat -> Nat
        r#"{"ie":5,"lam":{"binderInfo":"default","body":3,"name":27,"type":2}}"#, // fun x : Nat => x
        r#"{"ie":6,"natVal":"42"}"#,
        r#"{"ie":7,"strVal":"ok"}"#,
        r#"{"ie":8,"letE":{"body":3,"name":27,"nondep":true,"type":2,"value":6}}"#,
        r#"{"ie":9,"mdata":{"data":{"k":"v"},"expr":5}}"#,
        r#"{"const":{"name":18,"us":[]},"ie":10}"#, // Trusted.Model.f
        r#"{"app":{"arg":6,"fn":10},"ie":11}"#,     // Trusted.Model.f 42
        r#"{"ie":12,"proj":{"idx":0,"struct":3,"typeName":1}}"#,
        r#"{"const":{"name":19,"us":[]},"ie":13}"#, // Trusted.Model.opaqueHelper
        r#"{"app":{"arg":13,"fn":10},"ie":14}"#,
        r#"{"const":{"name":12,"us":[]},"ie":15}"#, // Quot
        // Decls
        r#"{"inductive":{"ctors":[{"cidx":0,"induct":1,"isUnsafe":false,"levelParams":[],"name":2,"numFields":0,"numParams":0,"type":2},{"cidx":1,"induct":1,"isUnsafe":false,"levelParams":[],"name":3,"numFields":1,"numParams":0,"type":4}],"recs":[{"all":[1],"isUnsafe":false,"k":false,"levelParams":[28],"name":4,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":2,"nfields":0,"rhs":3},{"ctor":3,"nfields":1,"rhs":3}],"type":0}],"types":[{"all":[1],"ctors":[2,3],"isRec":true,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}"#,
        r#"{"def":{"all":[6],"hints":"abbrev","levelParams":[],"name":6,"safety":"safe","type":4,"value":5}}"#,
        r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":7,"type":0}}"#,
        r#"{"def":{"all":[8],"hints":{"regular":1},"levelParams":[],"name":8,"safety":"safe","type":4,"value":5}}"#,
        r#"{"inductive":{"ctors":[{"cidx":0,"induct":9,"isUnsafe":false,"levelParams":[28],"name":10,"numFields":0,"numParams":2,"type":1}],"recs":[{"all":[9],"isUnsafe":false,"k":true,"levelParams":[28],"name":11,"numIndices":1,"numMinors":1,"numMotives":1,"numParams":2,"rules":[{"ctor":10,"nfields":0,"rhs":3}],"type":1}],"types":[{"all":[9],"ctors":[10],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[28],"name":9,"numIndices":1,"numNested":0,"numParams":2,"type":1}]}}"#,
        r#"{"quot":{"kind":"type","levelParams":[28],"name":12,"type":0}}"#,
        r#"{"quot":{"kind":"ctor","levelParams":[28],"name":13,"type":0}}"#,
        r#"{"quot":{"kind":"lift","levelParams":[28],"name":14,"type":0}}"#,
        r#"{"quot":{"kind":"ind","levelParams":[28],"name":15,"type":1}}"#,
        r#"{"opaque":{"all":[19],"levelParams":[],"name":19,"type":2,"value":6}}"#,
        r#"{"def":{"all":[18],"hints":"opaque","levelParams":[],"name":18,"safety":"safe","type":4,"value":9}}"#,
        r#"{"thm":{"all":[22],"levelParams":[],"name":22,"type":1,"value":14}}"#,
        r#"{"def":{"all":[24],"hints":"abbrev","levelParams":[],"name":24,"safety":"safe","type":2,"value":6}}"#,
        r#"{"thm":{"all":[26],"levelParams":[],"name":26,"type":1,"value":8}}"#,
    ];
    format!("{}\n", lines.join("\n"))
}

/// Build a suffix NDJSON referencing `Anneal.Helper.lem`, `Quot`, `strVal`, and
/// a `lam` with a *different* cosmetic binder name (`y` instead of `x`) to test
/// Lean `Expr` `BEq` hash-consing across cache and suffix.
fn build_suffix_ndjson(extra_const: Option<(&str, &str)>, meta: &str) -> String {
    let mut lines = vec![
        meta.to_owned(),
        r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#.to_owned(),
        r#"{"in":2,"str":{"pre":1,"str":"Helper"}}"#.to_owned(),
        r#"{"in":3,"str":{"pre":2,"str":"lem"}}"#.to_owned(),
        r#"{"in":4,"str":{"pre":0,"str":"Proof"}}"#.to_owned(),
        r#"{"in":5,"str":{"pre":4,"str":"verify"}}"#.to_owned(),
        r#"{"in":6,"str":{"pre":0,"str":"Nat"}}"#.to_owned(),
        r#"{"in":7,"str":{"pre":0,"str":"y"}}"#.to_owned(),
        r#"{"in":8,"str":{"pre":0,"str":"Quot"}}"#.to_owned(),
    ];
    let mut next_in = 9u32;
    let extra_in = extra_const.map(|(root, leaf)| {
        let r = next_in;
        lines.push(format!(r#"{{"in":{r},"str":{{"pre":0,"str":"{root}"}}}}"#));
        next_in += 1;
        let l = next_in;
        lines.push(format!(r#"{{"in":{l},"str":{{"pre":{r},"str":"{leaf}"}}}}"#));
        l
    });
    lines.extend([
        r#"{"il":1,"succ":0}"#.to_owned(),
        r#"{"ie":0,"sort":0}"#.to_owned(),
        r#"{"const":{"name":3,"us":[]},"ie":1}"#.to_owned(),
        r#"{"const":{"name":6,"us":[]},"ie":2}"#.to_owned(),
        r#"{"bvar":0,"ie":3}"#.to_owned(),
        // Different cosmetic binder name `y` & `implicit` vs cache's `x` &
        // `default`: must hash-cons to the exact same output expr ID.
        r#"{"ie":4,"lam":{"binderInfo":"implicit","body":3,"name":7,"type":2}}"#.to_owned(),
        r#"{"ie":5,"strVal":"hello"}"#.to_owned(),
        r#"{"app":{"arg":4,"fn":1},"ie":6}"#.to_owned(),
        r#"{"app":{"arg":5,"fn":6},"ie":7}"#.to_owned(),
        r#"{"const":{"name":8,"us":[]},"ie":8}"#.to_owned(),
        r#"{"app":{"arg":8,"fn":7},"ie":9}"#.to_owned(),
    ]);
    let val_ie = if let Some(cid) = extra_in {
        lines.push(format!(r#"{{"const":{{"name":{cid},"us":[]}},"ie":10}}"#));
        lines.push(r#"{"app":{"arg":10,"fn":9},"ie":11}"#.to_owned());
        11
    } else {
        9
    };
    lines.push(format!(
        r#"{{"thm":{{"all":[5],"levelParams":[],"name":5,"type":0,"value":{val_ie}}}}}"#
    ));
    format!("{}\n", lines.join("\n"))
}

fn hex_sha256(bytes: &[u8]) -> String {
    let digest = Sha256::digest(bytes);
    let mut s = String::with_capacity(64);
    for b in digest {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn pack_test_seal(dir: &Path, uncompressed: bool) -> (PathBuf, String, usize) {
    let raw_path = dir.join("prefix_full.ndjson");
    fs::write(&raw_path, build_prefix_ndjson()).unwrap();
    let seal_dir = dir.join(if uncompressed { "seal_raw" } else { "seal_zst" });
    // Small chunk cap (1800 bytes) forces >= 3 balanced chunks over our
    // synthetic prefix.
    let report = pack_ndjson_chunks(&PackChunksConfig {
        input: raw_path,
        out_dir: seal_dir,
        max_chunk_raw_bytes: 1800,
        zstd_level: 3,
        uncompressed,
        toolchain: "test".to_owned(),
        lean_version: "4.35.0".to_owned(),
        prefix_module_count: Some(2),
        root_count: Some(5),
    })
    .unwrap();
    assert!(report.n_chunks >= 2, "expected multi-chunk split, got {}", report.n_chunks);
    (report.seal_path, report.seal_sha256, report.n_chunks)
}

fn bin_path() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_anneal-ndjson-merge"))
}

#[test]
fn chunked_zstd_and_uncompressed_merge_match_across_threads() {
    let tmp = TempDir::new().unwrap();
    let (seal_zst, seal_zst_sha, _) = pack_test_seal(tmp.path(), false);
    let (seal_raw, seal_raw_sha, _) = pack_test_seal(tmp.path(), true);

    let suffix_path = tmp.path().join("suffix.ndjson");
    fs::write(&suffix_path, build_suffix_ndjson(None, META_LINE)).unwrap();

    let out_t2 = tmp.path().join("out_t2.ndjson");
    let out_t1 = tmp.path().join("out_t1.ndjson");
    let out_raw = tmp.path().join("out_raw.ndjson");

    let st2 = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: seal_zst.clone(),
            expect_seal_sha256: Some(seal_zst_sha.clone()),
        },
        suffix_path: suffix_path.clone(),
        out_path: out_t2.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap();

    let st1 = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_zst, expect_seal_sha256: Some(seal_zst_sha) },
        suffix_path: suffix_path.clone(),
        out_path: out_t1.clone(),
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap();

    let st_raw = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_raw, expect_seal_sha256: Some(seal_raw_sha) },
        suffix_path,
        out_path: out_raw.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap();

    let b2 = fs::read(&out_t2).unwrap();
    let b1 = fs::read(&out_t1).unwrap();
    let br = fs::read(&out_raw).unwrap();
    assert_eq!(b2, b1, "2-thread and 1-thread merged streams must be byte-identical");
    assert_eq!(b2, br, "zstd-chunked and uncompressed-chunked outputs must be byte-identical");

    // Re-parse merged output with strict NDJSON parser and verify slice
    // membership.
    let merged = load_single_stream(&out_t2, None, "merged", None).unwrap();
    assert_eq!(merged.decls.len(), st2.out_decls);
    assert_eq!(st1.out_decls, st2.out_decls);
    assert_eq!(st_raw.out_decls, st2.out_decls);
    // Unreached `Anneal.Unused.thm` and `Anneal.Batch2.dep` must NOT be
    // emitted.
    assert!(
        !merged.decl_of.contains_key(&anneal_ndjson_merge::ndjson::CanonName::from_dotted(
            "Anneal.Unused.thm"
        ))
    );
    assert!(
        !merged.decl_of.contains_key(&anneal_ndjson_merge::ndjson::CanonName::from_dotted(
            "Anneal.Batch2.dep"
        ))
    );
    // Reached decls + implicit Quot/Eq/Nat/String/Char.ofNat/String.ofList
    // must be present.
    for req in [
        "Nat",
        "String",
        "Char.ofNat",
        "String.ofList",
        "Eq",
        "Quot",
        "Quot.mk",
        "Quot.lift",
        "Quot.ind",
        "Trusted.Model.opaqueHelper",
        "Trusted.Model.f",
        "Anneal.Helper.lem",
        "Proof.verify",
    ] {
        assert!(
            merged.decl_of.contains_key(&anneal_ndjson_merge::ndjson::CanonName::from_dotted(req)),
            "missing reached decl `{req}`"
        );
    }
    // Lean Expr BEq dedup must hit on the suffix's `lam` (binder `y` vs cache's
    // `x`).
    assert!(st2.expr_dedup_hits >= 1, "expected Expr BEq hash-cons dedup hit");
}

#[test]
fn negctl_one_byte_tamper_and_digest_and_order_swaps_exit_4() {
    let tmp = TempDir::new().unwrap();
    let (seal_path, _, _) = pack_test_seal(tmp.path(), false);
    let seal_dir = seal_path.parent().unwrap();
    let orig_seal: PrefixSealV2 =
        serde_json::from_str(&fs::read_to_string(&seal_path).unwrap()).unwrap();
    let suffix_path = tmp.path().join("suffix.ndjson");
    fs::write(&suffix_path, build_suffix_ndjson(None, META_LINE)).unwrap();

    // 1. 1-byte tamper in chunk 0 (keep original seal -> rc=4, no output).
    let c0_path = seal_dir.join(&orig_seal.prefix_ndjson_cache.chunks[0].file);
    let orig_c0 = fs::read(&c0_path).unwrap();
    let mut tampered = orig_c0.clone();
    let last = tampered.len() - 1;
    tampered[last] ^= 0x01;
    fs::write(&c0_path, &tampered).unwrap();

    let out_tamper = tmp.path().join("out_tamper.ndjson");
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_path.clone(), expect_seal_sha256: None },
        suffix_path: suffix_path.clone(),
        out_path: out_tamper.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(!out_tamper.exists());

    // Restore chunk 0 and test stale raw_sha256: update zstd_sha256 & archive
    // digest after recompressing modified raw bytes, leaving raw_sha256 stale.
    fs::write(&c0_path, &orig_c0).unwrap();
    let mut c0_raw = zstd::stream::decode_all(orig_c0.as_slice()).unwrap();
    // Flip a harmless character inside exporter name or a comment-equivalent
    // string literal.
    let pos = c0_raw.windows(10).position(|w| w == b"leanexport").unwrap();
    c0_raw[pos] = b'L';
    let c0_recomp = zstd::stream::encode_all(c0_raw.as_slice(), 3).unwrap();
    let nc3a2_dir = tmp.path().join("nc3a2");
    fs::create_dir_all(&nc3a2_dir).unwrap();
    let mut seal_3a2 = orig_seal.clone();
    let mut arch_hasher = Sha256::new();
    for (idx, c) in seal_3a2.prefix_ndjson_cache.chunks.iter_mut().enumerate() {
        let bytes =
            if idx == 0 { c0_recomp.clone() } else { fs::read(seal_dir.join(&c.file)).unwrap() };
        fs::write(nc3a2_dir.join(&c.file), &bytes).unwrap();
        arch_hasher.update(&bytes);
        if idx == 0 {
            c.zstd_bytes = bytes.len() as u64;
            c.zstd_sha256 = hex_sha256(&bytes);
        }
    }
    seal_3a2.prefix_ndjson_cache.zstd_bytes =
        seal_3a2.prefix_ndjson_cache.chunks.iter().map(|c| c.zstd_bytes).sum();
    seal_3a2.prefix_ndjson_cache.zstd_sha256 = hex_sha256(&arch_hasher.finalize());
    let seal_3a2_path = nc3a2_dir.join("prefix-seal.json");
    fs::write(&seal_3a2_path, serde_json::to_string_pretty(&seal_3a2).unwrap()).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_3a2_path, expect_seal_sha256: None },
        suffix_path: suffix_path.clone(),
        out_path: out_tamper.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(err.to_string().contains("raw sha256 mismatch"), "got: {err}");
    assert!(!out_tamper.exists());

    // 2. Chunk order swapped in seal (all per-chunk hashes valid -> rc=4
    // archive digest).
    let mut seal_swap = orig_seal.clone();
    seal_swap.prefix_ndjson_cache.chunks.reverse();
    let swap_seal_path = seal_dir.join("prefix-seal-swap.json");
    fs::write(&swap_seal_path, serde_json::to_string_pretty(&seal_swap).unwrap()).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: swap_seal_path, expect_seal_sha256: None },
        suffix_path: suffix_path.clone(),
        out_path: out_tamper.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(!out_tamper.exists());

    // 3. Missing prefix chunk -> rc=4.
    let miss_dir = tmp.path().join("missing_chunk");
    fs::create_dir_all(&miss_dir).unwrap();
    fs::copy(&seal_path, miss_dir.join("prefix-seal.json")).unwrap();
    // Copy only chunk 0, omit chunk 1.
    fs::copy(&c0_path, miss_dir.join(&orig_seal.prefix_ndjson_cache.chunks[0].file)).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: miss_dir.join("prefix-seal.json"),
            expect_seal_sha256: None,
        },
        suffix_path: suffix_path.clone(),
        out_path: out_tamper.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(!out_tamper.exists());

    // 4. Seal SHA-256 pin mismatch -> rc=4.
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: seal_path.clone(),
            expect_seal_sha256: Some("0".repeat(64)),
        },
        suffix_path: suffix_path.clone(),
        out_path: out_tamper.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);

    // 5. decl_count mismatch -> rc=4.
    let mut seal_bad_count = orig_seal;
    seal_bad_count.prefix_ndjson_cache.decl_count += 1;
    let bad_count_path = seal_dir.join("prefix-seal-badcount.json");
    fs::write(&bad_count_path, serde_json::to_string_pretty(&seal_bad_count).unwrap()).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: bad_count_path, expect_seal_sha256: None },
        suffix_path,
        out_path: out_tamper.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(!out_tamper.exists());
}

#[test]
fn negctl_seal_policy_cap_and_path_traversal_exit_2() {
    let tmp = TempDir::new().unwrap();
    let (seal_path, _, _) = pack_test_seal(tmp.path(), false);
    let seal_dir = seal_path.parent().unwrap();
    let orig_seal: PrefixSealV2 =
        serde_json::from_str(&fs::read_to_string(&seal_path).unwrap()).unwrap();
    let suffix_path = tmp.path().join("suffix.ndjson");
    fs::write(&suffix_path, build_suffix_ndjson(None, META_LINE)).unwrap();
    let out = tmp.path().join("out.ndjson");

    // chunk_max_raw_bytes > 128 MiB -> rc=2.
    let mut s1 = orig_seal.clone();
    s1.prefix_ndjson_cache.chunk_max_raw_bytes = MAX_CHUNK_RAW_BYTES + 1;
    let p1 = seal_dir.join("s_cap_over.json");
    fs::write(&p1, serde_json::to_string_pretty(&s1).unwrap()).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: p1, expect_seal_sha256: None },
        suffix_path: suffix_path.clone(),
        out_path: out.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE);

    // chunk raw_bytes > chunk_max_raw_bytes -> rc=2.
    let mut s2 = orig_seal.clone();
    s2.prefix_ndjson_cache.chunk_max_raw_bytes = 100;
    let p2 = seal_dir.join("s_chunk_over.json");
    fs::write(&p2, serde_json::to_string_pretty(&s2).unwrap()).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: p2, expect_seal_sha256: None },
        suffix_path: suffix_path.clone(),
        out_path: out.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE);

    // Path traversal in chunk filename -> rc=2.
    let mut s3 = orig_seal;
    s3.prefix_ndjson_cache.chunks[0].file = "../escape.ndjson.zst".to_owned();
    let p3 = seal_dir.join("s_escape.json");
    fs::write(&p3, serde_json::to_string_pretty(&s3).unwrap()).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: p3, expect_seal_sha256: None },
        suffix_path,
        out_path: out,
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE);
}

#[test]
fn negctl_duplicate_conflicting_decl_and_meta_mismatch_exit_3() {
    let tmp = TempDir::new().unwrap();
    let (seal_path, seal_sha, _) = pack_test_seal(tmp.path(), false);
    let out = tmp.path().join("out.ndjson");

    // 1. Suffix redeclares `Trusted.Model.f` with a DIFFERENT body (conflicting
    // duplicate).
    let conflict_suffix = [
        META_LINE,
        r#"{"in":1,"str":{"pre":0,"str":"Trusted"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"Model"}}"#,
        r#"{"in":3,"str":{"pre":2,"str":"f"}}"#,
        r#"{"in":4,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":5,"str":{"pre":0,"str":"x"}}"#,
        r#"{"const":{"name":4,"us":[]},"ie":0}"#,
        r#"{"forallE":{"binderInfo":"default","body":0,"name":5,"type":0},"ie":1}"#,
        r#"{"ie":2,"natVal":"999"}"#,
        r#"{"ie":3,"lam":{"binderInfo":"default","body":2,"name":5,"type":0}}"#,
        r#"{"def":{"all":[3],"hints":"opaque","levelParams":[],"name":3,"safety":"safe","type":1,"value":3}}"#,
    ]
    .join("\n")
        + "\n";
    let conflict_path = tmp.path().join("conflict_suffix.ndjson");
    fs::write(&conflict_path, conflict_suffix).unwrap();

    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: seal_path.clone(),
            expect_seal_sha256: Some(seal_sha.clone()),
        },
        suffix_path: conflict_path,
        out_path: out.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(matches!(err, MergeError::Conflict(_)));
    assert!(!out.exists());

    // 2. Meta mismatch between prefix cache and suffix -> rc=3.
    let bad_meta_suffix = tmp.path().join("bad_meta.ndjson");
    fs::write(&bad_meta_suffix, build_suffix_ndjson(None, OTHER_META_LINE)).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: seal_path.clone(),
            expect_seal_sha256: Some(seal_sha),
        },
        suffix_path: bad_meta_suffix,
        out_path: out.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(!out.exists());
}

fn write_mock_leanexport(script_path: &Path, body: &str) {
    fs::write(script_path, body).unwrap();
    let mut perms = fs::metadata(script_path).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(script_path, perms).unwrap();
}

#[test]
fn clean_sysroot_supplement_membership_overlap_and_lying_inventory() {
    let tmp = TempDir::new().unwrap();
    let (seal_path, seal_sha, _) = pack_test_seal(tmp.path(), false);
    let stdlib_dir = tmp.path().join("stdlib");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&stdlib_dir).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    // Inventory includes a non-Init-prefixed stdlib constant (`Nat.mul_div_le`)
    // AND deliberately omits `Init.Bogus`.
    let inv_path = tmp.path().join("sysroot_inventory.json");
    fs::write(
        &inv_path,
        r#"{"Nat.mul_div_le":"Init.Data.Nat.Div.Basic","Trans.trans":"Init.Prelude"}"#,
    )
    .unwrap();
    let (inv_sha, _) = sha256_regular_file(&inv_path).unwrap();

    // Supplement NDJSON returned by mock leanexport: defines `Nat.mul_div_le`
    // whose proof references `Anneal.Batch2.dep` (forcing Batch 2 cache
    // emission!).
    let supp_ndjson = [
        META_LINE,
        r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
        r#"{"in":2,"str":{"pre":1,"str":"mul_div_le"}}"#,
        r#"{"in":3,"str":{"pre":0,"str":"Anneal"}}"#,
        r#"{"in":4,"str":{"pre":3,"str":"Batch2"}}"#,
        r#"{"in":5,"str":{"pre":4,"str":"dep"}}"#,
        r#"{"ie":0,"sort":0}"#,
        r#"{"const":{"name":5,"us":[]},"ie":1}"#,
        r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":1}}"#,
    ]
    .join("\n")
        + "\n";
    let supp_fixture = tmp.path().join("supp_payload.ndjson");
    fs::write(&supp_fixture, &supp_ndjson).unwrap();

    let invoked_marker = tmp.path().join("leanexport_invoked.txt");
    let mock_le = bin_dir.join("leanexport");
    write_mock_leanexport(
        &mock_le,
        &format!(
            "#!/bin/sh\nset -eu\n\
             printf '%s|%s|%s\\n' \"$LEAN_PATH\" \"$PATH\" \"$*\" > \"{}\"\n\
             if [ \"$LEAN_PATH\" != \"{}\" ]; then echo bad LEAN_PATH >&2; exit 9; fi\n\
             if [ \"$PATH\" != \"{}\" ]; then echo bad PATH >&2; exit 9; fi\n\
             if [ -n \"${{ANNEAL_AMBIENT_LEAK:-}}\" ]; then echo env not cleared >&2; exit 9; fi\n\
             while IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"{}\"\n",
            invoked_marker.display(),
            fs::canonicalize(&stdlib_dir).unwrap().display(),
            fs::canonicalize(&bin_dir).unwrap().display(),
            supp_fixture.display(),
        ),
    );

    // 1. Positive path: `Nat.mul_div_le` (NOT Init.*-prefixed!) triggers
    // supplement, pulls in Batch-2 cache decl `Anneal.Batch2.dep` BEFORE
    // `Nat.mul_div_le`.
    let suf_nat = tmp.path().join("suffix_nat_supp.ndjson");
    fs::write(&suf_nat, build_suffix_ndjson(Some(("Nat", "mul_div_le")), META_LINE)).unwrap();
    let out_ok = tmp.path().join("merged_supp.ndjson");
    let st = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: seal_path.clone(),
            expect_seal_sha256: Some(seal_sha.clone()),
        },
        suffix_path: suf_nat.clone(),
        out_path: out_ok.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path.clone(),
            expect_inventory_sha256: Some(inv_sha.clone()),
            leanexport_bin: mock_le.clone(),
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap();
    assert!(st.sysroot_supplement.invoked);
    assert_eq!(st.sysroot_supplement.requested_names, vec!["Nat.mul_div_le"]);
    assert_eq!(st.sysroot_supplement.requested_modules, vec!["Init.Data.Nat.Div.Basic"]);
    assert_eq!(st.sysroot_supplement.batch2_cache_emitted, 1);
    assert_eq!(st.sysroot_supplement.supp_emitted, 1);
    assert!(invoked_marker.exists());

    // Verify declaration ordering: `Anneal.Batch2.dep` MUST precede
    // `Nat.mul_div_le`, which MUST precede `Proof.verify`.
    let merged = load_single_stream(&out_ok, None, "merged_supp", None).unwrap();
    let idx_b2 =
        merged.decl_of[&anneal_ndjson_merge::ndjson::CanonName::from_dotted("Anneal.Batch2.dep")];
    let idx_sup =
        merged.decl_of[&anneal_ndjson_merge::ndjson::CanonName::from_dotted("Nat.mul_div_le")];
    let idx_ver =
        merged.decl_of[&anneal_ndjson_merge::ndjson::CanonName::from_dotted("Proof.verify")];
    assert!(idx_b2 < idx_sup && idx_sup < idx_ver);

    // 2. `--no-supp` rejects `Nat.mul_div_le` with rc=3 without invoking
    // leanexport.
    fs::remove_file(&invoked_marker).unwrap();
    let out_nosupp = tmp.path().join("out_nosupp.ndjson");
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: seal_path.clone(),
            expect_seal_sha256: Some(seal_sha.clone()),
        },
        suffix_path: suf_nat,
        out_path: out_nosupp.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path.clone(),
            expect_inventory_sha256: Some(inv_sha.clone()),
            leanexport_bin: mock_le.clone(),
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: true,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(!invoked_marker.exists());
    assert!(!out_nosupp.exists());

    // 3. `Init.Bogus` (Init-prefixed but NOT in inventory!) fails closed rc=3
    //    WITHOUT spawning leanexport.
    let suf_bogus = tmp.path().join("suffix_init_bogus.ndjson");
    fs::write(&suf_bogus, build_suffix_ndjson(Some(("Init", "Bogus")), META_LINE)).unwrap();
    let out_bogus = tmp.path().join("out_bogus.ndjson");
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: seal_path.clone(),
            expect_seal_sha256: Some(seal_sha.clone()),
        },
        suffix_path: suf_bogus.clone(),
        out_path: out_bogus.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path,
            expect_inventory_sha256: Some(inv_sha),
            leanexport_bin: mock_le.clone(),
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(!invoked_marker.exists(), "leanexport must NOT be spawned for non-sysroot Init.Bogus");
    assert!(!out_bogus.exists());

    // 4. Lying inventory (`Init.Bogus -> Init.Core`) where mock leanexport
    // exits 0 and silently omits `Init.Bogus` -> post-supplement re-walk
    // catches it (rc=3, no output).
    let lying_inv = tmp.path().join("lying_inventory.json");
    fs::write(&lying_inv, r#"{"Init.Bogus":"Init.Core"}"#).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: seal_path.clone(),
            expect_seal_sha256: Some(seal_sha.clone()),
        },
        suffix_path: suf_bogus.clone(),
        out_path: out_bogus.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: lying_inv.clone(),
            expect_inventory_sha256: None,
            leanexport_bin: mock_le,
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(
        invoked_marker.exists(),
        "lying inventory should invoke leanexport then fail post-recheck"
    );
    assert!(
        !out_bogus.exists(),
        "partial output must be removed on post-supplement re-walk failure"
    );

    // 5. Failing leanexport (rc != 0) -> rc=5, no output file left on disk.
    let failing_le = bin_dir.join("leanexport_fail");
    write_mock_leanexport(&failing_le, "#!/bin/sh\necho boom >&2\nexit 1\n");
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path, expect_seal_sha256: Some(seal_sha) },
        suffix_path: suf_bogus,
        out_path: out_bogus.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: lying_inv,
            expect_inventory_sha256: None,
            leanexport_bin: failing_le,
            stdlib_dir,
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::SUPPLEMENT_OR_IO);
    assert!(!out_bogus.exists());
}

#[test]
fn import_artifacts_and_normative_rglob_suffix_modules_and_symlink_rejection() {
    let tmp = TempDir::new().unwrap();
    let unit_out = tmp.path().join("unit_out");
    let sdk = tmp.path().join("compile_sdk");
    fs::create_dir_all(unit_out.join("Captured")).unwrap();
    fs::create_dir_all(unit_out.join("Proof")).unwrap();
    fs::create_dir_all(sdk.join("Anneal/MirWp")).unwrap();
    fs::create_dir_all(sdk.join("Trusted")).unwrap();

    // Unit outputs including nested shards (`Captured.Shard_000`,
    // `Proof.IdTree`), with full positional prefix `.olean` -> `.olean.server`
    // -> `.olean.private`.
    for rel in [
        "Captured.olean",
        "Captured.olean.server",
        "Captured.olean.private",
        "Captured/Shard_000.olean",
        "Captured/Shard_000.olean.server",
        "Captured/Shard_000.olean.private",
        "Expected.olean",
        "Proof.olean",
        "Proof.olean.server",
        "Proof.olean.private",
        "Proof/IdTree.olean",
        "Proof/IdTree.olean.server",
        "Proof/IdTree.olean.private",
        "Spec.olean",
    ] {
        fs::write(unit_out.join(rel), b"x").unwrap();
    }
    // Compile SDK: Anneal has NO `.olean.private`, Trusted keeps
    // `.olean.server` + `.olean.private` + `.ir.sig` + `.ir`.
    for rel in [
        "Anneal/MirWp/Core.olean",
        "Anneal/MirWp/Core.olean.server",
        "Trusted/MirAst.olean",
        "Trusted/MirAst.olean.server",
        "Trusted/MirAst.olean.private",
        "Trusted/MirAst.ir.sig",
        "Trusted/MirAst.ir",
        // Duplicate module also in unit_out -> unit_out must win by precedence.
        "Spec.olean",
    ] {
        fs::write(sdk.join(rel), b"x").unwrap();
    }

    let mods = discover_suffix_modules(&unit_out).unwrap();
    assert_eq!(
        mods,
        vec!["Captured", "Captured.Shard_000", "Expected", "Proof", "Proof.IdTree", "Spec",]
    );

    let arts = build_import_artifacts_map(&[unit_out.clone(), sdk.clone()]).unwrap();
    let anneal = arts.iter().find(|e| e.module == "Anneal.MirWp.Core").unwrap();
    assert_eq!(anneal.olean_parts.len(), 2);
    assert!(anneal.olean_parts.iter().all(|p| !p.to_string_lossy().ends_with(".olean.private")));

    let trusted = arts.iter().find(|e| e.module == "Trusted.MirAst").unwrap();
    assert_eq!(trusted.olean_parts.len(), 3);
    assert_eq!(trusted.ir_parts.len(), 2);

    let spec = arts.iter().find(|e| e.module == "Spec").unwrap();
    assert!(spec.olean_parts[0].starts_with(&unit_out), "first search root must win");

    // Orphaned `.olean.private` without `.olean.server` fails closed (rc=2).
    let orphan_priv = tmp.path().join("orphan_priv");
    fs::create_dir_all(&orphan_priv).unwrap();
    fs::write(orphan_priv.join("Bad.olean"), b"x").unwrap();
    fs::write(orphan_priv.join("Bad.olean.private"), b"x").unwrap();
    let err = build_import_artifacts_map(&[orphan_priv]).unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "got: {err}");

    // Orphaned `.ir` without `.ir.sig` fails closed (rc=2).
    let orphan_ir = tmp.path().join("orphan_ir");
    fs::create_dir_all(&orphan_ir).unwrap();
    fs::write(orphan_ir.join("BadIr.olean"), b"x").unwrap();
    fs::write(orphan_ir.join("BadIr.ir"), b"x").unwrap();
    let err = build_import_artifacts_map(&[orphan_ir]).unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "got: {err}");

    // Symlink inside unit_out must fail closed (rc=2).
    symlink(unit_out.join("Spec.olean"), unit_out.join("Evil.olean")).unwrap();
    let err = discover_suffix_modules(&unit_out).unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE);
}

#[test]
fn cli_end_to_end_exit_codes_and_json_outputs() {
    let tmp = TempDir::new().unwrap();
    let raw_path = tmp.path().join("prefix.ndjson");
    fs::write(&raw_path, build_prefix_ndjson()).unwrap();
    let seal_dir = tmp.path().join("packed");

    // 1. `pack-chunks`
    let pack = Command::new(bin_path())
        .args([
            "pack-chunks",
            "--input",
            raw_path.to_str().unwrap(),
            "--out-dir",
            seal_dir.to_str().unwrap(),
            "--max-chunk-raw-bytes",
            "1800",
        ])
        .output()
        .unwrap();
    assert!(pack.status.success(), "stderr: {}", String::from_utf8_lossy(&pack.stderr));
    let pack_json: serde_json::Value = serde_json::from_slice(&pack.stdout).unwrap();
    let seal_sha = pack_json["seal_sha256"].as_str().unwrap().to_owned();

    // 2. `merge` happy path
    let suffix_path = tmp.path().join("suffix.ndjson");
    fs::write(&suffix_path, build_suffix_ndjson(None, META_LINE)).unwrap();
    let out_path = tmp.path().join("merged.ndjson");
    let merge = Command::new(bin_path())
        .args([
            "--seal",
            seal_dir.join("prefix-seal.json").to_str().unwrap(),
            "--expect-seal-sha256",
            &seal_sha,
            "--suffix",
            suffix_path.to_str().unwrap(),
            "--out",
            out_path.to_str().unwrap(),
            "--threads",
            "2",
        ])
        .output()
        .unwrap();
    assert!(merge.status.success(), "stderr: {}", String::from_utf8_lossy(&merge.stderr));
    let st: serde_json::Value = serde_json::from_slice(&merge.stdout).unwrap();
    assert_eq!(st["threads"], 2);
    assert!(st["out_decls"].as_u64().unwrap() >= 10);

    // 3. `merge` bad seal digest -> exit code 4 with JSON error payload.
    let bad = Command::new(bin_path())
        .args([
            "--seal",
            seal_dir.join("prefix-seal.json").to_str().unwrap(),
            "--expect-seal-sha256",
            &"f".repeat(64),
            "--suffix",
            suffix_path.to_str().unwrap(),
            "--out",
            tmp.path().join("never.ndjson").to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_eq!(bad.status.code(), Some(i32::from(exit_code::INTEGRITY_MISMATCH)));
    let bad_json: serde_json::Value = serde_json::from_slice(&bad.stdout).unwrap();
    assert_eq!(bad_json["exit_code"], exit_code::INTEGRITY_MISMATCH);
    assert!(!tmp.path().join("never.ndjson").exists());
}

#[test]
fn single_file_cache_drop_decl_symlink_and_identical_overlap() {
    let tmp = TempDir::new().unwrap();
    let cache_raw = tmp.path().join("prefix.ndjson");
    let prefix_txt = build_prefix_ndjson();
    fs::write(&cache_raw, &prefix_txt).unwrap();
    let cache_zst = tmp.path().join("prefix.ndjson.zst");
    let zst_bytes = zstd::stream::encode_all(prefix_txt.as_bytes(), 3).unwrap();
    fs::write(&cache_zst, &zst_bytes).unwrap();
    let zst_sha = hex_sha256(&zst_bytes);

    let suffix_path = tmp.path().join("suffix.ndjson");
    fs::write(&suffix_path, build_suffix_ndjson(None, META_LINE)).unwrap();

    // 1. Single-file `.ndjson.zst` `--cache` with `--drop-decl` omits reached
    // prefix decl.
    let out_drop = tmp.path().join("out_drop.ndjson");
    let st = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile {
            cache_path: cache_zst.clone(),
            expect_zstd_sha256: Some(zst_sha),
        },
        suffix_path: suffix_path.clone(),
        out_path: out_drop.clone(),
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: vec!["Anneal.Helper.lem".to_owned()],
    })
    .unwrap();
    assert_eq!(st.dropped, vec!["Anneal.Helper.lem"]);
    let merged = load_single_stream(&out_drop, None, "dropped", None).unwrap();
    assert!(
        !merged.decl_of.contains_key(&anneal_ndjson_merge::ndjson::CanonName::from_dotted(
            "Anneal.Helper.lem"
        ))
    );

    // 2. `--expect-zstd-sha256` mismatch -> rc=4.
    let out_bad = tmp.path().join("out_bad.ndjson");
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile {
            cache_path: cache_zst,
            expect_zstd_sha256: Some("a".repeat(64)),
        },
        suffix_path: suffix_path.clone(),
        out_path: out_bad.clone(),
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(!out_bad.exists());

    // 3. Symlink on `--suffix` -> rc=2.
    let sym_suffix = tmp.path().join("sym_suffix.ndjson");
    symlink(&suffix_path, &sym_suffix).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: cache_raw.clone(), expect_zstd_sha256: None },
        suffix_path: sym_suffix,
        out_path: out_bad.clone(),
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE);

    // 4. Duplicate declaration inside suffix -> rc=3.
    let dup_suffix = tmp.path().join("dup_suffix.ndjson");
    fs::write(
        &dup_suffix,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"dup"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: cache_raw.clone(), expect_zstd_sha256: None },
        suffix_path: dup_suffix,
        out_path: out_bad.clone(),
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);

    // 5. Identical overlapping declaration between prefix cache and suffix ->
    // deduped cleanly.
    let overlap_suffix = tmp.path().join("overlap_suffix.ndjson");
    fs::write(
        &overlap_suffix,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Trusted"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Model"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"opaqueHelper"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"const":{"name":4,"us":[]},"ie":0}"#,
            r#"{"ie":1,"natVal":"42"}"#,
            r#"{"opaque":{"all":[3],"isUnsafe":false,"levelParams":[],"name":3,"type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let out_ov = tmp.path().join("out_ov.ndjson");
    let st = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: cache_raw, expect_zstd_sha256: None },
        suffix_path: overlap_suffix,
        out_path: out_ov.clone(),
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap();
    assert_eq!(st.suffix_dedup_identical, 1);
    assert_eq!(st.suffix_emitted, 0);
    assert!(out_ov.exists());
}

#[test]
fn negctl_multichunk_symlink_and_stale_top_raw_sha256() {
    let tmp = TempDir::new().unwrap();
    let (seal_path, _, n_chunks) = pack_test_seal(tmp.path(), false);
    assert!(n_chunks >= 2);
    let seal_dir = seal_path.parent().unwrap();
    let orig_seal: PrefixSealV2 =
        serde_json::from_str(&fs::read_to_string(&seal_path).unwrap()).unwrap();
    let suffix_path = tmp.path().join("suffix.ndjson");
    fs::write(&suffix_path, build_suffix_ndjson(None, META_LINE)).unwrap();
    let out = tmp.path().join("out.ndjson");

    // 1. Multi-chunk seal with ONLY top-level `raw_sha256` tampered -> rc=4
    // under both threads=2 and threads=1.
    let mut bad_raw = orig_seal.clone();
    bad_raw.prefix_ndjson_cache.raw_sha256 = "0".repeat(64);
    let bad_raw_seal = seal_dir.join("seal_bad_top_raw.json");
    fs::write(&bad_raw_seal, serde_json::to_string_pretty(&bad_raw).unwrap()).unwrap();
    for threads in [2, 1] {
        let err = merge_ndjson(&MergeConfig {
            prefix: PrefixInput::Seal { seal_path: bad_raw_seal.clone(), expect_seal_sha256: None },
            suffix_path: suffix_path.clone(),
            out_path: out.clone(),
            supplement: None,
            no_supp: false,
            threads,
            drop_decls: Vec::new(),
        })
        .unwrap_err();
        assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);
        assert!(err.to_string().contains("raw sha256 mismatch"), "got: {err}");
        assert!(!out.exists());
    }

    // 2. Multi-chunk seal with chunk 1 replaced by a symlink under threads=2 ->
    // fails closed with rc=2 (SealPolicy) and never hangs.
    let sym_dir = tmp.path().join("sym_seal_dir");
    fs::create_dir_all(&sym_dir).unwrap();
    fs::copy(&seal_path, sym_dir.join("prefix-seal.json")).unwrap();
    for (idx, c) in orig_seal.prefix_ndjson_cache.chunks.iter().enumerate() {
        let src = seal_dir.join(&c.file);
        let dst = sym_dir.join(&c.file);
        if idx == 1 {
            symlink(&src, &dst).unwrap();
        } else {
            fs::copy(&src, &dst).unwrap();
        }
    }
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal {
            seal_path: sym_dir.join("prefix-seal.json"),
            expect_seal_sha256: None,
        },
        suffix_path,
        out_path: out.clone(),
        supplement: None,
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE);
    assert!(!out.exists());
}

#[test]
fn negctl_cache_dep_on_suffix_rejected_and_deferred_cache_topo_order() {
    let tmp = TempDir::new().unwrap();
    let stdlib_dir = tmp.path().join("stdlib");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&stdlib_dir).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    // 1. Prefix cache decl depends on a suffix-only decl `Proof.helper` -> must
    // fail closed (rc=3) instead of suppressing via `suf_declared`.
    let cache_bad = tmp.path().join("cache_dep_suffix.ndjson");
    fs::write(
        &cache_bad,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Bad"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"helper"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":4,"us":[]},"ie":1}"#,
            r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let suf_helper = tmp.path().join("suf_helper.ndjson");
    fs::write(
        &suf_helper,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"helper"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"verify"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":5,"str":{"pre":4,"str":"Bad"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":5,"us":[]},"ie":1}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
            r#"{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let out1 = tmp.path().join("out_bad_fwd.ndjson");
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: cache_bad, expect_zstd_sha256: None },
        suffix_path: suf_helper,
        out_path: out1.clone(),
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(!out1.exists());

    // 2. Partial prefix cache where `Anneal.UsesSupp` depends on
    // `Nat.mul_div_le` (from clean-sysroot supplement) -> `Anneal.UsesSupp`
    // must be deferred until AFTER `Nat.mul_div_le` in the emitted stream.
    let cache_part = tmp.path().join("cache_partial.ndjson");
    fs::write(
        &cache_part,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Closed"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"UsesSupp"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":5,"str":{"pre":4,"str":"mul_div_le"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":5,"us":[]},"ie":1}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
            r#"{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let suf_part = tmp.path().join("suf_partial.ndjson");
    fs::write(
        &suf_part,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Closed"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"UsesSupp"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":5,"str":{"pre":4,"str":"verify"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"const":{"name":3,"us":[]},"ie":2}"#,
            r#"{"app":{"arg":2,"fn":1},"ie":3}"#,
            r#"{"thm":{"all":[5],"levelParams":[],"name":5,"type":0,"value":3}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let inv_path = tmp.path().join("inv.json");
    fs::write(&inv_path, r#"{"Nat.mul_div_le":"Init.Data.Nat.Div.Basic"}"#).unwrap();
    let supp_payload = tmp.path().join("supp.ndjson");
    fs::write(
        &supp_payload,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"mul_div_le"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let mock_le = bin_dir.join("leanexport");
    write_mock_leanexport(
        &mock_le,
        &format!(
            "#!/bin/sh\nset -eu\nwhile IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"{}\"\n",
            supp_payload.display()
        ),
    );
    let out2 = tmp.path().join("out_topo.ndjson");
    merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: cache_part, expect_zstd_sha256: None },
        suffix_path: suf_part,
        out_path: out2.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path,
            expect_inventory_sha256: None,
            leanexport_bin: mock_le,
            stdlib_dir,
        }),
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap();
    let merged = load_single_stream(&out2, None, "topo", None).unwrap();
    let i_closed =
        merged.decl_of[&anneal_ndjson_merge::ndjson::CanonName::from_dotted("Anneal.Closed")];
    let i_supp =
        merged.decl_of[&anneal_ndjson_merge::ndjson::CanonName::from_dotted("Nat.mul_div_le")];
    let i_uses =
        merged.decl_of[&anneal_ndjson_merge::ndjson::CanonName::from_dotted("Anneal.UsesSupp")];
    let i_ver =
        merged.decl_of[&anneal_ndjson_merge::ndjson::CanonName::from_dotted("Proof.verify")];
    assert!(i_closed < i_supp && i_supp < i_uses && i_uses < i_ver);
}

#[test]
fn structural_inductive_rule_ctor_deps_preserved() {
    let tmp = TempDir::new().unwrap();
    // Prefix defines inductive `Trusted.Box` with constructor `Trusted.Box.mk`.
    let cache_path = tmp.path().join("cache_ind.ndjson");
    fs::write(
        &cache_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Trusted"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Box"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"mk"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"rec"}}"#,
            r#"{"il":1,"succ":0}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"bvar":0,"ie":1}"#,
            r#"{"inductive":{"ctors":[{"cidx":0,"induct":2,"isUnsafe":false,"levelParams":[],"name":3,"numFields":0,"numParams":0,"type":0}],"recs":[{"all":[2],"isUnsafe":false,"k":false,"levelParams":[],"name":4,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":3,"nfields":0,"rhs":1}],"type":0}],"types":[{"all":[2],"ctors":[3],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    // Suffix defines an inductive whose recursor rule references
    // `Trusted.Box.mk` ONLY structurally via `rule.ctor` (not inside any Expr).
    let suffix_path = tmp.path().join("suffix_ind.ndjson");
    fs::write(
        &suffix_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Wrap"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"mk"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"rec"}}"#,
            r#"{"in":5,"str":{"pre":0,"str":"Trusted"}}"#,
            r#"{"in":6,"str":{"pre":5,"str":"Box"}}"#,
            r#"{"in":7,"str":{"pre":6,"str":"mk"}}"#,
            r#"{"il":1,"succ":0}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"bvar":0,"ie":1}"#,
            r#"{"inductive":{"ctors":[{"cidx":0,"induct":2,"isUnsafe":false,"levelParams":[],"name":3,"numFields":0,"numParams":0,"type":0}],"recs":[{"all":[2],"isUnsafe":false,"k":false,"levelParams":[],"name":4,"numIndices":0,"numMinors":2,"numMotives":1,"numParams":0,"rules":[{"ctor":3,"nfields":0,"rhs":1},{"ctor":7,"nfields":0,"rhs":1}],"type":0}],"types":[{"all":[2],"ctors":[3],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let out = tmp.path().join("out_ind.ndjson");
    merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path, expect_zstd_sha256: None },
        suffix_path,
        out_path: out.clone(),
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap();
    let merged = load_single_stream(&out, None, "merged_ind", None).unwrap();
    assert!(
        merged
            .decl_of
            .contains_key(&anneal_ndjson_merge::ndjson::CanonName::from_dotted("Trusted.Box.mk"))
    );
}

#[test]
fn negctl_single_file_zst_tamper_exit_4_and_invalid_utf8_suffix_exit_2() {
    let tmp = TempDir::new().unwrap();
    let raw = build_prefix_ndjson();
    let mut zst_bytes = zstd::stream::encode_all(raw.as_bytes(), 3).unwrap();
    let orig_sha = hex_sha256(&zst_bytes);
    // Flip a byte in the zstd header so decompression fails immediately.
    zst_bytes[0] ^= 0xff;
    let bad_zst = tmp.path().join("bad_header.ndjson.zst");
    fs::write(&bad_zst, &zst_bytes).unwrap();

    let suffix_path = tmp.path().join("suffix.ndjson");
    fs::write(&suffix_path, build_suffix_ndjson(None, META_LINE)).unwrap();
    let out = tmp.path().join("out.ndjson");

    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: bad_zst, expect_zstd_sha256: Some(orig_sha) },
        suffix_path,
        out_path: out.clone(),
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(err.to_string().contains("sha256 mismatch"), "got: {err}");

    // Non-UTF-8 bytes in `--suffix` must return MalformedNdjson (rc=2), NOT
    // IntegrityMismatch (rc=4).
    let cache_raw = tmp.path().join("prefix.ndjson");
    fs::write(&cache_raw, &raw).unwrap();
    let bad_utf8 = tmp.path().join("bad_utf8.ndjson");
    fs::write(&bad_utf8, [0xffu8, 0xfe, b'\n']).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: cache_raw, expect_zstd_sha256: None },
        suffix_path: bad_utf8,
        out_path: out,
        supplement: None,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE);
}

#[test]
fn negctl_canon_name_collision_guillemet_quoting_and_inventory_pins() {
    let tmp = TempDir::new().unwrap();
    let (seal_path, _, _) = pack_test_seal(tmp.path(), false);
    let stdlib_dir = tmp.path().join("stdlib");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&stdlib_dir).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    let inv_path = tmp.path().join("inv.json");
    fs::write(
        &inv_path,
        r#"{"Nat.mul_div_le":"Init.Data.Nat.Div.Basic","Init.«foo-bar»":"Init.Core"}"#,
    )
    .unwrap();
    let (inv_sha, _) = sha256_regular_file(&inv_path).unwrap();

    let args_log = tmp.path().join("args.log");
    let supp_nonplain = tmp.path().join("supp_nonplain.ndjson");
    fs::write(
        &supp_nonplain,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Init"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"foo-bar"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let mock_le = bin_dir.join("leanexport");
    write_mock_leanexport(
        &mock_le,
        &format!(
            "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$*\" > \"{}\"\n\
             while IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"{}\"\n",
            args_log.display(),
            supp_nonplain.display(),
        ),
    );

    // 1. Forged single-component `Str(Anonymous, "Nat.mul_div_le")` must NOT
    // match two-component `Nat.mul_div_le` in the sysroot inventory -> rc=3
    // without spawning leanexport.
    let suf_collide = tmp.path().join("suf_collide.ndjson");
    fs::write(
        &suf_collide,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat.mul_div_le"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"verify"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":1,"us":[]},"ie":1}"#,
            r#"{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let out = tmp.path().join("out_collide.ndjson");
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_path.clone(), expect_seal_sha256: None },
        suffix_path: suf_collide,
        out_path: out.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path.clone(),
            expect_inventory_sha256: Some(inv_sha.clone()),
            leanexport_bin: mock_le.clone(),
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(!args_log.exists(), "forged single-component name must never spawn leanexport");

    // 2. Non-plain Lean stdlib component `Init.«foo-bar»` must be guillemet-
    // quoted in leanexport CLI arguments.
    let suf_nonplain = tmp.path().join("suf_nonplain.ndjson");
    fs::write(&suf_nonplain, build_suffix_ndjson(Some(("Init", "foo-bar")), META_LINE)).unwrap();
    let out_np = tmp.path().join("out_np.ndjson");
    merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_path.clone(), expect_seal_sha256: None },
        suffix_path: suf_nonplain.clone(),
        out_path: out_np,
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path.clone(),
            expect_inventory_sha256: Some(inv_sha.clone()),
            leanexport_bin: mock_le.clone(),
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap();
    let logged = fs::read_to_string(&args_log).unwrap();
    assert!(logged.contains("Init.«foo-bar»"), "expected guillemet-quoted arg, got: {logged}");

    // 3. Seal pin vs CLI pin conflict -> rc=4, and seal `name_count` mismatch
    // -> rc=4.
    let mut seal_with_inv: PrefixSealV2 =
        serde_json::from_str(&fs::read_to_string(&seal_path).unwrap()).unwrap();
    seal_with_inv.sysroot_inventory = Some(anneal_ndjson_merge::seal::SysrootInventoryRef {
        file: "inv.json".to_owned(),
        sha256: inv_sha.clone(),
        name_count: Some(999),
    });
    let seal_inv_path = seal_path.parent().unwrap().join("seal_with_inv.json");
    fs::write(&seal_inv_path, serde_json::to_string_pretty(&seal_with_inv).unwrap()).unwrap();

    // Conflicting CLI vs seal sha256 -> rc=4.
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_inv_path.clone(), expect_seal_sha256: None },
        suffix_path: suf_nonplain.clone(),
        out_path: out.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path.clone(),
            expect_inventory_sha256: Some("a".repeat(64)),
            leanexport_bin: mock_le.clone(),
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);

    // Matching sha256 but mismatched `name_count` (2 vs 999) -> rc=4.
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_inv_path, expect_seal_sha256: None },
        suffix_path: suf_nonplain,
        out_path: out,
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path,
            expect_inventory_sha256: Some(inv_sha),
            leanexport_bin: mock_le,
            stdlib_dir,
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(err.to_string().contains("name_count"), "got: {err}");
}

#[test]
fn mutual_def_all_omitted_peer_and_multi_peer_not_required_or_cyclic() {
    let tmp = TempDir::new().unwrap();
    let stdlib_dir = tmp.path().join("stdlib");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&stdlib_dir).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    // Prefix defines `Anneal.PeerA` (whose `all` lists `Anneal.PeerA`,
    // `Anneal.AbsentPeer` which does NOT exist, and `Anneal.UnrefPeer` which
    // exists in cache but is never referenced by any Expr), plus `Anneal.PeerB`
    // (mutual peer in `all` with `Anneal.PeerA`, both depending on missing
    // `Nat.mul_div_le` so both enter `remaining_nodes` in
    // `topo_order_remaining`).
    let cache_path = tmp.path().join("cache_mutual.ndjson");
    fs::write(
        &cache_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"PeerA"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"PeerB"}}"#,
            r#"{"in":4,"str":{"pre":1,"str":"AbsentPeer"}}"#,
            r#"{"in":5,"str":{"pre":1,"str":"UnrefPeer"}}"#,
            r#"{"in":6,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":7,"str":{"pre":6,"str":"mul_div_le"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":7,"us":[]},"ie":1}"#,
            r#"{"def":{"all":[2,3,4,5],"hints":"opaque","levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}"#,
            r#"{"def":{"all":[2,3,4,5],"hints":"opaque","levelParams":[],"name":3,"safety":"safe","type":0,"value":1}}"#,
            r#"{"def":{"all":[2,3,4,5],"hints":"opaque","levelParams":[],"name":5,"safety":"safe","type":0,"value":0}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();

    // Suffix references `Anneal.PeerA` and `Anneal.PeerB`, neither of which
    // references `Anneal.AbsentPeer` or `Anneal.UnrefPeer` in any Expr.
    let suffix_path = tmp.path().join("suffix_mutual.ndjson");
    fs::write(
        &suffix_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"PeerA"}}"#,
            r#"{"in":3,"str":{"pre":1,"str":"PeerB"}}"#,
            r#"{"in":4,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":5,"str":{"pre":4,"str":"verify"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"const":{"name":3,"us":[]},"ie":2}"#,
            r#"{"app":{"arg":2,"fn":1},"ie":3}"#,
            r#"{"thm":{"all":[5],"levelParams":[],"name":5,"type":0,"value":3}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();

    let supp_file = tmp.path().join("supp_mul.ndjson");
    fs::write(
        &supp_file,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"mul_div_le"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let inv_path = tmp.path().join("inv.json");
    fs::write(&inv_path, r#"{"Nat.mul_div_le": "Init.Data.Nat.Div.Basic"}"#).unwrap();
    let mock_le = bin_dir.join("leanexport");
    write_mock_leanexport(
        &mock_le,
        &format!(
            "#!/bin/sh\nset -eu\nwhile IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"{}\"\n",
            supp_file.display()
        ),
    );

    let out = tmp.path().join("out_mutual.ndjson");
    merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path, expect_zstd_sha256: None },
        suffix_path,
        out_path: out.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path,
            expect_inventory_sha256: None,
            leanexport_bin: mock_le,
            stdlib_dir,
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap();

    let merged = load_single_stream(&out, None, "merged", None).unwrap();
    let names: Vec<String> = merged
        .decls
        .iter()
        .map(|d| {
            let mut ids = Vec::new();
            d.introduced_name_ids(&mut ids);
            merged.canon_name(ids[0]).to_dotted()
        })
        .collect();
    assert!(names.contains(&"Nat.mul_div_le".to_owned()));
    assert!(names.contains(&"Anneal.PeerA".to_owned()));
    assert!(names.contains(&"Anneal.PeerB".to_owned()));
    assert!(
        !names.contains(&"Anneal.UnrefPeer".to_owned()),
        "unreferenced mutual `all` peer must not be pulled: {names:?}"
    );
}

#[test]
fn quot_family_supplement_acyclic_and_complete_expansion() {
    let tmp = TempDir::new().unwrap();
    let stdlib_dir = tmp.path().join("stdlib");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&stdlib_dir).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    // Prefix cache lacks all five of `{Eq, Quot, Quot.mk, Quot.lift,
    // Quot.ind}`.
    let cache_path = tmp.path().join("cache_no_quot.ndjson");
    fs::write(
        &cache_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Keep"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":0}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();

    // Suffix references ONLY `Quot.mk` (must expand missing_initial to all 5
    // primitives and order them acyclically without false Conflict cycle).
    let suffix_path = tmp.path().join("suffix_quot.ndjson");
    fs::write(
        &suffix_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Quot"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"mk"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"verify"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();

    let supp_file = tmp.path().join("supp_quot.ndjson");
    fs::write(
        &supp_file,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Eq"}}"#,
            r#"{"in":2,"str":{"pre":0,"str":"Quot"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"mk"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"lift"}}"#,
            r#"{"in":5,"str":{"pre":2,"str":"ind"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":1,"us":[]},"ie":1}"#,
            r#"{"const":{"name":2,"us":[]},"ie":2}"#,
            r#"{"const":{"name":3,"us":[]},"ie":3}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}"#,
            r#"{"quot":{"kind":"type","levelParams":[],"name":2,"type":0}}"#,
            r#"{"quot":{"kind":"ctor","levelParams":[],"name":3,"type":2}}"#,
            r#"{"quot":{"kind":"lift","levelParams":[],"name":4,"type":3}}"#,
            r#"{"quot":{"kind":"ind","levelParams":[],"name":5,"type":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let inv_path = tmp.path().join("inv_quot.json");
    fs::write(
        &inv_path,
        r#"{
            "Eq": "Init.Core",
            "Quot": "Init.Core",
            "Quot.mk": "Init.Core",
            "Quot.lift": "Init.Core",
            "Quot.ind": "Init.Core"
        }"#,
    )
    .unwrap();
    let args_log = tmp.path().join("quot_args.log");
    let mock_le = bin_dir.join("leanexport");
    write_mock_leanexport(
        &mock_le,
        &format!(
            "#!/bin/sh\nset -eu\nprintf '%s\\n' \"$*\" > \"{}\"\n\
             while IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"{}\"\n",
            args_log.display(),
            supp_file.display()
        ),
    );

    let out = tmp.path().join("out_quot.ndjson");
    let stats = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path, expect_zstd_sha256: None },
        suffix_path,
        out_path: out.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path,
            expect_inventory_sha256: None,
            leanexport_bin: mock_le,
            stdlib_dir,
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap();
    assert!(stats.sysroot_supplement.invoked);
    assert_eq!(stats.sysroot_supplement.supp_emitted, 5);

    let logged = fs::read_to_string(&args_log).unwrap();
    for want in ["Eq", "Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
        assert!(logged.contains(want), "missing `{want}` in leanexport args: {logged}");
    }

    let merged = load_single_stream(&out, None, "merged", None).unwrap();
    let order: Vec<String> = merged
        .decls
        .iter()
        .map(|d| {
            let mut ids = Vec::new();
            d.introduced_name_ids(&mut ids);
            merged.canon_name(ids[0]).to_dotted()
        })
        .collect();
    let pos = |n: &str| order.iter().position(|x| x == n).unwrap();
    assert!(pos("Eq") < pos("Quot"));
    assert!(pos("Quot") < pos("Quot.mk"));
    assert!(pos("Quot.mk") < pos("Quot.lift"));
    assert!(pos("Quot.mk") < pos("Quot.ind"));
}

#[test]
fn step7_cache_vs_supplement_conflict_rejected_exit_3() {
    let tmp = TempDir::new().unwrap();
    let stdlib_dir = tmp.path().join("stdlib");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&stdlib_dir).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    // Deferred cache decl `Std.Box` depends on missing `Std.Box.mk`.
    let cache_path = tmp.path().join("cache_dup.ndjson");
    fs::write(
        &cache_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Std"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Box"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"mk"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":3,"us":[]},"ie":1}"#,
            r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let suffix_path = tmp.path().join("suffix_dup.ndjson");
    fs::write(
        &suffix_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Std"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Box"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"verify"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();

    // Supplement introduces Inductive `{Std.Box, Std.Box.mk, Std.Box.rec}`,
    // which is topologically ordered BEFORE deferred cache `Std.Box` (because
    // cache `Std.Box` depends on `Std.Box.mk`). Emitting `si == 0` MUST detect
    // the conflicting duplicate `Std.Box` and fail with exit 3!
    let supp_file = tmp.path().join("supp_ind.ndjson");
    fs::write(
        &supp_file,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Std"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Box"}}"#,
            r#"{"in":3,"str":{"pre":2,"str":"mk"}}"#,
            r#"{"in":4,"str":{"pre":2,"str":"rec"}}"#,
            r#"{"il":1,"succ":0}"#,
            r#"{"ie":0,"sort":1}"#,
            r#"{"bvar":0,"ie":1}"#,
            r#"{"inductive":{"ctors":[{"cidx":0,"induct":2,"isUnsafe":false,"levelParams":[],"name":3,"numFields":0,"numParams":0,"type":0}],"recs":[{"all":[2],"isUnsafe":false,"k":false,"levelParams":[],"name":4,"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{"ctor":3,"nfields":0,"rhs":1}],"type":0}],"types":[{"all":[2],"ctors":[3],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":2,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let inv_path = tmp.path().join("inv_dup.json");
    fs::write(&inv_path, r#"{"Std.Box.mk": "Std.Box"}"#).unwrap();
    let mock_le = bin_dir.join("leanexport");
    write_mock_leanexport(
        &mock_le,
        &format!(
            "#!/bin/sh\nset -eu\nwhile IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"{}\"\n",
            supp_file.display()
        ),
    );

    let out = tmp.path().join("out_dup.ndjson");
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path, expect_zstd_sha256: None },
        suffix_path,
        out_path: out.clone(),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv_path,
            expect_inventory_sha256: None,
            leanexport_bin: mock_le,
            stdlib_dir,
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(!out.exists(), "conflicting Step-7 emission must not commit output");
}

#[test]
fn negctl_invalid_sysroot_inventory_module_names_rejected_exit_2() {
    let tmp = TempDir::new().unwrap();
    let stdlib_dir = tmp.path().join("stdlib");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&stdlib_dir).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();

    let cache_path = tmp.path().join("cache.ndjson");
    fs::write(&cache_path, build_prefix_ndjson()).unwrap();
    let suffix_path = tmp.path().join("suffix.ndjson");
    fs::write(&suffix_path, build_suffix_ndjson(Some(("Nat", "mul_div_le")), META_LINE)).unwrap();

    let args_log = tmp.path().join("must_not_run.log");
    let mock_le = bin_dir.join("leanexport");
    write_mock_leanexport(
        &mock_le,
        &format!("#!/bin/sh\nprintf 'RAN\\n' > \"{}\"\nexit 0\n", args_log.display()),
    );

    for bad_mod in ["", "--", "-flag", "Init..Core", "Init/Core", "123Bad", "Init.Core "] {
        let inv_path = tmp.path().join("bad_inv.json");
        fs::write(
            &inv_path,
            serde_json::to_string(&serde_json::json!({ "Nat.mul_div_le": bad_mod })).unwrap(),
        )
        .unwrap();
        let out = tmp.path().join("out_bad_mod.ndjson");
        let err = merge_ndjson(&MergeConfig {
            prefix: PrefixInput::SingleFile {
                cache_path: cache_path.clone(),
                expect_zstd_sha256: None,
            },
            suffix_path: suffix_path.clone(),
            out_path: out.clone(),
            supplement: Some(SysrootSupplementConfig {
                inventory_path: inv_path,
                expect_inventory_sha256: None,
                leanexport_bin: mock_le.clone(),
                stdlib_dir: stdlib_dir.clone(),
            }),
            no_supp: false,
            threads: 2,
            drop_decls: Vec::new(),
        })
        .unwrap_err();
        assert_eq!(
            err.exit_code(),
            exit_code::POLICY_OR_USAGE,
            "bad module `{bad_mod}` should fail with exit 2, got: {err}"
        );
        assert!(!args_log.exists(), "invalid module `{bad_mod}` must never spawn leanexport");
        assert!(!out.exists());
    }
}

#[test]
fn is_decl_line_whitespace_and_colon_delimiter_and_pack_chunks() {
    use anneal_ndjson_merge::seal::is_decl_line;

    assert!(is_decl_line(br#"{"def":{}}"#));
    assert!(is_decl_line(b"  { \"def\" : {} }\n"));
    assert!(is_decl_line(b"\t{\"inductive\" : {}}\n"));
    assert!(!is_decl_line(br#"{"define":{}}"#));
    assert!(!is_decl_line(br#"{"axiom_extra":{}}"#));
    assert!(!is_decl_line(br#"{"in":1,"str":{"pre":0,"str":"Nat"}}"#));

    let tmp = TempDir::new().unwrap();
    let spaced_cache = tmp.path().join("spaced.ndjson");
    fs::write(
        &spaced_cache,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Spaced"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"  { "axiom" : {"isUnsafe":false,"levelParams":[],"name":2,"type":0} }"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let archive_dir = tmp.path().join("spaced_archive");
    let report = pack_ndjson_chunks(&PackChunksConfig {
        input: spaced_cache,
        out_dir: archive_dir.clone(),
        max_chunk_raw_bytes: 1024,
        zstd_level: 3,
        uncompressed: false,
        toolchain: "test".to_owned(),
        lean_version: "4.35.0".to_owned(),
        prefix_module_count: None,
        root_count: None,
    })
    .unwrap();
    assert_eq!(report.decl_count, 1);

    let suffix_path = tmp.path().join("suf_spaced.ndjson");
    fs::write(
        &suffix_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Spaced"}}"#,
            r#"{"in":3,"str":{"pre":0,"str":"Proof"}}"#,
            r#"{"in":4,"str":{"pre":3,"str":"verify"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"const":{"name":2,"us":[]},"ie":1}"#,
            r#"{"thm":{"all":[4],"levelParams":[],"name":4,"type":0,"value":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let out = tmp.path().join("out_spaced.ndjson");
    let stats = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: report.seal_path, expect_seal_sha256: None },
        suffix_path,
        out_path: out,
        supplement: None,
        no_supp: true,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap();
    assert_eq!(stats.cache_decls, 1);
    assert_eq!(stats.out_decls, 2);
}

#[test]
fn mdata_transparent_overlap_dedup_and_suffix_id_exit_2() {
    use anneal_ndjson_merge::ndjson::{CanonName, NameSegment};

    let tmp = TempDir::new().unwrap();

    // 1. Overlapping decl with `mdata` wrapper in cache vs bare inner expr in
    // suffix must dedup as identical (`Expr.eqv` ignores `mdata`).
    let cache_path = tmp.path().join("cache_mdata.ndjson");
    fs::write(
        &cache_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Shared"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"ie":1,"mdata":{"data":{"k":"v"},"expr":0}}"#,
            r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":1,"value":1}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let suffix_path = tmp.path().join("suffix_mdata.ndjson");
    fs::write(
        &suffix_path,
        [
            META_LINE,
            r#"{"in":1,"str":{"pre":0,"str":"Anneal"}}"#,
            r#"{"in":2,"str":{"pre":1,"str":"Shared"}}"#,
            r#"{"ie":0,"sort":0}"#,
            r#"{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":0}}"#,
        ]
        .join("\n")
            + "\n",
    )
    .unwrap();
    let out = tmp.path().join("out_mdata.ndjson");
    let stats = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile {
            cache_path: cache_path.clone(),
            expect_zstd_sha256: None,
        },
        suffix_path,
        out_path: out,
        supplement: None,
        no_supp: true,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap();
    assert_eq!(stats.suffix_dedup_identical, 1);
    assert_eq!(stats.out_decls, 1);

    // 2. Suffix with `in: 0`, non-1 first `in: 2`, or empty inductive returns
    // exit 2 (MalformedNdjson), never exit 4.
    for bad_suffix in [
        [META_LINE, r#"{"in":0,"str":{"pre":0,"str":"Bad"}}"#].join("\n") + "\n",
        [META_LINE, r#"{"in":2,"str":{"pre":0,"str":"Skip"}}"#].join("\n") + "\n",
        [META_LINE, r#"{"inductive":{"ctors":[],"recs":[],"types":[]}}"#].join("\n") + "\n",
    ] {
        let sp = tmp.path().join("bad_suf.ndjson");
        fs::write(&sp, bad_suffix).unwrap();
        let err = merge_ndjson(&MergeConfig {
            prefix: PrefixInput::SingleFile {
                cache_path: cache_path.clone(),
                expect_zstd_sha256: None,
            },
            suffix_path: sp,
            out_path: tmp.path().join("out_bad.ndjson"),
            supplement: None,
            no_supp: true,
            threads: 2,
            drop_decls: Vec::new(),
        })
        .unwrap_err();
        assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "got: {err}");
    }

    // 3. `parse_lean_name` rejects nested `«` / newlines and treats leading-
    // zero segments as Str rather than Num.
    assert!(CanonName::parse_lean_name("Foo.«a«b»").is_none());
    assert!(CanonName::parse_lean_name("Foo.«a\nb»").is_none());
    assert!(CanonName::parse_lean_name("Foo.«a\rb»").is_none());
    let lz = CanonName::parse_lean_name("Foo.01").unwrap();
    assert_eq!(lz.0, vec![NameSegment::Str("Foo".into()), NameSegment::Str("01".into())]);
    let zero = CanonName::parse_lean_name("Foo.0").unwrap();
    assert_eq!(zero.0, vec![NameSegment::Str("Foo".into()), NameSegment::Num(0)]);
}

#[test]
fn negctl_invalid_artifact_module_names_duplicate_inv_keys_and_seal_policy() {
    let tmp = TempDir::new().unwrap();

    // 1. Flag-like and leading-digit `.olean` filenames rejected fail-closed.
    for bad in ["--flag.olean", "123Bad.olean"] {
        let dir = tmp.path().join(format!("art_{bad}"));
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join(bad), b"stub").unwrap();
        let err = discover_suffix_modules(&dir).unwrap_err();
        assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "got: {err}");
        let err = build_import_artifacts_map(&[dir]).unwrap_err();
        assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "got: {err}");
    }

    // 2. Duplicate JSON key in sysroot inventory -> exit 2.
    let cache_path = tmp.path().join("cache.ndjson");
    fs::write(&cache_path, build_prefix_ndjson()).unwrap();
    let suffix_path = tmp.path().join("suffix.ndjson");
    fs::write(&suffix_path, build_suffix_ndjson(Some(("Nat", "mul_div_le")), META_LINE)).unwrap();
    let stdlib_dir = tmp.path().join("stdlib");
    let bin_dir = tmp.path().join("bin");
    fs::create_dir_all(&stdlib_dir).unwrap();
    fs::create_dir_all(&bin_dir).unwrap();
    let mock_le = bin_dir.join("leanexport");
    write_mock_leanexport(&mock_le, "#!/bin/sh\nexit 0\n");

    let dup_inv = tmp.path().join("dup_inv.json");
    fs::write(
        &dup_inv,
        r#"{"Nat.mul_div_le":"Init.Core","Nat.mul_div_le":"Init.Data.Nat.Div.Basic"}"#,
    )
    .unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::SingleFile {
            cache_path: cache_path.clone(),
            expect_zstd_sha256: None,
        },
        suffix_path: suffix_path.clone(),
        out_path: tmp.path().join("out_dup_inv.ndjson"),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: dup_inv.clone(),
            expect_inventory_sha256: None,
            leanexport_bin: mock_le.clone(),
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "got: {err}");

    // 3. Malformed CLI inventory SHA-256 against sealed inventory pin -> exit 2
    // (Usage), never exit 4.
    let archive_dir = tmp.path().join("arch");
    let rep = pack_ndjson_chunks(&PackChunksConfig {
        input: cache_path,
        out_dir: archive_dir.clone(),
        max_chunk_raw_bytes: 128 * 1024,
        zstd_level: 3,
        uncompressed: true,
        toolchain: "test".to_owned(),
        lean_version: "4.35.0".to_owned(),
        prefix_module_count: None,
        root_count: None,
    })
    .unwrap();
    let mut seal: PrefixSealV2 =
        serde_json::from_str(&fs::read_to_string(&rep.seal_path).unwrap()).unwrap();
    seal.sysroot_inventory = Some(anneal_ndjson_merge::seal::SysrootInventoryRef {
        file: "dup_inv.json".to_owned(),
        sha256: "b".repeat(64),
        name_count: None,
    });
    let seal_with_inv = archive_dir.join("seal_inv.json");
    fs::write(&seal_with_inv, serde_json::to_string_pretty(&seal).unwrap()).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_with_inv.clone(), expect_seal_sha256: None },
        suffix_path,
        out_path: tmp.path().join("out_bad_hex.ndjson"),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: dup_inv.clone(),
            expect_inventory_sha256: Some("not-hex".to_owned()),
            leanexport_bin: mock_le.clone(),
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "got: {err}");

    // 3b. Even on a 0-miss merge, malformed CLI inventory hex (exit 2) and
    // CLI-vs-seal inventory pin conflicts (exit 4) must still fail closed.
    let zero_miss_suf = tmp.path().join("zero_miss_suf.ndjson");
    fs::write(&zero_miss_suf, build_suffix_ndjson(None, META_LINE)).unwrap();
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_with_inv.clone(), expect_seal_sha256: None },
        suffix_path: zero_miss_suf.clone(),
        out_path: tmp.path().join("out_zm_hex.ndjson"),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: dup_inv.clone(),
            expect_inventory_sha256: Some("bad-hex".to_owned()),
            leanexport_bin: mock_le.clone(),
            stdlib_dir: stdlib_dir.clone(),
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "got: {err}");
    let err = merge_ndjson(&MergeConfig {
        prefix: PrefixInput::Seal { seal_path: seal_with_inv, expect_seal_sha256: None },
        suffix_path: zero_miss_suf,
        out_path: tmp.path().join("out_zm_conflict.ndjson"),
        supplement: Some(SysrootSupplementConfig {
            inventory_path: dup_inv,
            expect_inventory_sha256: Some("a".repeat(64)),
            leanexport_bin: mock_le,
            stdlib_dir,
        }),
        no_supp: false,
        threads: 2,
        drop_decls: Vec::new(),
    })
    .unwrap_err();
    assert_eq!(err.exit_code(), exit_code::INTEGRITY_MISMATCH, "got: {err}");

    // 4. Uncompressed `.ndjson` chunk with `zstd_bytes != raw_bytes` or
    // `zstd_bytes == 0` fails seal policy with exit 2.
    let mut bad_seal = seal;
    bad_seal.prefix_ndjson_cache.chunks[0].zstd_bytes = 0;
    bad_seal.prefix_ndjson_cache.zstd_bytes = 0;
    let bad_seal_p = archive_dir.join("bad_zstd0.json");
    fs::write(&bad_seal_p, serde_json::to_string_pretty(&bad_seal).unwrap()).unwrap();
    let err = anneal_ndjson_merge::seal::load_and_validate_seal(&bad_seal_p, None).unwrap_err();
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "got: {err}");
}
