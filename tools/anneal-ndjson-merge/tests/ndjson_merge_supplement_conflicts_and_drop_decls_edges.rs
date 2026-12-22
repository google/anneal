// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-ndjson-merge` covering `no_supp`,
//! `expect_inventory_sha256` gates, supplement metadata mismatch, cyclic
//! cross-cache/supplement dependencies, inductive overlap vs identical dedup,
//! and `drop_decls` across Batch-1 and Batch-2 cache declarations.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
};

use anneal_ndjson_merge::{
    MergeConfig, MergeError, PackChunksConfig, PrefixInput, PrefixSealV2, SysrootSupplementConfig,
    exit_code, merge_ndjson,
    ndjson::{CanonName, load_single_stream},
    pack_ndjson_chunks,
    seal::SysrootInventoryRef,
};
use tempfile::TempDir;

fn meta(githash: &str) -> String {
    format!(
        "{{\"meta\":{{\"exporter\":{{\"name\":\"leanexport\",\"version\":\"3.1.0\"}},\"format\":\
         {{\"version\":\"3.1.0\"}},\"lean\":{{\"githash\":\"{githash}\",\"version\":\
         \"4.35.0\"}}}}}}"
    )
}

const HASH_A: &str = "0123456789abcdef";
const HASH_B: &str = "fedcba9876543210";

#[cfg(unix)]
fn write_executable_atomic(dir: &Path, name: &str, body: &str) -> PathBuf {
    use std::{io::Write, os::unix::fs::PermissionsExt};
    let mut tmp = tempfile::NamedTempFile::new_in(dir).expect("create temp script");
    tmp.write_all(body.as_bytes()).expect("write script");
    tmp.as_file().set_permissions(fs::Permissions::from_mode(0o755)).expect("chmod script");
    let dest = dir.join(name);
    tmp.persist(&dest).expect("persist script");
    dest
}

#[cfg(unix)]
fn mock_cat_le(dir: &Path, name: &str, payload: &Path) -> PathBuf {
    let sh = "#!/bin/sh\nwhile IFS= read -r l; do printf '%s\\n' \"$l\"; done";
    write_executable_atomic(dir, name, &format!("{sh} < \"{}\"\n", payload.display()))
}

fn write_raw(dir: &Path, file: &str, hash: &str, body: &str) -> PathBuf {
    let path = dir.join(file);
    fs::write(&path, format!("{}\n{body}", meta(hash))).expect("write ndjson");
    path
}

fn leaf_stream(dir: &Path, file: &str, hash: &str, ns: &str, nm: &str) -> PathBuf {
    let body = format!(
        "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{ns}\"}}}}\n\
         {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"{nm}\"}}}}\n\
         {{\"ie\":0,\"sort\":0}}\n\
         {{\"opaque\":{{\"all\":[2],\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0,\
         \"value\":0}}}}\n"
    );
    write_raw(dir, file, hash, &body)
}

fn thm_stream(dir: &Path, file: &str, ns: &str, nm: &str, d_ns: &str, d_nm: &str) -> PathBuf {
    let body = format!(
        "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"{ns}\"}}}}\n\
         {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"{nm}\"}}}}\n\
         {{\"in\":3,\"str\":{{\"pre\":0,\"str\":\"{d_ns}\"}}}}\n\
         {{\"in\":4,\"str\":{{\"pre\":3,\"str\":\"{d_nm}\"}}}}\n\
         {{\"ie\":0,\"sort\":0}}\n{{\"const\":{{\"name\":4,\"us\":[]}},\"ie\":1}}\n\
         {{\"thm\":{{\"all\":[2],\"levelParams\":[],\"name\":2,\"type\":0,\"value\":1}}}}\n"
    );
    write_raw(dir, file, HASH_A, &body)
}

fn cfg(
    prefix: PrefixInput,
    suffix_path: PathBuf,
    out_path: PathBuf,
    supplement: Option<SysrootSupplementConfig>,
) -> MergeConfig {
    MergeConfig {
        prefix,
        suffix_path,
        out_path,
        supplement,
        no_supp: false,
        threads: 1,
        drop_decls: Vec::new(),
    }
}

fn supp(inv: &Path, le: PathBuf, stdlib: &Path, sha: Option<String>) -> SysrootSupplementConfig {
    SysrootSupplementConfig {
        inventory_path: inv.to_path_buf(),
        expect_inventory_sha256: sha,
        leanexport_bin: le,
        stdlib_dir: stdlib.to_path_buf(),
    }
}

fn single(cache_path: PathBuf) -> PrefixInput {
    PrefixInput::SingleFile { cache_path, expect_zstd_sha256: None }
}

#[test]
fn no_supp_and_expect_inventory_sha256_gates_fail_closed() {
    let tmp = TempDir::new().expect("tempdir");
    let cache = leaf_stream(tmp.path(), "cache.ndjson", HASH_A, "Anneal", "Base");
    let zero_miss = thm_stream(tmp.path(), "zero.ndjson", "Proof", "verify", "Anneal", "Base");
    let unresolved = thm_stream(tmp.path(), "unres.ndjson", "Proof", "verify", "Init", "Extra");

    let inv_path = tmp.path().join("sysroot_inventory.json");
    fs::write(&inv_path, r#"{"Init.Extra":"Init.Core"}"#).expect("write inventory");
    let stdlib_dir = tmp.path().join("stdlib");
    fs::create_dir_all(&stdlib_dir).expect("mkdir stdlib");
    let marker = tmp.path().join("spawned.marker");

    #[cfg(unix)]
    let le_bin = write_executable_atomic(
        tmp.path(),
        "leanexport",
        &format!("#!/bin/sh\nprintf '' > \"{}\"\nexit 0\n", marker.display()),
    );
    #[cfg(not(unix))]
    let le_bin = tmp.path().join("leanexport");

    let out = tmp.path().join("out.ndjson");
    let mut no_supp_cfg = cfg(
        single(cache.clone()),
        unresolved,
        out.clone(),
        Some(supp(&inv_path, le_bin.clone(), &stdlib_dir, None)),
    );
    no_supp_cfg.no_supp = true;
    let err = merge_ndjson(&no_supp_cfg).unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(!marker.exists(), "leanexport must not spawn when no_supp=true");
    assert!(!out.exists());
    let MergeError::Unresolved { missing, non_sysroot_missing, supplement_invoked, detail } = &err
    else {
        panic!("expected MergeError::Unresolved, got {err:?}");
    };
    assert_eq!(missing, &vec!["Init.Extra".to_owned()]);
    assert!(non_sysroot_missing.is_empty());
    assert!(!*supplement_invoked);
    assert!(detail.contains("supplement disabled"), "{detail}");
    let err_json = err.to_json_value();
    assert_eq!(err_json["sysroot_supplement"]["invoked"], false);
    assert_eq!(err_json["missing_from_cache"], serde_json::json!(["Init.Extra"]));

    // Pack a seal with a pinned sysroot_inventory SHA-256 and test conflicting
    // and malformed `expect_inventory_sha256` on a 0-miss merge.
    let packed = pack_ndjson_chunks(&PackChunksConfig {
        input: cache,
        out_dir: tmp.path().join("seal_dir"),
        max_chunk_raw_bytes: 4096,
        zstd_level: 3,
        uncompressed: true,
        toolchain: "test".to_owned(),
        lean_version: "4.35.0".to_owned(),
        prefix_module_count: Some(1),
        root_count: Some(1),
    })
    .expect("pack seal");
    let mut seal: PrefixSealV2 =
        serde_json::from_str(&fs::read_to_string(&packed.seal_path).unwrap()).unwrap();
    seal.sysroot_inventory = Some(SysrootInventoryRef {
        file: "sysroot_inventory.json".to_owned(),
        sha256: "a".repeat(64),
        name_count: Some(1),
    });
    let pinned_seal = tmp.path().join("seal_dir/pinned-seal.json");
    fs::write(&pinned_seal, serde_json::to_string_pretty(&seal).unwrap()).expect("write seal");

    let seal_in = || PrefixInput::Seal { seal_path: pinned_seal.clone(), expect_seal_sha256: None };
    let mis = merge_ndjson(&cfg(
        seal_in(),
        zero_miss.clone(),
        out.clone(),
        Some(supp(&inv_path, le_bin.clone(), &stdlib_dir, Some("b".repeat(64)))),
    ))
    .unwrap_err();
    assert!(matches!(mis, MergeError::IntegrityMismatch(_)));
    assert_eq!(mis.exit_code(), exit_code::INTEGRITY_MISMATCH);
    assert!(mis.to_string().contains("conflicting sysroot inventory sha256"));
    assert!(!out.exists());

    for bad in ["abc", &"A".repeat(64), &"g".repeat(64)] {
        let s = Some(supp(&inv_path, le_bin.clone(), &stdlib_dir, Some(bad.into())));
        let uerr = merge_ndjson(&cfg(seal_in(), zero_miss.clone(), out.clone(), s)).unwrap_err();
        assert!(matches!(uerr, MergeError::Usage(_)), "{bad}: {uerr:?}");
        assert_eq!(uerr.exit_code(), exit_code::POLICY_OR_USAGE);
    }
}

#[cfg(unix)]
#[test]
fn supplement_meta_mismatch_and_cross_cache_cycle_rejected_atomically() {
    let tmp = TempDir::new().expect("tempdir");
    let stdlib_dir = tmp.path().join("stdlib");
    fs::create_dir_all(&stdlib_dir).expect("mkdir stdlib");
    let inv = tmp.path().join("inv.json");
    fs::write(&inv, r#"{"Init.CycB":"Init.Core"}"#).expect("write inv");

    // Cache: `Anneal.CycA` depends on `Init.CycB` (deferred into Batch 2).
    let cache = thm_stream(tmp.path(), "cache.ndjson", "Anneal", "CycA", "Init", "CycB");
    let suffix = thm_stream(tmp.path(), "suffix.ndjson", "Proof", "verify", "Anneal", "CycA");

    let out = tmp.path().join("out.ndjson");
    fs::write(&out, b"KEEP_ME").expect("write sentinel");

    // 1. Supplement meta != cache meta -> MergeError::Conflict (rc=3).
    let supp_bad_meta = leaf_stream(tmp.path(), "supp_meta.ndjson", HASH_B, "Init", "CycB");
    let le_meta = mock_cat_le(tmp.path(), "le_meta", &supp_bad_meta);
    let s_meta = Some(supp(&inv, le_meta, &stdlib_dir, None));
    let meta_err =
        merge_ndjson(&cfg(single(cache.clone()), suffix.clone(), out.clone(), s_meta)).unwrap_err();
    assert!(matches!(meta_err, MergeError::Conflict(_)));
    assert_eq!(meta_err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(meta_err.to_string().contains("meta mismatch"));
    assert_eq!(fs::read(&out).unwrap(), b"KEEP_ME");

    // 2. Supplement `Init.CycB` depends back on `Anneal.CycA` -> cycle in
    // `topo_order_remaining` -> MergeError::Conflict (rc=3).
    let supp_cyc = thm_stream(tmp.path(), "supp_cyc.ndjson", "Init", "CycB", "Anneal", "CycA");
    let le_cyc = mock_cat_le(tmp.path(), "le_cyc", &supp_cyc);
    let s_cyc = Some(supp(&inv, le_cyc, &stdlib_dir, None));
    let cyc_err = merge_ndjson(&cfg(single(cache), suffix, out.clone(), s_cyc)).unwrap_err();
    assert!(matches!(cyc_err, MergeError::Conflict(_)));
    assert_eq!(cyc_err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(cyc_err.to_string().contains("cyclic dependency detected"));
    assert_eq!(fs::read(&out).unwrap(), b"KEEP_ME");
}

#[test]
fn inductive_identical_overlap_dedup_vs_partial_inductive_conflict() {
    let tmp = TempDir::new().expect("tempdir");
    let ind_rec = "{\"inductive\":{\"ctors\":[{\"cidx\":0,\"induct\":2,\"isUnsafe\":false,\
        \"levelParams\":[],\"name\":3,\"numFields\":0,\"numParams\":0,\"type\":0}],\"recs\":\
        [{\"all\":[2],\"isUnsafe\":false,\"k\":false,\"levelParams\":[],\"name\":4,\
        \"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\"rules\":[{\"ctor\":3,\
        \"nfields\":0,\"rhs\":1}],\"type\":0}],\"types\":[{\"all\":[2],\"ctors\":[3],\
        \"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\
        \"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}";
    let ind_body = format!(
        "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"Trusted\"}}}}\n\
         {{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"Box\"}}}}\n\
         {{\"in\":3,\"str\":{{\"pre\":2,\"str\":\"mk\"}}}}\n\
         {{\"in\":4,\"str\":{{\"pre\":2,\"str\":\"rec\"}}}}\n\
         {{\"il\":1,\"succ\":0}}\n{{\"ie\":0,\"sort\":1}}\n{{\"bvar\":0,\"ie\":1}}\n{ind_rec}\n"
    );
    let cache = write_raw(tmp.path(), "cache_ind.ndjson", HASH_A, &ind_body);
    let suf_identical = write_raw(tmp.path(), "suf_same.ndjson", HASH_A, &ind_body);

    let out_ok = tmp.path().join("out_ok.ndjson");
    let st = merge_ndjson(&cfg(single(cache.clone()), suf_identical, out_ok.clone(), None))
        .expect("identical inductive overlap should dedup");
    assert_eq!(st.suffix_dedup_identical, 1);
    assert_eq!(st.suffix_emitted, 0);
    assert!(out_ok.is_file());

    // Partial overlap: suffix redeclares only `Trusted.Box.mk` standalone.
    let suf_partial = write_raw(
        tmp.path(),
        "suf_partial.ndjson",
        HASH_A,
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Trusted\"}}\n\
         {\"in\":2,\"str\":{\"pre\":1,\"str\":\"Box\"}}\n\
         {\"in\":3,\"str\":{\"pre\":2,\"str\":\"mk\"}}\n\
         {\"il\":1,\"succ\":0}\n{\"ie\":0,\"sort\":1}\n\
         {\"opaque\":{\"all\":[3],\"isUnsafe\":false,\"levelParams\":[],\"name\":3,\"type\":0,\
         \"value\":0}}\n",
    );
    let out_bad = tmp.path().join("out_bad.ndjson");
    let err = merge_ndjson(&cfg(single(cache), suf_partial, out_bad.clone(), None)).unwrap_err();
    assert!(matches!(err, MergeError::Conflict(_)));
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(err.to_string().contains("differs from previously emitted declaration"));
    assert!(!out_bad.exists());
}

#[cfg(unix)]
#[test]
fn drop_decls_records_batch1_and_batch2_drops_and_preserves_out_on_failure() {
    let tmp = TempDir::new().expect("tempdir");
    let stdlib_dir = tmp.path().join("stdlib");
    fs::create_dir_all(&stdlib_dir).expect("mkdir stdlib");
    let inv = tmp.path().join("inv.json");
    fs::write(&inv, r#"{"Init.SuppDep":"Init.Core"}"#).expect("write inv");

    // Batch 1: `Anneal.B1`; Batch 2 (depends on `Init.SuppDep`): `Anneal.B2`;
    // unreached: `Anneal.Unused`.
    let cache = write_raw(
        tmp.path(),
        "cache_drop.ndjson",
        HASH_A,
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Anneal\"}}\n\
         {\"in\":2,\"str\":{\"pre\":1,\"str\":\"B1\"}}\n\
         {\"in\":3,\"str\":{\"pre\":1,\"str\":\"B2\"}}\n\
         {\"in\":4,\"str\":{\"pre\":1,\"str\":\"Unused\"}}\n\
         {\"in\":5,\"str\":{\"pre\":0,\"str\":\"Init\"}}\n\
         {\"in\":6,\"str\":{\"pre\":5,\"str\":\"SuppDep\"}}\n\
         {\"ie\":0,\"sort\":0}\n{\"const\":{\"name\":6,\"us\":[]},\"ie\":1}\n\
         {\"opaque\":{\"all\":[2],\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"type\":0,\
         \"value\":0}}\n\
         {\"thm\":{\"all\":[3],\"levelParams\":[],\"name\":3,\"type\":0,\"value\":1}}\n\
         {\"opaque\":{\"all\":[4],\"isUnsafe\":false,\"levelParams\":[],\"name\":4,\"type\":0,\
         \"value\":0}}\n",
    );
    let supp_ndjson = leaf_stream(tmp.path(), "supp_ok.ndjson", HASH_A, "Init", "SuppDep");
    let le = mock_cat_le(tmp.path(), "le_drop", &supp_ndjson);
    let suffix = write_raw(
        tmp.path(),
        "suf_drop.ndjson",
        HASH_A,
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Anneal\"}}\n\
         {\"in\":2,\"str\":{\"pre\":1,\"str\":\"B1\"}}\n\
         {\"in\":3,\"str\":{\"pre\":1,\"str\":\"B2\"}}\n\
         {\"in\":4,\"str\":{\"pre\":0,\"str\":\"Proof\"}}\n\
         {\"in\":5,\"str\":{\"pre\":4,\"str\":\"verify\"}}\n\
         {\"ie\":0,\"sort\":0}\n{\"const\":{\"name\":2,\"us\":[]},\"ie\":1}\n\
         {\"const\":{\"name\":3,\"us\":[]},\"ie\":2}\n{\"app\":{\"arg\":2,\"fn\":1},\"ie\":3}\n\
         {\"thm\":{\"all\":[5],\"levelParams\":[],\"name\":5,\"type\":0,\"value\":3}}\n",
    );

    let out_ok = tmp.path().join("out_dropped.ndjson");
    let drops = vec!["Anneal.B1".into(), "Anneal.B2".into(), "Anneal.Unused".into()];
    let s_ok = Some(supp(&inv, le.clone(), &stdlib_dir, None));
    let mut ok_cfg = cfg(single(cache.clone()), suffix, out_ok.clone(), s_ok);
    ok_cfg.drop_decls = drops.clone();
    let st = merge_ndjson(&ok_cfg).expect("merge with drop_decls");
    assert_eq!(st.dropped, vec!["Anneal.B1", "Anneal.B2"]);
    let merged = load_single_stream(&out_ok, None, "dropped", None).unwrap();
    assert!(!merged.decl_of.contains_key(&CanonName::from_dotted("Anneal.B1")));
    assert!(!merged.decl_of.contains_key(&CanonName::from_dotted("Anneal.B2")));
    assert!(merged.decl_of.contains_key(&CanonName::from_dotted("Init.SuppDep")));

    // Subsequent suffix failure after dropping Batch-1/Batch-2 decls must leave
    // pre-existing `out_path` untouched.
    let bad_suf = write_raw(
        tmp.path(),
        "bad_suf.ndjson",
        HASH_A,
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Anneal\"}}\n\
         {\"in\":2,\"str\":{\"pre\":1,\"str\":\"B1\"}}\n\
         {\"in\":3,\"str\":{\"pre\":1,\"str\":\"B2\"}}\n\
         {\"in\":4,\"str\":{\"pre\":0,\"str\":\"Init\"}}\n\
         {\"in\":5,\"str\":{\"pre\":4,\"str\":\"SuppDep\"}}\n\
         {\"in\":6,\"str\":{\"pre\":0,\"str\":\"Proof\"}}\n\
         {\"in\":7,\"str\":{\"pre\":6,\"str\":\"verify\"}}\n\
         {\"il\":1,\"succ\":0}\n{\"ie\":0,\"sort\":0}\n{\"ie\":1,\"sort\":1}\n\
         {\"const\":{\"name\":2,\"us\":[]},\"ie\":2}\n{\"const\":{\"name\":3,\"us\":[]},\"ie\":3}\n\
         {\"app\":{\"arg\":2,\"fn\":3},\"ie\":4}\n\
         {\"opaque\":{\"all\":[5],\"isUnsafe\":false,\"levelParams\":[],\"name\":5,\"type\":1,\
         \"value\":1}}\n\
         {\"thm\":{\"all\":[7],\"levelParams\":[],\"name\":7,\"type\":0,\"value\":4}}\n",
    );
    let out_sentinel = tmp.path().join("sentinel.ndjson");
    fs::write(&out_sentinel, b"UNTOUCHED").expect("write sentinel");
    let mut fail =
        cfg(single(cache), bad_suf, out_sentinel.clone(), Some(supp(&inv, le, &stdlib_dir, None)));
    fail.drop_decls = drops;
    let err = merge_ndjson(&fail).unwrap_err();
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert_eq!(fs::read(&out_sentinel).unwrap(), b"UNTOUCHED");
}
