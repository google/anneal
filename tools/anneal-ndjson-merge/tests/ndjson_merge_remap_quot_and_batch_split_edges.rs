// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal_ndjson_merge::merge`: temp output cleanup, remapping,
//! quotient co-selection/ordering, sysroot inventory policy, and batch split.

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
use std::{fmt::Write as _, fs, path::Path};

use anneal_ndjson_merge::{
    MergeConfig, MergeError, PrefixInput, SysrootSupplementConfig, exit_code, merge_ndjson,
    ndjson::{CanonName, CompactDecl, CompactExpr, CompactLevel, CompactName, load_single_stream},
};
use tempfile::TempDir;

const META: &str = "{\"meta\":{\"exporter\":{\"name\":\"leanexport\",\"version\":\"3.1.0\"},\
\"format\":{\"version\":\"3.1.0\"},\
\"lean\":{\"githash\":\"0123456789abcdef\",\"version\":\"4.35.0\"}}}";

fn write_ndjson(path: &Path, names_spec: &str, body: &str) {
    let mut out = format!("{META}\n");
    for (idx, tok) in names_spec.split_whitespace().enumerate() {
        let id = idx + 1;
        if let Some((pre, num)) = tok.split_once('#') {
            let _ = writeln!(out, "{{\"in\":{id},\"num\":{{\"i\":{num},\"pre\":{pre}}}}}");
        } else if let Some((pre, s)) = tok.split_once(':') {
            let _ = writeln!(out, "{{\"in\":{id},\"str\":{{\"pre\":{pre},\"str\":\"{s}\"}}}}");
        } else {
            let _ = writeln!(out, "{{\"in\":{id},\"str\":{{\"pre\":0,\"str\":\"{tok}\"}}}}");
        }
    }
    for raw in body.split('|') {
        let s = raw.trim();
        if s.is_empty() {
            continue;
        }
        let p: Vec<&str> = s.split_whitespace().collect();
        let line = match p[0] {
            "S" => format!("{{\"ie\":{},\"sort\":{}}}", p[1], p[2]),
            "C" => format!("{{\"const\":{{\"name\":{},\"us\":[]}},\"ie\":{}}}", p[2], p[1]),
            "P" => format!("{{\"app\":{{\"arg\":{},\"fn\":{}}},\"ie\":{}}}", p[3], p[2], p[1]),
            "A" => format!(
                "{{\"def\":{{\"all\":[{}],\"hints\":\"opaque\",\"levelParams\":[],\
                 \"name\":{},\"safety\":\"safe\",\"type\":0,\"value\":0}}}}",
                p[1], p[1]
            ),
            "T" => format!(
                "{{\"thm\":{{\"all\":[{}],\"levelParams\":[],\"name\":{},\"type\":0,\
                 \"value\":{}}}}}",
                p[1], p[1], p[2]
            ),
            "Q" => format!(
                "{{\"quot\":{{\"kind\":\"{}\",\"levelParams\":[],\"name\":{},\"type\":0}}}}",
                p[1], p[2]
            ),
            "D" => format!(
                "{{\"def\":{{\"all\":[{}],\"hints\":\"abbrev\",\"levelParams\":[],\
                 \"name\":{},\"safety\":\"safe\",\"type\":0,\"value\":{}}}}}",
                p[1], p[1], p[2]
            ),
            _ => s.to_owned(),
        };
        out.push_str(&line);
        out.push('\n');
    }
    fs::write(path, out).unwrap();
}

fn single_cfg(cache: &Path, suffix: &Path, out: &Path) -> MergeConfig {
    MergeConfig {
        prefix: PrefixInput::SingleFile {
            cache_path: cache.to_path_buf(),
            expect_zstd_sha256: None,
        },
        suffix_path: suffix.to_path_buf(),
        out_path: out.to_path_buf(),
        supplement: None,
        no_supp: true,
        threads: 1,
        drop_decls: Vec::new(),
    }
}

fn supp_cfg(
    cache: &Path,
    suffix: &Path,
    out: &Path,
    inv: &Path,
    bin: &Path,
    stdlib: &Path,
) -> MergeConfig {
    MergeConfig {
        supplement: Some(SysrootSupplementConfig {
            inventory_path: inv.to_path_buf(),
            expect_inventory_sha256: None,
            leanexport_bin: bin.to_path_buf(),
            stdlib_dir: stdlib.to_path_buf(),
        }),
        no_supp: false,
        ..single_cfg(cache, suffix, out)
    }
}

#[cfg(unix)]
fn write_stub_exporter(bin_dir: &Path, payload_path: &Path) -> std::path::PathBuf {
    fs::create_dir_all(bin_dir).unwrap();
    let script = bin_dir.join("leanexport");
    let body = format!(
        "#!/bin/sh\nset -eu\n\
         while IFS= read -r line; do printf '%s\\n' \"$line\"; done < \"{}\"\n\
         exit 0\n",
        payload_path.display()
    );
    fs::write(&script, body).unwrap();
    let mut perms = fs::metadata(&script).unwrap().permissions();
    perms.set_mode(0o755);
    fs::set_permissions(&script, perms).unwrap();
    script
}

fn ind_json(items: &[(u32, u32, u32)], lp: &str, rhs: u32) -> String {
    let all: Vec<String> = items.iter().map(|&(n, _, _)| n.to_string()).collect();
    let all_s = all.join(",");
    let ct: Vec<String> = items
        .iter()
        .map(|&(n, c, _)| {
            format!(
                "{{\"cidx\":0,\"induct\":{n},\"isUnsafe\":false,\"levelParams\":[],\"name\":{c},\
                 \"numFields\":0,\"numParams\":0,\"type\":0}}"
            )
        })
        .collect();
    let rc: Vec<String> = items
        .iter()
        .map(|&(_, c, r)| {
            format!(
                "{{\"all\":[{all_s}],\"isUnsafe\":false,\"k\":false,\"levelParams\":[{lp}],\
                 \"name\":{r},\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,\
                 \"rules\":[{{\"ctor\":{c},\"nfields\":0,\"rhs\":{rhs}}}],\"type\":0}}"
            )
        })
        .collect();
    let ty: Vec<String> = items
        .iter()
        .map(|&(n, c, _)| {
            format!(
                "{{\"all\":[{all_s}],\"ctors\":[{c}],\"isRec\":false,\"isReflexive\":false,\
                 \"isUnsafe\":false,\"levelParams\":[],\"name\":{n},\"numIndices\":0,\
                 \"numNested\":0,\"numParams\":0,\"type\":0}}"
            )
        })
        .collect();
    format!(
        "{{\"inductive\":{{\"ctors\":[{}],\"recs\":[{}],\"types\":[{}]}}}}",
        ct.join(","),
        rc.join(","),
        ty.join(",")
    )
}

#[test]
fn temp_output_guard_cleanup_and_sysroot_inventory_dir_policy() {
    let tmp = TempDir::new().unwrap();
    let cache = tmp.path().join("cache.ndjson");
    write_ndjson(&cache, "Base 1:item", "S 0 0 | A 2");

    // Step-8 conflict occurs after TempOutputGuard creation and Batch-1 write.
    let conflict_suf = tmp.path().join("conflict_suf.ndjson");
    write_ndjson(&conflict_suf, "Base 1:item", r#"{"il":1,"succ":0} | S 0 1 | A 2"#);
    let out_sub = tmp.path().join("out_sub");
    fs::create_dir_all(&out_sub).unwrap();
    let out_path = out_sub.join("merged.ndjson");
    let err = merge_ndjson(&single_cfg(&cache, &conflict_suf, &out_path)).unwrap_err();
    assert!(matches!(err, MergeError::Conflict(_)));
    assert_eq!(err.exit_code(), exit_code::UNRESOLVED_OR_CONFLICT);
    assert!(!out_path.exists());
    assert!(fs::read_dir(&out_sub).unwrap().next().is_none());

    // Directory inventory path must fail with SealPolicy, not Io.
    let missing_suf = tmp.path().join("missing_suf.ndjson");
    write_ndjson(&missing_suf, "Sys 1:missing Use", "S 0 0 | C 1 2 | T 3 1");
    let inv_dir = tmp.path().join("inv_dir");
    fs::create_dir_all(&inv_dir).unwrap();
    let cfg = supp_cfg(
        &cache,
        &missing_suf,
        &out_path,
        &inv_dir,
        &tmp.path().join("unused_bin"),
        &tmp.path().join("unused_stdlib"),
    );
    let err = merge_ndjson(&cfg).unwrap_err();
    assert!(matches!(err, MergeError::SealPolicy(_)));
    assert!(err.to_string().contains("symlinks are disallowed"));
    assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE);
}

#[test]
fn remap_names_levels_exprs_mutual_inductive_and_dedup() {
    let tmp = TempDir::new().unwrap();
    let cache = tmp.path().join("cache.ndjson");
    let ind = ind_json(&[(7, 9, 11), (8, 10, 12)], "1", 3);
    let def_mut = "{\"def\":{\"all\":[5,6],\"hints\":\"abbrev\",\"levelParams\":[1,2],\
\"name\":5,\"safety\":\"safe\",\"type\":0,\"value\":12}}";
    let body = format!(
        r#"{{"il":1,"succ":0}} | {{"il":2,"param":1}} | {{"il":3,"succ":1}} |
{{"il":4,"param":2}} | {{"il":5,"max":[1,2]}} | {{"il":6,"imax":[3,4]}} |
S 0 0 | S 1 1 | {{"ie":2,"natVal":"7"}} | {{"bvar":0,"ie":3}} |
{{"ie":4,"letE":{{"body":3,"name":13,"nondep":true,"type":1,"value":2}}}} |
{{"bvar":1,"ie":5}} | {{"ie":6,"proj":{{"idx":0,"struct":5,"typeName":7}}}} |
S 7 5 | S 8 6 | P 9 8 7 | P 10 4 6 | P 11 10 9 |
{{"ie":12,"mdata":{{"data":{{"tag":"a"}},"expr":11}}}} | A 14 | {ind} | {def_mut} | A 4"#
    );
    write_ndjson(&cache, "u v Foo 3#2 MutA MutB IndA IndB 7:mk 8:mk 7:rec 8:rec x Nat", &body);

    let suffix = tmp.path().join("suffix.ndjson");
    write_ndjson(
        &suffix,
        "Foo 1#2 MutA IndA Proof 5:main",
        "S 0 0 | {\"ie\":1,\"natVal\":\"7\"} | C 2 2 | C 3 3 | C 4 4 | \
         P 5 2 1 | P 6 5 3 | P 7 6 4 | T 6 7",
    );

    let out = tmp.path().join("merged.ndjson");
    let stats = merge_ndjson(&single_cfg(&cache, &suffix, &out)).unwrap();
    let out_text = fs::read_to_string(&out).unwrap();
    assert!(stats.out_lines > 0);
    assert_eq!(stats.out_lines, out_text.lines().count());
    assert_eq!(stats.suffix_emitted, 1);
    assert_eq!(stats.expr_dedup_hits, 3);

    let merged = load_single_stream(&out, None, "merged", None).unwrap();
    let foo2 = CanonName::parse_lean_name("Foo.2").unwrap();
    assert!(merged.decl_of.contains_key(&foo2));
    assert!(merged.names.iter().any(|n| matches!(n, CompactName::Num(_, 2))));

    let is_param = |id: u32, want: &str| {
        matches!(
            merged.levels[id as usize],
            CompactLevel::Param(p) if merged.name_str(p) == want
        )
    };
    let is_succ2 = |id: u32| {
        matches!(
            merged.levels[id as usize],
            CompactLevel::Succ(s) if matches!(merged.levels[s as usize], CompactLevel::Succ(0))
        )
    };
    assert!(merged.levels.iter().any(|l| {
        matches!(
            *l,
            CompactLevel::Max(a, b)
                if merged.levels[a as usize] == CompactLevel::Succ(0) && is_param(b, "u")
        )
    }));
    assert!(
        merged
            .levels
            .iter()
            .any(|l| { matches!(*l, CompactLevel::IMax(a, b) if is_succ2(a) && is_param(b, "v")) })
    );
    assert!(merged.exprs.iter().any(|e| matches!(e, CompactExpr::LetE { .. })));
    assert!(merged.exprs.iter().any(|e| matches!(
        e,
        CompactExpr::Proj { type_name, idx: 0, .. } if merged.name_str(*type_name) == "IndA"
    )));

    let muta_di = merged.decl_of[&CanonName::from_dotted("MutA")];
    match &merged.decls[muta_di] {
        CompactDecl::Def { level_params, all, .. } => {
            let lps: Vec<String> = level_params.iter().map(|&id| merged.name_str(id)).collect();
            let alls: Vec<String> = all.iter().map(|&id| merged.name_str(id)).collect();
            assert_eq!(lps, vec!["u", "v"]);
            assert_eq!(alls, vec!["MutA", "MutB"]);
        }
        other => panic!("expected Def for MutA, got {other:?}"),
    }
    let inda_di = merged.decl_of[&CanonName::from_dotted("IndA")];
    match &merged.decls[inda_di] {
        CompactDecl::Inductive { types, ctors, recs } => {
            assert_eq!((types.len(), ctors.len(), recs.len()), (2, 2, 2));
        }
        other => panic!("expected Inductive for IndA, got {other:?}"),
    }
}

#[test]
fn walk_reachable_quot_co_selection_via_dep_and_inductive_intro() {
    let tmp = TempDir::new().unwrap();

    // Part A: suffix -> Cache.Helper -> Quot.lift queues entire Quot family.
    let cache_a = tmp.path().join("cache_a.ndjson");
    write_ndjson(&cache_a, "Cache 1:Helper Quot 3:lift", "S 0 0 | C 1 4 | T 2 1");
    let suf_a = tmp.path().join("suf_a.ndjson");
    write_ndjson(&suf_a, "Cache 1:Helper Proof 3:p", "S 0 0 | C 1 2 | T 4 1");
    match merge_ndjson(&single_cfg(&cache_a, &suf_a, &tmp.path().join("out_a.ndjson"))).unwrap_err()
    {
        MergeError::Unresolved { missing, .. } => {
            assert_eq!(missing, vec!["Eq", "Quot", "Quot.ind", "Quot.lift", "Quot.mk"]);
        }
        other => panic!("expected Unresolved, got {other:?}"),
    }

    // Part B: inductive introducing [Aux, Aux.mk, Quot.ind] reached via Aux.
    let cache_b = tmp.path().join("cache_b.ndjson");
    let ind_b = ind_json(&[(1, 2, 4)], "", 1);
    write_ndjson(
        &cache_b,
        "Aux 1:mk Quot 3:ind",
        &format!("S 0 0 | {{\"bvar\":0,\"ie\":1}} | {ind_b}"),
    );
    let suf_b = tmp.path().join("suf_b.ndjson");
    write_ndjson(&suf_b, "Aux UseAux", "S 0 0 | C 1 1 | T 2 1");
    match merge_ndjson(&single_cfg(&cache_b, &suf_b, &tmp.path().join("out_b.ndjson"))).unwrap_err()
    {
        MergeError::Unresolved { missing, .. } => {
            assert_eq!(missing, vec!["Eq", "Quot", "Quot.lift", "Quot.mk"]);
        }
        other => panic!("expected Unresolved, got {other:?}"),
    }
}

#[cfg(unix)]
#[test]
fn supplement_reversed_quot_order_and_batch1_taint_split() {
    let tmp = TempDir::new().unwrap();
    let stdlib = tmp.path().join("stdlib");
    fs::create_dir_all(&stdlib).unwrap();

    // Part A: reversed-order Quot family in supplement exercises acyclic edges.
    let cache_q = tmp.path().join("cache_q.ndjson");
    write_ndjson(&cache_q, "Keep", "S 0 0 | A 1");
    let suf_q = tmp.path().join("suf_q.ndjson");
    write_ndjson(&suf_q, "Quot 1:ind UseQ", "S 0 0 | C 1 2 | T 3 1");
    let supp_q = tmp.path().join("supp_q.ndjson");
    write_ndjson(
        &supp_q,
        "Eq Quot 2:mk 2:lift 2:ind",
        "S 0 0 | Q ind 5 | Q lift 4 | Q ctor 3 | Q type 2 | A 1",
    );
    let inv_q = tmp.path().join("inv_q.json");
    let inv_s = |syms: &[&str]| {
        let items: Vec<String> = syms.iter().map(|s| format!("\"{s}\":\"Init.Core\"")).collect();
        format!("{{{}}}", items.join(","))
    };
    fs::write(&inv_q, inv_s(&["Eq", "Quot", "Quot.mk", "Quot.lift", "Quot.ind"])).unwrap();
    let le_q = write_stub_exporter(&tmp.path().join("bin_q"), &supp_q);
    let out_q = tmp.path().join("out_q.ndjson");
    merge_ndjson(&supp_cfg(&cache_q, &suf_q, &out_q, &inv_q, &le_q, &stdlib)).unwrap();
    let mq = load_single_stream(&out_q, None, "mq", None).unwrap();
    let pos_q = |s: &str| mq.decl_of[&CanonName::from_dotted(s)];
    assert!(pos_q("Eq") < pos_q("Quot") && pos_q("Quot") < pos_q("Quot.mk"));
    assert!(pos_q("Quot.mk") < pos_q("Quot.lift") && pos_q("Quot.mk") < pos_q("Quot.ind"));

    // Part B: split_closed_batch1 taint through App/Lam/LetE/Proj/MData + Quot.
    let cache_b = tmp.path().join("cache_batch.ndjson");
    write_ndjson(
        &cache_b,
        "Nat 1:supp Cache 3:Def 3:Caller Quot 6:mk x",
        r#"S 0 0 | C 1 2 | {"ie":2,"mdata":{"data":{"k":"v"},"expr":1}} |
{"ie":3,"proj":{"idx":0,"struct":2,"typeName":1}} |
{"ie":4,"letE":{"body":0,"name":8,"nondep":true,"type":0,"value":3}} |
{"ie":5,"lam":{"binderInfo":"default","body":4,"name":8,"type":0}} |
P 6 5 0 | C 7 4 | D 4 6 | D 5 7 | Q type 6 | Q ctor 7 | A 1"#,
    );
    let suf_b = tmp.path().join("suf_batch.ndjson");
    write_ndjson(
        &suf_b,
        "Cache 1:Caller Quot 3:mk Goal",
        "S 0 0 | C 1 2 | C 2 4 | P 3 1 2 | T 5 3",
    );
    let supp_b = tmp.path().join("supp_batch.ndjson");
    write_ndjson(
        &supp_b,
        "Nat 1:supp Eq Quot 4:lift 4:ind",
        "S 0 0 | A 2 | A 3 | Q lift 5 | Q ind 6",
    );
    let inv_b = tmp.path().join("inv_b.json");
    fs::write(&inv_b, inv_s(&["Nat.supp", "Eq", "Quot.lift", "Quot.ind"])).unwrap();
    let le_b = write_stub_exporter(&tmp.path().join("bin_b"), &supp_b);
    let out_b = tmp.path().join("out_batch.ndjson");
    merge_ndjson(&supp_cfg(&cache_b, &suf_b, &out_b, &inv_b, &le_b, &stdlib)).unwrap();
    let mb = load_single_stream(&out_b, None, "mb", None).unwrap();
    let pos_b = |s: &str| mb.decl_of[&CanonName::from_dotted(s)];
    assert!(pos_b("Nat.supp") < pos_b("Cache.Def") && pos_b("Cache.Def") < pos_b("Cache.Caller"));
    assert!(pos_b("Eq") < pos_b("Quot") && pos_b("Quot") < pos_b("Quot.mk"));
}
