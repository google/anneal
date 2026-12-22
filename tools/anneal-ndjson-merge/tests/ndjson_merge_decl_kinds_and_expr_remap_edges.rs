// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_ndjson_merge`: decl kinds, `BinderInfo`,
//! JSON string escaping, implicit `Nat`/`String` closure, and malformed input.

#![forbid(unsafe_code)]

use std::{fs, os::unix::fs::PermissionsExt as _, path::PathBuf};

use anneal_ndjson_merge::{
    MergeConfig, MergeError, PrefixInput, SysrootSupplementConfig, exit_code, merge_ndjson,
    ndjson::{
        BinderInfo, CanonName, CompactDecl, CompactExpr, CompactName, DefinitionSafety, QuotKind,
        ReducibilityHints, parse_ndjson_bytes,
    },
};
use tempfile::TempDir;

fn meta_line() -> String {
    "{\"meta\":{\"exporter\":{\"name\":\"leanexport\",\"version\":\"3.1.0\"},\
     \"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"0123456789abcdef\",\
     \"version\":\"4.35.0\"}}}"
        .to_owned()
}

fn ax_key() -> String {
    ["ax", "iom"].join("")
}

fn ax_line(name_id: u32, lps: &str, ty_id: u32, is_unsafe: bool) -> String {
    let k = ax_key();
    format!(
        "{{\"{k}\":{{\"isUnsafe\":{is_unsafe},\"levelParams\":{lps},\
         \"name\":{name_id},\"type\":{ty_id}}}}}"
    )
}

fn n_str(id: u32, pre: u32, s: &str) -> String {
    format!(r#"{{"in":{id},"str":{{"pre":{pre},"str":"{s}"}}}}"#)
}

fn c_expr(id: u32, name: u32, us: &str) -> String {
    format!(r#"{{"ie":{id},"const":{{"name":{name},"us":{us}}}}}"#)
}

fn app_expr(id: u32, f: u32, a: u32) -> String {
    format!(r#"{{"ie":{id},"app":{{"fn":{f},"arg":{a}}}}}"#)
}

fn def_line(name_id: u32, hints: &str, lps: &str, safety: &str, ty: u32, val: u32) -> String {
    format!(
        "{{\"def\":{{\"all\":[{name_id}],\"hints\":{hints},\"levelParams\":{lps},\
         \"name\":{name_id},\"safety\":\"{safety}\",\"type\":{ty},\"value\":{val}}}}}"
    )
}

fn binder_line(id: u32, kind: &str, bi: &str, body: u32, name: u32, ty: u32) -> String {
    format!(
        "{{\"ie\":{id},\"{kind}\":{{\"binderInfo\":\"{bi}\",\"body\":{body},\
         \"name\":{name},\"type\":{ty}}}}}"
    )
}

fn single_cfg(prefix: PathBuf, suffix: PathBuf, out: PathBuf) -> MergeConfig {
    MergeConfig {
        prefix: PrefixInput::SingleFile { cache_path: prefix, expect_zstd_sha256: None },
        suffix_path: suffix,
        out_path: out,
        supplement: None,
        no_supp: true,
        threads: 1,
        drop_decls: Vec::new(),
    }
}

#[test]
fn roundtrip_decl_variants_binder_infos_and_json_escaping() {
    let dir = TempDir::new().unwrap();
    let esc_raw = "q\"u\\o\nt\t\x07";
    let esc_json = serde_json::to_string(esc_raw).unwrap();
    let meta = meta_line();

    let mut prefix_lines = vec![meta.clone()];
    for (idx, item) in "0:T|1:opUnsafe|1:opSafe|1:axUnsafe|1:defUnsafe|1:defPartial|\
         0:Quot|7:mk|7:lift|7:ind|0:String|11:ofList|0:Char|13:ofNat|0:u|0:v|0:Eq"
        .split('|')
        .enumerate()
    {
        let (p, s) = item.split_once(':').unwrap();
        prefix_lines.push(n_str(1 + idx as u32, p.parse().unwrap(), s));
    }
    prefix_lines.extend([
        format!(r#"{{"in":18,"str":{{"pre":0,"str":{esc_json}}}}}"#),
        r#"{"il":1,"succ":0}"#.to_owned(),
        r#"{"il":2,"param":15}"#.to_owned(),
        r#"{"il":3,"param":16}"#.to_owned(),
        r#"{"il":4,"max":[2,3]}"#.to_owned(),
        r#"{"il":5,"imax":[1,4]}"#.to_owned(),
        r#"{"ie":0,"sort":1}"#.to_owned(),
        r#"{"ie":1,"sort":5}"#.to_owned(),
        r#"{"ie":2,"bvar":0}"#.to_owned(),
        binder_line(3, "forallE", "implicit", 2, 18, 0),
        binder_line(4, "forallE", "strictImplicit", 3, 18, 0),
        binder_line(5, "forallE", "instImplicit", 4, 18, 0),
        binder_line(6, "lam", "strictImplicit", 2, 18, 0),
        binder_line(7, "lam", "instImplicit", 6, 18, 0),
        format!(r#"{{"ie":8,"strVal":{esc_json}}}"#),
        c_expr(9, 2, "[]"),
        c_expr(10, 3, "[]"),
        c_expr(11, 4, "[]"),
        c_expr(12, 5, "[2,3]"),
        c_expr(13, 6, "[2]"),
    ]);
    for (id, name) in [(14, 7), (15, 8), (16, 9), (17, 10)] {
        prefix_lines.push(c_expr(id, name, "[2]"));
    }
    let mut cur = 9;
    for (idx, arg) in [10, 11, 12, 13, 14, 15, 16, 17, 8].into_iter().enumerate() {
        let next_id = 18 + idx as u32;
        prefix_lines.push(app_expr(next_id, cur, arg));
        cur = next_id;
    }
    prefix_lines.extend([
        ax_line(11, "[]", 0, false),
        ax_line(17, "[]", 0, false),
        def_line(12, "\"abbrev\"", "[]", "safe", 0, 2),
        def_line(14, "\"abbrev\"", "[]", "safe", 0, 2),
        r#"{"quot":{"kind":"type","levelParams":[15],"name":7,"type":0}}"#.to_owned(),
        r#"{"quot":{"kind":"ctor","levelParams":[15],"name":8,"type":0}}"#.to_owned(),
        r#"{"quot":{"kind":"lift","levelParams":[15],"name":9,"type":0}}"#.to_owned(),
        r#"{"quot":{"kind":"ind","levelParams":[15],"name":10,"type":0}}"#.to_owned(),
        r#"{"opaque":{"all":[2],"isUnsafe":true,"levelParams":[],"name":2,"type":5,"value":7}}"#
            .into(),
        r#"{"opaque":{"all":[3],"isUnsafe":false,"levelParams":[],"name":3,"type":5,"value":7}}"#
            .into(),
        ax_line(4, "[]", 1, true),
        def_line(5, r#"{"regular":42}"#, "[15,16]", "unsafe", 5, 7),
        def_line(6, "\"opaque\"", "[15]", "partial", 5, 8),
        format!(r#"{{"thm":{{"all":[1],"levelParams":[15,16],"name":1,"type":0,"value":{cur}}}}}"#),
    ]);
    let suffix_lines = vec![
        meta,
        n_str(1, 0, "T"),
        n_str(2, 0, "Proof"),
        n_str(3, 2, "main"),
        n_str(4, 0, "alt"),
        r#"{"il":1,"succ":0}"#.to_owned(),
        r#"{"ie":0,"sort":1}"#.to_owned(),
        r#"{"ie":1,"bvar":0}"#.to_owned(),
        // Identical shape with different binder name (`alt`) triggers dedup.
        binder_line(2, "forallE", "implicit", 1, 4, 0),
        format!(r#"{{"ie":3,"strVal":{esc_json}}}"#),
        c_expr(4, 1, "[1,1]"),
        app_expr(5, 4, 2),
        app_expr(6, 5, 3),
        r#"{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":6}}"#.to_owned(),
    ];

    let prefix = dir.path().join("prefix.ndjson");
    let suffix = dir.path().join("suffix.ndjson");
    let out = dir.path().join("merged.ndjson");
    fs::write(&prefix, format!("{}\n", prefix_lines.join("\n"))).unwrap();
    fs::write(&suffix, format!("{}\n", suffix_lines.join("\n"))).unwrap();

    let stats = merge_ndjson(&single_cfg(prefix, suffix, out.clone())).unwrap();
    assert_eq!(
        stats.expr_dedup_hits, 4,
        "expected sort, bvar, forallE, and strVal dedup hits: {stats:?}"
    );

    let raw_out = fs::read(&out).unwrap();
    let parsed = parse_ndjson_bytes(&raw_out, "merged", 1024 * 1024).unwrap();
    assert!(
        !parsed.names.iter().any(|n| matches!(n, CompactName::Str(_, s) if s.as_ref() == "alt")),
        "deduped binder name `alt` must not remain in parsed.names: {:?}",
        parsed.names
    );
    let implicit_forall_count = parsed
        .exprs
        .iter()
        .filter(|e| matches!(e, CompactExpr::ForallE { binder_info: BinderInfo::Implicit, .. }))
        .count();
    assert_eq!(implicit_forall_count, 1, "expected 1 deduped Implicit ForallE");

    let decl = |k: &str| &parsed.decls[parsed.decl_of[&CanonName::from_dotted(k)]];
    assert!(matches!(decl("T.opUnsafe"), CompactDecl::Opaque { is_unsafe: true, .. }));
    assert!(matches!(decl("T.opSafe"), CompactDecl::Opaque { is_unsafe: false, .. }));
    assert!(matches!(
        decl("T.defUnsafe"),
        CompactDecl::Def {
            hints: ReducibilityHints::Regular(42),
            safety: DefinitionSafety::Unsafe,
            ..
        }
    ));
    assert!(matches!(
        decl("T.defPartial"),
        CompactDecl::Def { safety: DefinitionSafety::Partial, .. }
    ));

    for (name, want) in [
        ("Quot", QuotKind::Type),
        ("Quot.mk", QuotKind::Ctor),
        ("Quot.lift", QuotKind::Lift),
        ("Quot.ind", QuotKind::Ind),
    ] {
        let d = decl(name);
        assert!(matches!(d, CompactDecl::Quot { kind, .. } if *kind == want), "{name}: {d:?}");
    }
    assert!(!matches!(
        decl("T.axUnsafe"),
        CompactDecl::Def { .. }
            | CompactDecl::Thm { .. }
            | CompactDecl::Opaque { .. }
            | CompactDecl::Quot { .. }
            | CompactDecl::Inductive { .. }
    ));
    let exp_ax = format!("\"{}\":{{\"isUnsafe\":true", ax_key());
    assert!(String::from_utf8(raw_out).unwrap().contains(&exp_ax));

    for bi in [BinderInfo::Implicit, BinderInfo::StrictImplicit, BinderInfo::InstImplicit] {
        assert!(parsed.exprs.iter().any(|e| {
            matches!(e, CompactExpr::ForallE { binder_info, .. } if *binder_info == bi)
        }));
        if bi != BinderInfo::Implicit {
            assert!(parsed.exprs.iter().any(|e| {
                matches!(e, CompactExpr::Lam { binder_info, .. } if *binder_info == bi)
            }));
        }
    }
    assert!(parsed.str_lits.iter().any(|s| s.as_ref() == esc_raw));
    assert!(
        parsed.names.iter().any(|n| matches!(n, CompactName::Str(_, s) if s.as_ref() == esc_raw))
    );
}

#[test]
fn implicit_nat_and_str_closure_pulls_cache_and_supplement() {
    let dir = TempDir::new().unwrap();
    let meta = meta_line();
    let prim_lines = [
        n_str(1, 0, "Nat"),
        n_str(2, 0, "String"),
        n_str(3, 2, "ofList"),
        n_str(4, 0, "Char"),
        n_str(5, 4, "ofNat"),
        r#"{"il":1,"succ":0}"#.to_owned(),
        r#"{"ie":0,"sort":1}"#.to_owned(),
    ];
    let prim_decls: Vec<String> =
        [1, 2, 3, 5].into_iter().map(|i| ax_line(i, "[]", 0, false)).collect();

    // Case A: suffix uses natVal and strVal without explicit const refs.
    let mut cache_a_lines = vec![meta.clone()];
    cache_a_lines.extend(prim_lines.iter().cloned());
    cache_a_lines.extend([
        n_str(6, 0, "Unused"),
        n_str(7, 6, "extra"),
        r#"{"ie":1,"sort":0}"#.to_owned(),
    ]);
    cache_a_lines.extend(prim_decls.iter().cloned());
    cache_a_lines
        .push(r#"{"thm":{"all":[7],"levelParams":[],"name":7,"type":1,"value":1}}"#.into());

    let suffix_lines = vec![
        meta.clone(),
        n_str(1, 0, "U"),
        n_str(2, 1, "natFn"),
        n_str(3, 1, "strFn"),
        r#"{"il":1,"succ":0}"#.to_owned(),
        r#"{"ie":0,"sort":1}"#.to_owned(),
        r#"{"ie":1,"natVal":"7"}"#.to_owned(),
        r#"{"ie":2,"strVal":"hi"}"#.to_owned(),
        def_line(2, "\"abbrev\"", "[]", "safe", 0, 1),
        def_line(3, "\"abbrev\"", "[]", "safe", 0, 2),
    ];

    let cache_a = dir.path().join("cache_a.ndjson");
    let suffix = dir.path().join("suffix.ndjson");
    let out_a = dir.path().join("out_a.ndjson");
    fs::write(&cache_a, format!("{}\n", cache_a_lines.join("\n"))).unwrap();
    fs::write(&suffix, format!("{}\n", suffix_lines.join("\n"))).unwrap();
    let stats_a = merge_ndjson(&single_cfg(cache_a, suffix.clone(), out_a.clone())).unwrap();
    assert_eq!(stats_a.selected_prefix_decls, 4);
    let parsed_a = parse_ndjson_bytes(&fs::read(&out_a).unwrap(), "out_a", 1024 * 1024).unwrap();
    for expected in ["Nat", "String", "Char.ofNat", "String.ofList"] {
        assert!(
            parsed_a.decl_of.contains_key(&CanonName::from_dotted(expected)),
            "missing {expected}"
        );
    }
    assert!(!parsed_a.decl_of.contains_key(&CanonName::from_dotted("Unused.extra")));

    // Case B: missing from cache -> supplement emits primitives before suffix.
    let cache_b = dir.path().join("cache_b.ndjson");
    fs::write(
        &cache_b,
        format!(
            "{meta}\n{}\n{}\n{{\"il\":1,\"succ\":0}}\n{{\"ie\":0,\"sort\":1}}\n{}\n",
            n_str(1, 0, "Base"),
            n_str(2, 1, "id"),
            def_line(2, "\"abbrev\"", "[]", "safe", 0, 0),
        ),
    )
    .unwrap();
    let inv = dir.path().join("inv.json");
    let inv_json = "{\"Nat\":\"Init.Core\",\"String\":\"Init.Core\",\
        \"Char.ofNat\":\"Init.Core\",\"String.ofList\":\"Init.Core\"}";
    fs::write(&inv, inv_json).unwrap();
    let stdlib = dir.path().join("stdlib");
    fs::create_dir_all(&stdlib).unwrap();
    let mut supp_payload = vec![meta];
    supp_payload.extend(prim_lines);
    supp_payload.extend(prim_decls);
    let exporter = dir.path().join("leanexport.sh");
    fs::write(
        &exporter,
        format!(
            "#!/bin/sh\nwhile IFS= read -r l; do printf '%s\\n' \"$l\"; done <<'EOF'\n{}\nEOF\n",
            supp_payload.join("\n")
        ),
    )
    .unwrap();
    fs::set_permissions(&exporter, fs::Permissions::from_mode(0o755)).unwrap();

    let out_b = dir.path().join("out_b.ndjson");
    let mut cfg = single_cfg(cache_b, suffix, out_b.clone());
    cfg.no_supp = false;
    cfg.supplement = Some(SysrootSupplementConfig {
        inventory_path: inv,
        expect_inventory_sha256: None,
        leanexport_bin: exporter,
        stdlib_dir: stdlib,
    });
    let stats_b = merge_ndjson(&cfg).unwrap();
    assert!(stats_b.sysroot_supplement.invoked);
    assert_eq!(stats_b.sysroot_supplement.supp_emitted, 4);
    let parsed_b = parse_ndjson_bytes(&fs::read(&out_b).unwrap(), "out_b", 1024 * 1024).unwrap();
    let suf = parsed_b.decl_of[&CanonName::from_dotted("U.natFn")];
    assert!(
        parsed_b.decl_of[&CanonName::from_dotted("Nat")] < suf
            && parsed_b.decl_of[&CanonName::from_dotted("String")] < suf
    );
}

#[test]
fn malformed_ndjson_rejects_unknown_enums_empty_inductive_and_dups() {
    let meta = meta_line();
    let hdr = format!(
        "{meta}\n{}\n{}\n{{\"il\":1,\"succ\":0}}\n{{\"ie\":0,\"sort\":1}}",
        n_str(1, 0, "A"),
        n_str(2, 0, "x"),
    );

    let empty_ind_recs = "{\"inductive\":{\"ctors\":[],\"recs\":[{\"all\":[1],\
        \"isUnsafe\":false,\"k\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,\
        \"numMinors\":0,\"numMotives\":0,\"numParams\":0,\"rules\":[],\"type\":0}],\"types\":[]}}";
    let empty_ind_types = "{\"inductive\":{\"ctors\":[],\"recs\":[],\"types\":[{\"all\":[1],\
        \"ctors\":[],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,\"levelParams\":[],\
        \"name\":1,\"numIndices\":0,\"numNested\":0,\"numParams\":0,\"type\":0}]}}";
    let bad_quot = r#"{"quot":{"kind":"rec","levelParams":[],"name":1,"type":0}}"#;
    let bad_mdata = r#"{"ie":1,"mdata":{"data":{"k":"1","k":"2"},"expr":0}}"#;
    let dup_str = r#"{"in":1,"str":{"pre":0,"str":"A"},"str":{"pre":0,"str":"B"}}"#;

    let cases = [
        format!("{hdr}\n{}\n", def_line(1, "\"opaque\"", "[]", "unsafe_ish", 0, 0)),
        format!("{hdr}\n{bad_quot}\n"),
        format!("{hdr}\n{}\n", binder_line(1, "forallE", "hidden", 0, 2, 0)),
        format!("{hdr}\n{}\n", binder_line(1, "lam", "hidden", 0, 2, 0)),
        format!("{hdr}\n{}\n", def_line(1, "\"inline\"", "[]", "safe", 0, 0)),
        format!("{hdr}\n{}\n", def_line(1, r#"{"bad":1}"#, "[]", "safe", 0, 0)),
        format!("{hdr}\n{}\n", def_line(1, "{}", "[]", "safe", 0, 0)),
        format!("{hdr}\n{empty_ind_recs}\n"),
        format!("{hdr}\n{empty_ind_types}\n"),
        format!("{meta}\n{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"\"}}}}\n"),
        format!("{hdr}\n{bad_mdata}\n"),
        format!("{meta}\n{dup_str}\n"),
    ];

    for (idx, payload) in cases.iter().enumerate() {
        let err = parse_ndjson_bytes(payload.as_bytes(), "bad", 1024 * 1024).unwrap_err();
        assert_eq!(err.exit_code(), exit_code::POLICY_OR_USAGE, "case {idx}: {err}");
        assert!(matches!(err, MergeError::MalformedNdjson(_)), "case {idx}: {err:?}");
    }
}
