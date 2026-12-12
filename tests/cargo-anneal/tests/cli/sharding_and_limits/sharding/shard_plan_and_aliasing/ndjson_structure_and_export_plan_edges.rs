// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeMap, BTreeSet},
    io::BufReader,
};

use cargo_anneal::ndjson_comparator::{
    CanonicalArena, PINNED_INIT_PRIMITIVES, StructuralCompareRequest, TargetConstOrigin,
    TargetOriginRole, parse_ndjson_reader, plan_expected_export, plan_sysroot_pin_export,
    verify_ndjson_structure,
};
use serde_json::{Value, json};

const META_V31: &str = concat!(
    r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"#,
    r#""format":{"version":"3.1.0"},"#,
    r#""lean":{"githash":"0000000000000000000000000000000000000000","version":"4.35.0"}}}"#,
);

fn origin(module: &str, role: TargetOriginRole, paired_unsafe_rec: bool) -> TargetConstOrigin {
    TargetConstOrigin { module: module.to_owned(), role, paired_unsafe_rec }
}

fn def_val(id: u64, ty: u64, val: u64) -> Value {
    json!({"def": {"all": [id], "hints": "abbrev", "levelParams": [],
        "name": id, "safety": "safe", "type": ty, "value": val}})
}

fn ind_rec(types: Vec<Value>, ctors: Vec<Value>, recs: Vec<Value>) -> String {
    json!({"inductive":{"types":types,"ctors":ctors,"recs":recs}}).to_string()
}

fn ind_info(id: u64, np: u64, lps: Vec<u64>, all: Vec<u64>, cs: Vec<u64>, nest: u64) -> Value {
    json!({"name": id, "levelParams": lps, "type": 0, "numParams": np, "numIndices": 0,
        "all": all, "ctors": cs, "numNested": nest,
        "isRec": false, "isUnsafe": false, "isReflexive": false})
}

fn ctor_info(id: u64, ind: u64, cidx: u64, nparams: u64, lps: Vec<u64>) -> Value {
    json!({"name": id, "levelParams": lps, "type": 0, "induct": ind,
        "cidx": cidx, "numParams": nparams, "numFields": 0, "isUnsafe": false})
}

fn rec_info(id: u64, all: Vec<u64>, rules: Vec<Value>) -> Value {
    json!({
        "name":id,"levelParams":[],"type":0,"all":all,"numParams":0,"numIndices":0,
        "numMotives":1,"numMinors":0,"k":false,"isUnsafe":false,"rules":rules
    })
}

fn valid_ind_env(lines: &[String]) -> String {
    let mut out = vec![META_V31.to_owned(), r#"{"ie":0,"sort":0}"#.to_owned()];
    out.extend_from_slice(lines);
    out.join("\n") + "\n"
}

fn intern_all(names: &[&str]) -> (Vec<String>, BTreeMap<String, u64>) {
    let (mut lines, mut ids, mut next) = (Vec::new(), BTreeMap::new(), 1u64);
    for d in names {
        let (mut cur, mut pref) = (0u64, String::new());
        for seg in d.split('.') {
            if !pref.is_empty() {
                pref.push('.');
            }
            pref.push_str(seg);
            cur = *ids.entry(pref.clone()).or_insert_with(|| {
                let id = next;
                next += 1;
                lines.push(json!({"in":id,"str":{"pre":cur,"str":seg}}).to_string());
                id
            });
        }
        ids.insert((*d).to_owned(), cur);
    }
    (lines, ids)
}

fn init_prims_only(skip: Option<&str>, add_classical_def: bool) -> String {
    let mut names: Vec<&str> =
        PINNED_INIT_PRIMITIVES.iter().copied().filter(|p| skip != Some(*p)).collect();
    if add_classical_def {
        names.push("Classical.choice");
    }
    let (mut lines, ids) = intern_all(&names);
    lines.push(r#"{"ie":0,"sort":0}"#.to_owned());
    for n in names {
        lines.push(def_val(ids[n], 0, 0).to_string());
    }
    format!("{META_V31}\n{}\n", lines.join("\n"))
}

fn run_struct(init_s: &str, pins_s: &str, exp_s: &str, prf_s: &str) -> (i32, String) {
    let mut a = CanonicalArena::new();
    let parse = |s: &str, a: &mut CanonicalArena, l: &str| {
        parse_ndjson_reader(BufReader::new(s.as_bytes()), a, l).map_err(|e| (e.code, e.message))
    };
    let (ie, pe, ee, fe) = match (
        parse(init_s, &mut a, "i"),
        parse(pins_s, &mut a, "p"),
        parse(exp_s, &mut a, "e"),
        parse(prf_s, &mut a, "f"),
    ) {
        (Ok(i), Ok(p), Ok(e), Ok(f)) => (i, p, e, f),
        (Err(e), _, _, _) | (_, Err(e), _, _) | (_, _, Err(e), _) | (_, _, _, Err(e)) => return e,
    };
    let (sys, orig, ov) = (BTreeMap::new(), BTreeMap::new(), BTreeSet::new());
    let req = StructuralCompareRequest {
        theorem_name: "Proof.verify",
        expected_module: "Expected",
        expected_declaration: "Expected.claim",
        canonical_root: "Trusted.MirSemantics.UnitTheorem",
        subject_declaration: "Captured.program",
        specification_declaration: "Spec.specs",
        allow_sorry_in_proof: false,
        forbidden_expected_roots: BTreeSet::from(["Anneal".to_owned(), "Proof".to_owned()]),
        forbidden_expected_modules: BTreeSet::from(["Proof".to_owned()]),
        sysroot_const_to_module: &sys,
        target_const_origins: &orig,
        target_compiler_overrides: &ov,
    };
    let err = verify_ndjson_structure(&mut a, &ie, &pe, &ee, &fe, &req).unwrap_err();
    (err.code, err.message)
}

#[test]
fn export_plans_cover_transitivity_dedup_unsafe_rec_and_unrenderable_names() {
    let mut arena = CanonicalArena::new();
    let empty_plan = plan_sysroot_pin_export(&arena, &[], &BTreeMap::new()).unwrap();
    assert!(empty_plan.modules.is_empty() && empty_plan.roots.is_empty());

    // `Claim` -> `Sys.outer` -> `Sys.inner` plus disconnected `Sys.iso`.
    let (mut s_lines, s_ids) = intern_all(&["Claim", "Sys.outer", "Sys.inner", "Sys.iso"]);
    for (ie, nm) in [(1, "Sys.inner"), (2, "Sys.outer")] {
        s_lines.push(json!({"ie":ie,"const":{"name":s_ids[nm],"us":[]}}).to_string());
    }
    s_lines.push(def_val(s_ids["Sys.inner"], 0, 0).to_string());
    s_lines.push(def_val(s_ids["Sys.outer"], 0, 1).to_string());
    s_lines.push(def_val(s_ids["Sys.iso"], 0, 0).to_string());
    s_lines.push(def_val(s_ids["Claim"], 0, 2).to_string());
    let s_ndjson = valid_ind_env(&s_lines[..]);
    let s_env = parse_ndjson_reader(BufReader::new(s_ndjson.as_bytes()), &mut arena, "s").unwrap();
    let sys_map = BTreeMap::from([
        ("Sys.outer".to_owned(), "Init.Out".to_owned()),
        ("Sys.inner".to_owned(), "Init.In".to_owned()),
        ("Sys.iso".to_owned(), "Init.Out".to_owned()),
    ]);
    let plan = plan_sysroot_pin_export(&arena, &[&s_env, &s_env], &sys_map).unwrap();
    // `Sys.inner` is reachable via `Sys.outer`, so only frontier + `Sys.iso`.
    assert_eq!(plan.modules, vec!["Init.Out"]);
    assert_eq!(plan.roots, vec!["Sys.iso", "Sys.outer"]);

    // Unrenderable sysroot newline name fails closed (`code = 1`).
    let bad_sys = format!(
        "{META_V31}\n{}\n{}\n{}\n",
        json!({"in":1,"str":{"pre":0,"str":"Sys\nbad"}}),
        r#"{"ie":0,"sort":0}"#,
        def_val(1, 0, 0),
    );
    let bad_env = parse_ndjson_reader(BufReader::new(bad_sys.as_bytes()), &mut arena, "b").unwrap();
    let bad_map = BTreeMap::from([("Sys\nbad".to_owned(), "Init.Bad".to_owned())]);
    let err_sys = plan_sysroot_pin_export(&arena, &[&bad_env], &bad_map).unwrap_err();
    assert_eq!((err_sys.code, err_sys.phase.as_str()), (1, "ndjson-sysroot-pins"));
    assert!(err_sys.message.contains("cannot name sysroot constant"), "{err_sys}");

    // `plan_expected_export` dedups modules/roots, skips `_unsafe_rec`, covers
    // frontier + disconnected target decls, and rejects unrenderable names.
    let (mut p_lines, p_ids) =
        intern_all(&["Captured.inner", "Captured.program", "Captured.iso", "Proof.top"]);
    p_lines.push(json!({"ie":1,"const":{"name":p_ids["Captured.inner"],"us":[]}}).to_string());
    p_lines.push(json!({"ie":2,"const":{"name":p_ids["Captured.program"],"us":[]}}).to_string());
    p_lines.push(def_val(p_ids["Captured.inner"], 0, 0).to_string());
    p_lines.push(def_val(p_ids["Captured.program"], 0, 1).to_string());
    p_lines.push(def_val(p_ids["Captured.iso"], 0, 0).to_string());
    let top = p_ids["Proof.top"];
    p_lines.push(
        json!({"thm":{"all":[top],"levelParams":[],"name":top,"type":0,"value":2}}).to_string(),
    );
    let p_ndjson = valid_ind_env(&p_lines);
    let p_env = parse_ndjson_reader(BufReader::new(p_ndjson.as_bytes()), &mut arena, "p").unwrap();
    let orig = BTreeMap::from([
        ("Captured.program".to_owned(), origin("Cap", TargetOriginRole::Capture, false)),
        ("Captured.inner".to_owned(), origin("Cap", TargetOriginRole::Capture, false)),
        ("Captured.iso".to_owned(), origin("Cap", TargetOriginRole::Capture, false)),
        ("Spec.kept".to_owned(), origin("Spec", TargetOriginRole::Specification, false)),
        ("Spec.skip._unsafe_rec".to_owned(), origin("Spec", TargetOriginRole::Specification, true)),
    ]);
    let mods = vec!["Spec".to_owned(), "Expected".to_owned(), "Spec".to_owned()];
    let exp_plan =
        plan_expected_export(&mut arena, &p_env, &orig, &mods, "Expected.claim").unwrap();
    assert_eq!(exp_plan.modules, vec!["Expected", "Spec"]);
    assert_eq!(
        exp_plan.roots,
        vec!["Captured.iso", "Captured.program", "Expected.claim", "Spec.kept"]
    );

    let err_exp =
        plan_expected_export(&mut arena, &p_env, &orig, &mods[..1], "Expected.bad\nr").unwrap_err();
    assert_eq!((err_exp.code, err_exp.phase.as_str()), (1, "ndjson-export-expected"));
    assert!(err_exp.message.contains("cannot name target constant"), "{err_exp}");
}

#[test]
fn verify_ndjson_structure_meta_order_and_step2_init_checks() {
    let base = valid_ind_env(&[]);

    // 1. Metadata mismatches fail with code 2 across all 3 dependent exports.
    let diff = base.replacen("4.35.0", "4.36.0", 1);
    for (pins, exp, prf, needle) in [
        (&diff, &base, &base, "sysroot_pins NDJSON metadata differs"),
        (&base, &diff, &base, "expected_cone NDJSON metadata differs"),
        (&base, &base, &diff, "proof_full NDJSON metadata differs"),
    ] {
        let (code, msg) = run_struct(&base, pins, exp, prf);
        assert_eq!(code, 2, "{needle}: {msg}");
        assert!(msg.contains(needle), "expected {needle:?} in {msg}");
    }

    // 2. Closed/order errors: code 2 on trusted init/pins vs code 1 on exp/prf.
    let self_ref = valid_ind_env(&[
        r#"{"in":1,"str":{"pre":0,"str":"SelfA"}}"#.to_owned(),
        r#"{"ie":1,"const":{"name":1,"us":[]}}"#.to_owned(),
        def_val(1, 1, 0).to_string(),
    ]);
    assert_eq!(run_struct(&self_ref, &base, &base, &base).0, 2);
    let err_self = run_struct(&base, &base, &self_ref, &base);
    assert_eq!(err_self.0, 1);
    assert!(err_self.1.contains("refers to itself"), "{}", err_self.1);

    let fwd_ref = valid_ind_env(&[
        r#"{"in":1,"str":{"pre":0,"str":"FwdA"}}"#.to_owned(),
        r#"{"in":2,"str":{"pre":0,"str":"FwdB"}}"#.to_owned(),
        r#"{"ie":1,"const":{"name":2,"us":[]}}"#.to_owned(),
        def_val(1, 1, 0).to_string(),
        def_val(2, 0, 0).to_string(),
    ]);
    let err_fwd = run_struct(&base, &base, &base, &fwd_ref);
    assert_eq!(err_fwd.0, 1);
    assert!(err_fwd.1.contains("declares later"), "{}", err_fwd.1);

    let open_ref = valid_ind_env(&[
        r#"{"in":1,"str":{"pre":0,"str":"OpenA"}}"#.to_owned(),
        r#"{"in":2,"str":{"pre":0,"str":"MissingB"}}"#.to_owned(),
        r#"{"ie":1,"const":{"name":2,"us":[]}}"#.to_owned(),
        def_val(1, 1, 0).to_string(),
    ]);
    let err_open = run_struct(&base, &open_ref, &base, &base);
    assert_eq!(err_open.0, 2);
    assert!(err_open.1.contains("which it does not declare"), "{}", err_open.1);

    // 3. Step 2: missing primitive, missing standard decl, def for std decl.
    let miss_nat = init_prims_only(Some("Nat"), false);
    let e_nat = run_struct(&miss_nat, &miss_nat, &base, &base);
    assert_eq!(e_nat.0, 2);
    assert!(e_nat.1.contains("missing required primitive `Nat`"), "{}", e_nat.1);

    let all_prims = init_prims_only(None, false);
    let e_miss_ax = run_struct(&all_prims, &all_prims, &base, &base);
    assert_eq!(e_miss_ax.0, 2);
    assert!(
        e_miss_ax.1.contains("missing standard") && e_miss_ax.1.contains("Classical.choice"),
        "{}",
        e_miss_ax.1
    );

    let def_std = init_prims_only(None, true);
    let e_def_ax = run_struct(&def_std, &def_std, &base, &base);
    assert_eq!(e_def_ax.0, 2);
    assert!(e_def_ax.1.contains("unexpected kind `def` for standard"), "{}", e_def_ax.1);
}

#[test]
fn verify_ndjson_structure_inductive_block_validation_edges() {
    let base = valid_ind_env(&[]);
    let (names, ids) =
        intern_all(&["T", "T.mk", "T.rec", "T2", "T2.mk", "Ext", "Ext.mk", "Ext.rec"]);
    let (t, tmk, trec, t2, t2mk) = (ids["T"], ids["T.mk"], ids["T.rec"], ids["T2"], ids["T2.mk"]);
    let (ex, exmk, exrec) = (ids["Ext"], ids["Ext.mk"], ids["Ext.rec"]);
    let mk_env = |recs_lines: &[String]| {
        let mut all = names.clone();
        all.extend_from_slice(recs_lines);
        valid_ind_env(&all)
    };

    // Valid inductive block clears Step 1 and reaches Step 2 (`Nat` missing).
    let good_ind = mk_env(&[ind_rec(
        vec![ind_info(t, 0, vec![], vec![t], vec![tmk], 0)],
        vec![ctor_info(tmk, t, 0, 0, vec![])],
        vec![rec_info(trec, vec![t], vec![json!({"ctor":tmk,"nfields":0,"rhs":0})])],
    )]);
    assert!(run_struct(&base, &base, &good_ind, &base).1.contains("missing required primitive"));

    // Nested auxiliary rule allows external ctor iff `numNested != 0`.
    let ext_block = ind_rec(
        vec![ind_info(ex, 0, vec![], vec![ex], vec![exmk], 0)],
        vec![ctor_info(exmk, ex, 0, 0, vec![])],
        vec![rec_info(exrec, vec![ex], vec![])],
    );
    let aux_rule = vec![json!({"ctor":exmk,"nfields":0,"rhs":0})];
    let nested_ok = mk_env(&[
        ext_block.clone(),
        ind_rec(
            vec![ind_info(t, 0, vec![], vec![t], vec![tmk], 1)],
            vec![ctor_info(tmk, t, 0, 0, vec![])],
            vec![rec_info(trec, vec![t], aux_rule.clone())],
        ),
    ]);
    assert!(run_struct(&base, &base, &nested_ok, &base).1.contains("missing required primitive"));
    let non_nested_bad = mk_env(&[
        ext_block,
        ind_rec(
            vec![ind_info(t, 0, vec![], vec![t], vec![tmk], 0)],
            vec![ctor_info(tmk, t, 0, 0, vec![])],
            vec![rec_info(trec, vec![t], aux_rule)],
        ),
    ]);
    assert!(
        run_struct(&base, &base, &non_nested_bad, &base)
            .1
            .contains("which is not a constructor of the record")
    );

    // All remaining `check_inductive_block` structural invariant rejections:
    let cases = [
        (mk_env(&[ind_rec(vec![], vec![], vec![])]), "record declares no types"),
        (
            mk_env(&[ind_rec(
                vec![ind_info(t, 0, vec![], vec![t, t2], vec![tmk], 0)],
                vec![ctor_info(tmk, t, 0, 0, vec![])],
                vec![rec_info(trec, vec![t], vec![])],
            )]),
            "the mutual types of `T` differ",
        ),
        (
            mk_env(&[ind_rec(
                vec![
                    ind_info(t, 0, vec![], vec![t, t2], vec![tmk], 0),
                    ind_info(t2, 1, vec![], vec![t, t2], vec![t2mk], 0),
                ],
                vec![ctor_info(tmk, t, 0, 0, vec![]), ctor_info(t2mk, t2, 0, 1, vec![])],
                vec![rec_info(trec, vec![t, t2], vec![])],
            )]),
            "has other universe or parameters than `T`",
        ),
        (
            mk_env(&[ind_rec(
                vec![ind_info(t, 0, vec![], vec![t], vec![tmk], 0)],
                vec![ctor_info(tmk, t, 1, 0, vec![])],
                vec![rec_info(trec, vec![t], vec![])],
            )]),
            "does not match its position in `T`",
        ),
        (
            mk_env(&[ind_rec(
                vec![ind_info(t, 0, vec![], vec![t], vec![], 0)],
                vec![ctor_info(tmk, t, 0, 0, vec![])],
                vec![rec_info(trec, vec![t], vec![])],
            )]),
            "not exactly its types' constructors",
        ),
        (
            mk_env(&[ind_rec(
                vec![ind_info(t, 0, vec![], vec![t], vec![tmk], 0)],
                vec![ctor_info(tmk, t, 0, 0, vec![])],
                vec![],
            )]),
            "has no recursor",
        ),
        (
            mk_env(&[ind_rec(
                vec![ind_info(t, 0, vec![], vec![t], vec![tmk], 0)],
                vec![ctor_info(tmk, t, 0, 0, vec![])],
                vec![rec_info(trec, vec![t2], vec![])],
            )]),
            "the types of recursor `T.rec` differ",
        ),
    ];
    for (bad_env, needle) in cases {
        let (code, msg) = run_struct(&base, &base, &bad_env, &base);
        assert_eq!(code, 1, "{needle}: {msg}");
        assert!(msg.contains(needle), "expected {needle:?} in {msg}");
    }
}
