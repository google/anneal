// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `hints.rs` expression lowering, place reads, `BodyDom`,
//! path matching, `lean_escape_str`, and `Format::V2Module` invariance.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use anneal_spec_lower::{
    ast::Ty,
    check::HelperSig,
    closure::parse_capture_json,
    hint_sites::{body_cfgs_from_capture_json, BodyCfg, CaptureLocalTy, HintSiteTable},
    hints::{find_source_for_file, lower_hints_lean, paths_match},
    lower_with,
    parse::HintCheckConfig,
    Diagnostic, Format, LowerError, Lowered, Options, Scope, Source,
};
use serde_json::{json, Value};

const TGT: &str = "rust-path-v1::target_fn";
const PA: &str = "anneal::proof_assert";
const LI: &str = "anneal::loop_invariant";

fn src(text: &str) -> Vec<Source> {
    vec![Source { label: "src/lib.rs".into(), text: text.into(), module: Vec::new() }]
}
fn ty(kind: &str) -> Value {
    json!({ "kind": kind })
}
fn u64_ty() -> Value {
    json!({ "kind": "int", "width": "i64", "signed": false })
}
fn bb(term: Value) -> Value {
    json!({ "statements": [{ "kind": "nop" }], "terminator": term })
}
fn bb_ret() -> Value {
    bb(json!({ "kind": "ret" }))
}
fn bb_goto(block: usize) -> Value {
    bb(json!({ "kind": "goto", "block": block }))
}
fn span_to(hay: &str, start: &str, end: &str) -> (u32, u32) {
    let lo = hay.find(start).expect("start needle");
    (lo as u32, (hay[lo..].find(end).expect("end needle") + lo + end.len()) as u32)
}
fn loc(n: &str, lid: u32, ty: u32, arg: bool) -> Value {
    loc_ex(n, lid, ty, arg, None, "initialized")
}
fn loc_ex(n: &str, lid: u32, ty: u32, arg: bool, ap: Option<(u32, Vec<u32>)>, st: &str) -> Value {
    let proj = ap.map(|(p, f)| json!({ "param_local": p, "fields": f }));
    json!({ "name": n, "status": "ok", "local_id": lid, "ty_index": ty,
        "scope": u32::from(!arg), "is_arg": arg, "arg_projection": proj,
        "init_state": st, "uninit_projections": [] })
}
fn site(body: &str, bb: usize, (lo, hi): (u32, u32), path: &str, locs: &Value) -> Value {
    let s = json!({ "file": "src/lib.rs", "lo": lo, "hi": hi, "line": 1, "col": 1 });
    json!({ "body": body, "block": bb, "stmt": 0, "macro_ordinal": 0, "call_site": s,
        "hint_invocation_span": s, "macro_def_site": null, "expansion_depth": 1,
        "macro_path": path, "in_scope_locals": locs })
}
fn cap_json(args: usize, tys: Vec<Value>, blocks: Vec<Value>) -> String {
    json!({ "program": { "mir_profile_version": 2, "scope": "unit", "crate_name": "mycrate",
        "panic_strategy": "unwind", "bodies": [{ "identity": TGT, "is_unsafe": false,
        "is_external": false, "arg_count": args, "local_tys": tys, "blocks": blocks }] } })
    .to_string()
}
fn cap1() -> String {
    cap_json(1, vec![ty("unit"), u64_ty()], vec![bb_ret()])
}
fn hints_opts(fmt: Format, text: &str, cap_raw: String, entries: Vec<Value>) -> Options {
    let sm = json!({ "schema_version": 2, "hint_mode": "compact",
        "captured_body_spans": [{ "body": TGT, "file": "src/lib.rs", "lo": 0, "hi": text.len() }],
        "entries": entries })
    .to_string();
    Options {
        format: fmt,
        capture: Some(parse_capture_json(&cap_raw).unwrap()),
        capture_raw_json: Some(cap_raw),
        hint_span_map: Some(HintSiteTable::from_json_str(&sm).unwrap()),
        scope: Scope::Unit,
        ..Options::default()
    }
}
fn run_ok(fmt: Format, text: &str, cap_raw: String, entries: Vec<Value>) -> Lowered {
    let sources = src(text);
    let opts = hints_opts(fmt, text, cap_raw, entries);
    lower_with(&sources, &opts).unwrap_or_else(|es| panic!("err: {}", es[0].render(&sources)))
}
fn run_err(fmt: Format, text: &str, cap_raw: String, entries: Vec<Value>) -> Vec<LowerError> {
    match lower_with(&src(text), &hints_opts(fmt, text, cap_raw, entries)) {
        Ok(_) => panic!("expected lowering error"),
        Err(es) => es,
    }
}
fn direct(
    text: &str,
    body: &str,
    bb: usize,
    sp: (u32, u32),
    verb: &str,
    cfgs: &BTreeMap<String, BodyCfg>,
    hs: &BTreeMap<String, HelperSig>,
) -> Result<String, Vec<(usize, Diagnostic)>> {
    let sm = json!({ "schema_version": 2, "hint_mode": "compact",
        "captured_body_spans": [], "entries": [site(body, bb, sp, verb, &json!([]))] })
    .to_string();
    let tbl = HintSiteTable::from_json_str(&sm).unwrap();
    let cfg = HintCheckConfig::default();
    lower_hints_lean(&src(text), &tbl, cfgs, &cfg, None, "Spec", "Hints", false, hs, "", &[], None)
}
fn assert_all(haystack: &str, needles: &[&str]) {
    for n in needles {
        assert!(haystack.contains(n), "missing `{n}` in:\n{haystack}");
    }
}

#[test]
fn hint_int_consts_casts_div_rem_and_literal_range_guards() {
    let ok_src = "#[cfg_attr(anneal, anneal::spec)]\npub fn target_fn(x: u64) {\n\
        anneal::proof_assert!(i8::MIN < 0 && u8::MAX == 255 && u64::BITS == 64 \
        && (x as u8) <= 255 && (x as i8) >= -128 && (x as u128) >= 0 \
        && (x / 3) >= 0 && (x % 3) >= 0);\n}\n";
    let sp = span_to(ok_src, "anneal::proof_assert!(", ");");
    let locals = json!([loc("x", 1, 1, true)]);
    let cap = cap1();
    let hints = run_ok(Format::V2Specs, ok_src, cap.clone(), vec![site(TGT, 0, sp, PA, &locals)])
        .hints_lean
        .unwrap();
    assert_all(
        &hints,
        &[
            "(Int.neg 128)",
            "(255 : Int)",
            "(64 : Int)",
            "(Trusted.MirSemantics.intEmod (_hl_int_1) 256)",
            "(Trusted.MirSemantics.intEmod ((_hl_int_1) + 128) 256 - 128)",
            "(Trusted.MirSemantics.intEmod (_hl_int_1) 340282366920938463463374607431768211456)",
            "(Trusted.MirSemantics.intTdiv (_hl_int_1) ((3 : Int)))",
            "(Trusted.MirSemantics.intTmod (_hl_int_1) ((3 : Int)))",
        ],
    );

    let bad_src = "#[cfg_attr(anneal, anneal::spec)]\npub fn target_fn(x: u64) {\n\
        anneal::proof_assert!(-1u8 == 0 && -129i8 == 0 && 256u8 == 0 && x == x);\n}\n";
    let bsp = span_to(bad_src, "anneal::proof_assert!(", ");");
    let errs = run_err(Format::V2Specs, bad_src, cap, vec![site(TGT, 0, bsp, PA, &locals)]);
    let msgs: Vec<&str> = errs
        .iter()
        .filter(|e| e.diag.code == "E_ANNEAL_SPEC_LITERAL_RANGE")
        .map(|e| e.diag.message.as_str())
        .collect();
    assert_eq!(msgs.len(), 3, "{msgs:?}");
    for sub in ["unsigned `u8` literal", "out of range for `i8`", "out of range for `u8`"] {
        assert!(msgs.iter().any(|m| m.contains(sub)), "missing `{sub}` in {msgs:?}");
    }
}

#[test]
fn hint_props_places_slice_len_lets_old_and_helper_calls() {
    let ok_src = "#[cfg_attr(anneal, anneal::spec)]\n\
        pub fn target_fn(arg_pair: u64, arg_arr: u64, arg_slc: u64, arg_rarr: u64) {\n\
        anneal::proof_assert!((flag ==> (*rbool <==> (if pair.1 { !flag } else { flag != b2 }))) \
        && old(arg_pair.0) == 1 && old(arg_pair.1) \
        && arr.len() == 4 && slc.len() == 4 && rarr.len() == 4 \
        && old(arg_arr.len()) == 4 && old(arg_slc.len()) == 4 && old(arg_rarr.len()) == 4 \
        && ({ let x: u64 = 1; let b: bool = flag; ({ let x: u64 = 2; b && x == 2 }) && x == 1 }) \
        && x == 0);\n}\n";
    let sp = span_to(ok_src, "anneal::proof_assert!(", ");");
    let locs: Vec<Value> = [
        ("arg_pair", 1, 1, true),
        ("arg_arr", 2, 2, true),
        ("arg_slc", 3, 3, true),
        ("arg_rarr", 4, 4, true),
        ("flag", 5, 5, false),
        ("b2", 6, 5, false),
        ("rbool", 7, 6, false),
        ("pair", 8, 1, false),
        ("arr", 9, 2, false),
        ("slc", 10, 3, false),
        ("rarr", 11, 4, false),
        ("x", 12, 7, false),
    ]
    .into_iter()
    .map(|(n, lid, tid, arg)| loc(n, lid, tid, arg))
    .collect();
    let locals = Value::Array(locs);
    let pair_ty = json!({ "kind": "tuple", "fields": [u64_ty(), ty("bool")] });
    let arr_ty = json!({ "kind": "array", "elem": u64_ty(), "len": 4 });
    let slc_ty = json!({ "kind": "ref", "pointee": { "kind": "slice", "elem": u64_ty() } });
    let rarr_ty = json!({ "kind": "ref", "pointee": arr_ty });
    let rbool_ty = json!({ "kind": "ref", "pointee": ty("bool") });
    let tys = vec![ty("unit"), pair_ty, arr_ty, slc_ty, rarr_ty, ty("bool"), rbool_ty, u64_ty()];
    let cap = cap_json(4, tys, vec![bb_ret()]);
    let hints = run_ok(Format::V1, ok_src, cap.clone(), vec![site(TGT, 0, sp, PA, &locals)])
        .hints_lean
        .unwrap();
    assert_all(&hints, &[
        "\u{2192}", "\u{2194}", "(\u{00ac} ((_hl_bool_5 = true)))",
        "(\u{00ac} (((_hl_bool_5 = true)) \u{2194} ((_hl_bool_6 = true))))",
        "hintLocalTupleFieldVal _body__anneal { _frame__anneal with locals := _l__anneal } ",
        "_m__anneal 8 [1]", "hintTupleFieldVal _tv__anneal 0", "hintTupleFieldVal _tv__anneal 1",
        "hintLocalDerefVal _body__anneal { _frame__anneal with locals := _l__anneal } _m__anneal 7",
        "_hl_len_9", "_hl_len_10", "_hl_dlen_11", "_hl_old_len_2_", "_hl_old_len_3_",
        "_hl_old_dlen_4_4_", "(let _hlet_0_x : Int := (1 : Int);",
        "(let _hlet_1_b : Prop := (_hl_bool_5 = true);", "(let _hlet_2_x : Int := (2 : Int);",
        "((_hl_int_12) = ((0 : Int)))"
    ]);

    let bad_src = "#[cfg_attr(anneal, anneal::pure)] fn pure_id(a: u64) -> u64 { a }\n\
        #[cfg_attr(anneal, anneal::pure)] fn pure_flag(b: bool) -> bool { b }\n\
        #[cfg_attr(anneal, anneal::spec)] pub fn target_fn(n: u64) {\n\
        anneal::proof_assert!(uninit_arr.len() == 0);\n\
        anneal::proof_assert!(old(arr.len()) == 0);\n\
        anneal::proof_assert!({ let u: () = 1; u == 1 });\n\
        anneal::proof_assert!({ let m: u64 = true; m == 1 });\n\
        anneal::proof_assert!({ let lb = 1; old(lb) == 1 });\n\
        anneal::proof_assert!(old(old(flag)) && old(old(n)) == 0);\n\
        anneal::proof_assert!(pure_id(n, n) == 0 && pure_id(n) && pure_flag(true) == 0);\n}\n";
    let bad_locals = json!([
        loc("n", 1, 7, true),
        loc("flag", 5, 5, false),
        loc("arr", 9, 2, false),
        loc_ex("uninit_arr", 10, 2, false, None, "maybe_uninit"),
    ]);
    let entries = [
        "uninit_arr.len()",
        "old(arr.len())",
        "{ let u:",
        "{ let m:",
        "{ let lb",
        "old(old(flag))",
        "pure_id(",
    ]
    .iter()
    .map(|nd| site(TGT, 0, span_to(bad_src, &format!("{PA}!({nd}"), ");"), PA, &bad_locals))
    .collect();
    let errs = run_err(Format::V1, bad_src, cap.clone(), entries);
    let codes: Vec<&str> = errs.iter().map(|e| e.diag.code).collect();
    for c in [
        "E_ANNEAL_HINT_MAYBE_UNINIT",
        "E_ANNEAL_OLD_NON_PARAM_LOCAL",
        "E_ANNEAL_SPEC_TYPE_MISMATCH",
        "E_ANNEAL_SPEC_SYNTAX",
        "E_ANNEAL_SPEC_ARITY",
    ] {
        assert!(codes.contains(&c), "missing {c} in {codes:?}");
    }
    assert_eq!(codes.iter().filter(|&&c| c == "E_ANNEAL_NESTED_OLD").count(), 2, "{codes:?}");
    for m in ["local spec binder `lb`", "unsupported type `()`", "integer expression in proof hint"]
    {
        assert!(errs.iter().any(|e| e.diag.message.contains(m)), "missing `{m}`");
    }

    let unit_src =
        "#[cfg_attr(anneal, anneal::spec)]\npub fn target_fn() { anneal::proof_assert!(u(1)); }\n";
    let usp = span_to(unit_src, "anneal::proof_assert!(", ");");
    let hs = BTreeMap::from([(
        "u".into(),
        HelperSig { lean_name: "Spec.u".into(), params: vec![Ty::Unit], ret: Ty::Bool },
    )]);
    let cfgs = body_cfgs_from_capture_json(&cap).unwrap();
    let u_errs = direct(unit_src, TGT, 0, usp, PA, &cfgs, &hs).unwrap_err();
    assert!(u_errs.iter().any(|(_, d)| {
        d.code == "E_ANNEAL_SPEC_TYPE_MISMATCH"
            && d.message.contains("is unsupported in proof hints")
    }));
}

#[test]
fn body_dom_empty_unreachable_self_loop_and_nested_loop_decreases() {
    let empty_src = "#[cfg_attr(anneal, anneal::spec)]\npub fn target_fn() {\n\
        anneal::loop_invariant!(true);\n}\n";
    let esp = span_to(empty_src, "anneal::loop_invariant!(", ");");
    let empty_cfg = BTreeMap::from([(
        TGT.into(),
        BodyCfg { block_stmt_counts: vec![], block_succs: vec![], local_tys: vec![] },
    )]);
    assert_eq!(
        direct(empty_src, TGT, 0, esp, LI, &empty_cfg, &BTreeMap::new()).unwrap_err()[0].1.code,
        "E_ANNEAL_INVARIANT_OUTSIDE_LOOP"
    );
    let u_cfgs =
        body_cfgs_from_capture_json(&cap_json(0, vec![ty("unit")], vec![bb_ret(), bb_goto(1)]))
            .unwrap();
    assert_eq!(
        direct(empty_src, TGT, 1, esp, LI, &u_cfgs, &BTreeMap::new()).unwrap_err()[0].1.code,
        "E_ANNEAL_INVARIANT_OUTSIDE_LOOP"
    );

    let ok_src = "#[cfg_attr(anneal, anneal::spec)]\npub fn target_fn(n: u64) {\n\
        anneal::loop_invariant!(i <= n, decreases: n - i);\n\
        anneal::loop_invariant!(j <= n, decreases: n - j);\n}\n";
    let dup_src = "#[cfg_attr(anneal, anneal::spec)]\npub fn target_fn(n: u64) {\n\
        anneal::loop_invariant!(i <= n, decreases: n - i);\n\
        anneal::loop_invariant!(j <= n, decreases: n - j);\n\
        anneal::loop_invariant!(decreases: n);\n}\n";
    let locals = json!([loc("n", 1, 1, true), loc("i", 2, 1, false), loc("j", 3, 1, false)]);
    let sw = |t0: usize, ow: usize| {
        bb(json!({ "kind": "switch_int", "operand": { "kind": "constant" },
            "targets": [["0", t0]], "otherwise": ow }))
    };
    let ncap = cap_json(
        1,
        vec![ty("unit"), u64_ty()],
        vec![bb_goto(1), sw(4, 2), sw(1, 3), bb_goto(2), bb_ret()],
    );
    let s1 = |s: &str| site(TGT, 1, span_to(s, "anneal::loop_invariant!(i", ");"), LI, &locals);
    let s2 = |s: &str| site(TGT, 3, span_to(s, "anneal::loop_invariant!(j", ");"), LI, &locals);
    run_ok(Format::V2Specs, ok_src, ncap.clone(), vec![s1(ok_src), s2(ok_src)]);
    let s3 = site(TGT, 2, span_to(dup_src, "anneal::loop_invariant!(decreases", ");"), LI, &locals);
    let dup_errs = run_err(Format::V2Specs, dup_src, ncap, vec![s1(dup_src), s2(dup_src), s3]);
    assert!(dup_errs.iter().any(|e| e.diag.code == "E_ANNEAL_DUPLICATE_DECREASES"));
}

#[test]
fn paths_match_find_source_for_file_and_lean_escape_str() {
    assert!(paths_match("./src\\lib.rs", "src/lib.rs"));
    assert!(paths_match("src/lib.rs", "/workspace/crate/src/lib.rs"));
    assert!(!paths_match("a/lib.rs", "b/lib.rs"));
    let s = |l: &str| Source { label: l.into(), text: String::new(), module: vec![] };
    let f = |a: &str, b: &str, q: &str| find_source_for_file(&[s(a), s(b)], q);
    assert_eq!(f("src/lib.rs", "./src\\lib.rs", "src/lib.rs"), None);
    assert_eq!(f("crate_a/src/lib.rs", "crate_b/src/lib.rs", "src/lib.rs"), None);
    assert_eq!(f("x/lib.rs", "a/x/lib.rs", "/repo/a/x/lib.rs"), Some(1));

    let text = "#[cfg_attr(anneal, anneal::spec)]\npub fn f() { anneal::proof_assert!(true); }\n";
    let sp = span_to(text, "anneal::proof_assert!(", ");");
    let weird = "rust-path-v1::\"a\\b\"";
    let cfg = BodyCfg {
        block_stmt_counts: vec![1],
        block_succs: vec![vec![]],
        local_tys: vec![CaptureLocalTy::Other],
    };
    let cfgs = BTreeMap::from([(weird.into(), cfg)]);
    let lean = direct(text, weird, 0, sp, PA, &cfgs, &BTreeMap::new()).unwrap();
    assert!(lean.contains("def body0_id : String := \"rust-path-v1::\\\"a\\\\b\\\"\""), "{lean}");
}

#[test]
fn v2_module_spec_invariance_hint_only_helpers_and_by_snapshot_errors() {
    let text = "#[cfg_attr(anneal, anneal::pure)] fn spec_helper(x: u64) -> bool { x >= 0 }\n\
        #[cfg_attr(anneal, anneal::pure)] fn hint_inner(x: u64) -> bool { x >= 1 }\n\
        #[cfg_attr(anneal, anneal::pure)] fn hint_outer(x: u64) -> bool { hint_inner(x) }\n\
        #[cfg_attr(anneal, anneal::spec(claim = \"my_claim\", requires(spec_helper(n))))]\n\
        pub fn target_fn(n: u64) { anneal::proof_assert!(hint_outer(n)); }\n";
    let sp = span_to(text, "anneal::proof_assert!(", ");");
    let locals = json!([loc("n", 1, 1, true)]);
    let mut hint_opts =
        hints_opts(Format::V2Module, text, cap1(), vec![site(TGT, 0, sp, PA, &locals)]);
    hint_opts.crate_slug = Some("mycrate".into());
    hint_opts.claim = Some("my_claim".into());
    let mut base_opts = hint_opts.clone();
    base_opts.hint_span_map = None;
    let sources = src(text);
    let without_hints = lower_with(&sources, &base_opts).ok().unwrap();
    let with_hints = lower_with(&sources, &hint_opts).ok().unwrap();
    assert_eq!(with_hints.spec_lean, without_hints.spec_lean);
    assert_eq!(with_hints.span_map, without_hints.span_map);
    assert_eq!(with_hints.spec_closure, without_hints.spec_closure);
    assert_eq!(with_hints.hints_path.as_deref(), Some("Specs/mycrate/my_claim/Hints.lean"));
    assert!(with_hints.spec_lean.contains("spec_helper"));
    assert!(!with_hints.spec_lean.contains("hint_outer"));
    assert!(!with_hints.spec_lean.contains("hint_inner"));
    let hints = with_hints.hints_lean.as_deref().unwrap();
    assert!(hints.starts_with("-- Copyright 2026 The Fuchsia Authors"));
    assert_all(
        hints,
        &[
            "module\nprelude\npublic import Trusted.MirSemantics",
            "public import Specs.mycrate.my_claim",
            "namespace Specs.\u{00ab}mycrate\u{00bb}.\u{00ab}my_claim\u{00bb}.Hints",
            "hint_inner",
            "hint_outer",
        ],
    );

    let by_src = "#[cfg_attr(anneal, anneal::spec)] pub fn target_fn(n: u64) {\n\
        anneal::proof_assert!(n >= 0, by {\n\
        anneal::snapshot!(n = 1); anneal::snapshot!(s_blk = 1); anneal::snapshot!(s_blk = 2);\n\
        anneal::proof_assert!(s_blk >= 1); });\n}\n";
    let bsp = span_to(by_src, "anneal::proof_assert!(n >= 0, by {", "});");
    let b_errs = run_err(Format::V2Specs, by_src, cap1(), vec![site(TGT, 0, bsp, PA, &locals)]);
    assert!(b_errs.iter().any(|e| e.diag.code == "E_ANNEAL_SPEC_SHADOWING"));
    assert!(b_errs.iter().any(|e| e.diag.code == "E_ANNEAL_SNAPSHOT_REASSIGN"));
}
