// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use anneal_obligations::{
    build, escape_controls, ratchet, Baseline, Entry, Input, LabeledInput, Ledger, Receipt,
    Request, ScopeKind, Tier, SCHEMA,
};
use serde_json::{json, Value};

fn full_request(crate_name: &str, scope: Value) -> Request {
    Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {
            "source_root": ".", "crate_root": "src/lib.rs",
            "crate_name": crate_name, "source_files": ["src/lib.rs"],
        },
        "scope": scope,
        "proof": { "source_root": "proof", "sources": [] },
    }))
    .unwrap()
}

fn receipt_val(
    crate_name: &str,
    crate_scope: bool,
    funcs: &[&str],
    selected: &[&str],
    insts: Vec<Value>,
    req_sha: Option<&str>,
    warnings: &[&str],
) -> Value {
    let census: Vec<Value> = funcs
        .iter()
        .enumerate()
        .map(|(idx, path)| {
            json!({
                "def_id": idx + 1, "path": path, "kind": "Fn", "has_body": true,
                "selected": crate_scope || selected.contains(path), "required": true,
            })
        })
        .collect();
    let sel_vals: Vec<Value> = selected
        .iter()
        .map(|path| {
            let def_id = funcs.iter().position(|cand| cand == path).map_or(1, |pos| pos + 1);
            json!({ "def_id": def_id, "path": path })
        })
        .collect();
    let scope = if crate_scope {
        json!({ "kind": "crate" })
    } else if insts.is_empty() {
        json!({ "kind": "selected_unit", "roots": selected })
    } else {
        json!({ "kind": "selected_unit", "roots": Vec::<&str>::new(), "instantiations": insts })
    };
    let warns: Vec<Value> = warnings.iter().map(|code| json!({ "code": code })).collect();
    let mut doc = json!({
        "schema_version": 3,
        "status": if crate_scope { "crate_verified" } else { "selected_unit_verified" },
        "taint_reasons": [], "experimental": false, "spec_warnings": warns,
        "scope": scope, "configuration": { "crate_name": crate_name },
        "correspondence_provenance": { "schema_version": 1 },
        "census": census, "selected": sel_vals,
        "audit": {
            "canonicalRoot": if crate_scope {
                "Trusted.MirSemantics.CrateTheorem"
            } else {
                "Trusted.MirSemantics.UnitTheorem"
            },
            "axioms": ["propext"], "sorryDeclarations": [], "replay": true, "exactType": true,
        },
    });
    if let Some(sha) = req_sha {
        doc.as_object_mut().unwrap().insert("request_sha256".into(), json!(sha));
    }
    doc
}

fn crate_rcpt(crate_name: &str, funcs: &[&str], sha: Option<&str>, warnings: &[&str]) -> Receipt {
    Receipt::from_json(&receipt_val(crate_name, true, funcs, funcs, vec![], sha, warnings)).unwrap()
}

fn lbl_req(req: Request) -> LabeledInput {
    LabeledInput { label: "req".into(), input: Input::Request(req) }
}

fn lbl_rcpt(label: &str, rcpt: Receipt) -> LabeledInput {
    LabeledInput { label: label.into(), input: Input::Receipt(rcpt) }
}

fn entry(tier: Tier, conditions: &[&str]) -> Entry {
    Entry {
        tier,
        conditions: conditions.iter().map(|cond| (*cond).to_owned()).collect(),
        evidence: Some("r".to_owned()),
        contracts: BTreeSet::new(),
    }
}

fn ledger_with(crate_name: Option<&str>, audit: bool, rows: Vec<(&str, Entry)>) -> Ledger {
    let items = rows.into_iter().map(|(id, row)| (id.to_owned(), row)).collect();
    Ledger {
        crate_name: crate_name.map(str::to_owned),
        audit_assumptions: audit,
        sources: vec![],
        items,
    }
}

#[test]
fn request_from_json_validation_and_instantiation_promotion() {
    let req_scope =
        |scope: Value| json!({ "schema_version": 1, "compilation": {}, "scope": scope });
    let bad_crate = json!({
        "schema_version": 1, "compilation": { "crate_name": 7 }, "scope": { "kind": "crate" },
    });
    let su = |roots: Value, insts: Value| {
        req_scope(json!({ "kind": "selected_unit", "roots": roots, "instantiations": insts }))
    };
    let invalid = [
        (json!(42), "request root must be a JSON object"),
        (json!({}), "request schema_version must be 1"),
        (json!({ "schema_version": 2 }), "request schema_version must be 1"),
        (bad_crate, "/compilation/crate_name must be a string"),
        (req_scope(json!({ "kind": "crate", "roots": [] })), "/scope/roots is not allowed"),
        (
            req_scope(json!({ "kind": "crate", "instantiations": [] })),
            "/scope/instantiations is not allowed",
        ),
        (su(json!([]), json!([])), "/scope needs at least one root or instantiation"),
        (su(json!([]), json!({})), "/scope/instantiations must be an array"),
        (su(json!([]), json!([9])), "/scope/instantiations/0 must be an object"),
        (
            req_scope(json!({ "kind": "bad\n\x1b" })),
            "unrecognized request scope kind `bad\\n\\u{1b}`",
        ),
    ];
    for (raw, needle) in invalid {
        let err = Request::from_json(&raw).unwrap_err();
        assert!(err.contains(needle), "expected `{needle}` in `{err}`");
    }

    let crate_named = Request::from_json(&json!({
        "schema_version": 1, "compilation": { "crate_name": "demo" }, "scope": { "kind": "crate" },
    }))
    .unwrap();
    assert_eq!(crate_named.crate_name.as_deref(), Some("demo"));
    assert_eq!(crate_named.scope_kind, ScopeKind::Crate);
    assert!(crate_named.roots.is_empty() && crate_named.instantiated.is_empty());

    let crate_anon = Request::from_json(&req_scope(json!({ "kind": "crate" }))).unwrap();
    assert_eq!((crate_anon.crate_name, crate_anon.scope_kind), (None, ScopeKind::Crate));

    // Selected-unit promotes `[]` and `'_`/`'static` instantiations to `roots`.
    let promoted = Request::from_json(&req_scope(json!({
        "kind": "selected_unit",
        "roots": ["root_fn", "dup_fn"],
        "instantiations": [
            { "path": "zero_fn", "args": [] },
            { "path": "dup_fn", "args": [] },
            { "path": "life_fn", "args": ["'_", " 'static "] },
            { "path": "gen_ty", "args": ["u8"] },
            { "path": "gen_mix", "args": ["'_", "usize"] },
        ],
    })))
    .unwrap();
    assert_eq!(promoted.roots, vec!["root_fn", "dup_fn", "zero_fn", "life_fn"]);
    assert_eq!(
        promoted.instantiated,
        vec![
            ("gen_ty".into(), vec!["u8".into()]),
            ("gen_mix".into(), vec!["'_".into(), "usize".into()]),
        ]
    );
}

#[test]
fn baseline_from_json_and_ratchet_comparisons() {
    let base_doc = |crate_val: Value, audit: bool, items: Value| {
        json!({
            "schema": SCHEMA, "crate": crate_val, "audit_assumptions": audit, "items": items,
        })
    };
    let dup_pair = json!([
        { "id": "dup", "tier": "proven_closed" },
        { "id": "dup", "tier": "deferred" },
    ]);
    let bad_audit =
        json!({ "schema": SCHEMA, "crate": null, "audit_assumptions": "no", "items": [] });
    let bad_schema =
        json!({ "schema": "wrong/0", "crate": null, "audit_assumptions": false, "items": [] });
    let invalid = [
        (json!([]), "baseline root must be a JSON object"),
        (bad_schema, "baseline schema must be `anneal-obligations/1`"),
        (base_doc(json!(5), false, json!([])), "baseline `crate` must be a string or null"),
        (bad_audit, "/audit_assumptions must be a boolean"),
        (base_doc(json!(null), false, json!([1])), "/items/0 must be an object"),
        (
            base_doc(json!(null), false, json!([{ "id": "a", "tier": "bogus" }])),
            "/items/0/tier: unrecognized tier `bogus`",
        ),
        (base_doc(json!(null), false, dup_pair), "baseline lists `dup` twice"),
    ];
    for (raw, needle) in invalid {
        let err = Baseline::from_json(&raw).unwrap_err();
        assert!(err.contains(needle), "expected `{needle}` in `{err}`");
    }

    let all_tiers = [
        "uncontracted",
        "deferred",
        "assumed",
        "runtime_checked",
        "checked_fuzz",
        "envelope_minted",
        "proven_conditional",
        "proven_closed",
    ];
    let items: Vec<Value> = all_tiers
        .iter()
        .map(|tier| json!({ "id": format!("item_{tier}"), "tier": tier }))
        .collect();
    let parsed = Baseline::from_json(&json!({
        "schema": SCHEMA, "crate": null, "audit_assumptions": false,
        "summary": { "unproven": 0 }, "items": items,
    }))
    .unwrap();
    assert_eq!((parsed.crate_name.as_deref(), parsed.unproven()), (None, 6));
    assert!(parsed.items["item_uncontracted"].1.is_empty());

    // Mismatched `audit_assumptions` and `crate_name` fail in both directions.
    let base_no_assume = Baseline::from_json(&base_doc(json!("a"), false, json!([]))).unwrap();
    let base_with_assume = Baseline::from_json(&base_doc(json!("a"), true, json!([]))).unwrap();
    assert!(ratchet(&base_no_assume, &ledger_with(Some("a"), true, vec![]))
        .unwrap_err()
        .contains("baseline was built without --audit-assumptions"));
    assert!(ratchet(&base_with_assume, &ledger_with(Some("a"), false, vec![]))
        .unwrap_err()
        .contains("baseline was built with --audit-assumptions"));
    assert!(ratchet(&parsed, &ledger_with(Some("a"), false, vec![]))
        .unwrap_err()
        .contains("crate (none), but the ledger is for crate `a`"));
    assert!(ratchet(&base_no_assume, &ledger_with(Some("b"), false, vec![]))
        .unwrap_err()
        .contains("crate `a`, but the ledger is for crate `b`"));

    let cond_pair = json!(["a", "b"]);
    let base_cond = Baseline::from_json(&base_doc(
        json!("demo"),
        false,
        json!([
            { "id": "rust-path-v1::drop", "tier": "proven_conditional", "conditions": ["a"] },
            { "id": "rust-path-v1::gone\x1b", "tier": "proven_closed" },
            { "id": "rust-path-v1::lose_c", "tier": "proven_conditional", "conditions": cond_pair },
            { "id": "rust-path-v1::up", "tier": "deferred" },
            { "id": "rust-path-v1::w_pc", "tier": "proven_conditional", "conditions": ["a\nb"] },
        ]),
    ))
    .unwrap();
    let cur_cond = ledger_with(
        Some("demo"),
        false,
        vec![
            ("rust-path-v1::drop", entry(Tier::Deferred, &[])),
            ("rust-path-v1::lose_c", entry(Tier::ProvenConditional, &["a"])),
            ("rust-path-v1::up", entry(Tier::ProvenConditional, &["added"])),
            ("rust-path-v1::w_pc", entry(Tier::ProvenConditional, &["a\nb", "new\x07c"])),
            ("rust-path-v1::new_def", entry(Tier::Deferred, &[])),
        ],
    );
    assert_eq!(
        ratchet(&base_cond, &cur_cond).unwrap(),
        vec![
            "regressed: rust-path-v1::drop: proven_conditional -> deferred",
            "missing: rust-path-v1::gone\\u{1b} (was proven_closed)",
            "weakened: rust-path-v1::w_pc: new conditions [new\\u{7}c]",
            "unproven items increased: 1 -> 2",
        ]
    );

    let assm_row = json!([{ "id": "rust-path-v1::assm", "tier": "assumed", "conditions": ["c1"] }]);
    let base_assm = Baseline::from_json(&base_doc(json!("demo"), true, assm_row)).unwrap();
    let cur_assm = ledger_with(
        Some("demo"),
        true,
        vec![("rust-path-v1::assm", entry(Tier::Assumed, &["c1", "c2"]))],
    );
    assert_eq!(
        ratchet(&base_assm, &cur_assm).unwrap(),
        vec!["weakened: rust-path-v1::assm: new conditions [c2]"]
    );
    let cur_clean =
        ledger_with(Some("demo"), true, vec![("rust-path-v1::assm", entry(Tier::Assumed, &[]))]);
    assert!(ratchet(&base_assm, &cur_clean).unwrap().is_empty());
}

#[test]
fn ledger_build_tie_breaking_scope_matching_and_generics() {
    let crate_req = full_request("demo", json!({ "kind": "crate" }));
    let crate_sha = crate_req.request_sha256.as_deref().unwrap().to_owned();
    let unit_req = full_request("demo", json!({ "kind": "selected_unit", "roots": ["f_req"] }));
    let unit_sha = unit_req.request_sha256.as_deref().unwrap().to_owned();

    // Crate mismatch across explicit arg, receipt, and request.
    let other_in = lbl_rcpt("r", crate_rcpt("other", &["f_a"], None, &[]));
    assert!(build(std::slice::from_ref(&other_in), Some("demo"), false)
        .unwrap_err()
        .contains("is for crate `other`, but the ledger is for crate `demo`"));
    assert!(build(&[lbl_req(crate_req.clone()), other_in], None, false)
        .unwrap_err()
        .contains("is for crate `other`, but the ledger is for crate `demo`"));

    // `--audit-assumptions` downgrades ProvenConditional, keeps ProvenClosed.
    let audit_inputs = vec![
        lbl_req(crate_req.clone()),
        lbl_rcpt("rc", crate_rcpt("demo", &["f_c"], Some(&crate_sha), &[])),
        lbl_rcpt("rw", crate_rcpt("demo", &["f_w"], Some(&crate_sha), &["w1"])),
    ];
    let normal = build(&audit_inputs, None, false).unwrap();
    let audited = build(&audit_inputs, None, true).unwrap();
    assert_eq!(normal.items["rust-path-v1::f_c"].tier, Tier::ProvenClosed);
    assert_eq!(normal.items["rust-path-v1::f_w"].tier, Tier::ProvenConditional);
    assert_eq!(audited.items["rust-path-v1::f_c"].tier, Tier::ProvenClosed);
    assert_eq!(audited.items["rust-path-v1::f_w"].tier, Tier::Assumed);

    // Candidate::beats: tier > fewer conds > lex conds > lex evidence.
    let tie_specs = [
        ("a_def", true, &[][..], &["f_tier"][..]),
        ("z_win", false, &["w1"], &["f_tier"]),
        ("z_few", false, &["w_b"], &["f_cnt"]),
        ("a_many", false, &["w_a", "w_z"], &["f_cnt"]),
        ("b_warn_b", false, &["w_b"], &["f_lex_cond"]),
        ("z_warn_a", false, &["w_a"], &["f_lex_cond"]),
        ("z_ev", false, &["w1"], &["f_lex_ev"]),
        ("a_ev", false, &["w1"], &["f_lex_ev"]),
    ];
    let tie_inputs: Vec<LabeledInput> = tie_specs
        .into_iter()
        .map(|(label, no_replay, warns, sels)| {
            let mut val = receipt_val("demo", true, sels, sels, vec![], None, warns);
            if no_replay {
                val["audit"]["replay"] = json!(false);
            }
            lbl_rcpt(label, Receipt::from_json(&val).unwrap())
        })
        .collect();
    let mut rev_ties = tie_inputs.clone();
    rev_ties.reverse();
    let fwd_ties = build(&tie_inputs, None, false).unwrap();
    assert_eq!(fwd_ties.items, build(&rev_ties, None, false).unwrap().items);
    assert_eq!(fwd_ties.items["rust-path-v1::f_tier"].tier, Tier::ProvenConditional);
    assert_eq!(fwd_ties.items["rust-path-v1::f_cnt"].evidence.as_deref(), Some("z_few"));
    assert_eq!(fwd_ties.items["rust-path-v1::f_lex_cond"].evidence.as_deref(), Some("z_warn_a"));
    assert_eq!(fwd_ties.items["rust-path-v1::f_lex_ev"].evidence.as_deref(), Some("a_ev"));

    // Scope & SHA binding: selected_unit vs crate cannot cross-satisfy.
    let unit_rcpt = |funcs: &[&str], sel: &[&str], insts: Vec<Value>, sha: Option<&str>| {
        Receipt::from_json(&receipt_val("demo", false, funcs, sel, insts, sha, &[])).unwrap()
    };
    let stale_sha = "0".repeat(64);
    for (req, rcpt) in [
        (&crate_req, unit_rcpt(&["f_req"], &["f_req"], vec![], Some(&crate_sha))),
        (&crate_req, crate_rcpt("demo", &["f_req"], Some(&stale_sha), &[])),
        (&unit_req, crate_rcpt("demo", &["f_req"], Some(&unit_sha), &[])),
    ] {
        let led = build(&[lbl_req(req.clone()), lbl_rcpt("r", rcpt)], None, false).unwrap();
        assert_eq!(led.items["rust-path-v1::f_req"].tier, Tier::Deferred);
    }

    // UnprovenGeneric keeps generic `g` Deferred even when `g` receipt matches.
    let gen_inst = vec![json!({ "path": "g", "args": ["u8"] })];
    let gen_req = full_request(
        "demo",
        json!({ "kind": "selected_unit", "roots": [], "instantiations": gen_inst }),
    );
    let gen_sha = gen_req.request_sha256.as_deref().unwrap().to_owned();
    let gen_rcpt = unit_rcpt(&["g"], &["g::<u8>"], gen_inst, Some(&gen_sha));
    let raw_g_rcpt = unit_rcpt(&["g"], &["g"], vec![], Some(&gen_sha));
    let gen_in = [lbl_req(gen_req), lbl_rcpt("ri", gen_rcpt), lbl_rcpt("rg", raw_g_rcpt)];
    let gen_ledger = build(&gen_in, None, false).unwrap();
    assert_eq!(gen_ledger.items["rust-path-v1::g"].tier, Tier::Deferred);
    assert_eq!(gen_ledger.items["rust-path-v1::g::<u8>"].tier, Tier::ProvenConditional);

    assert_eq!(escape_controls("a\nb\rc\td\x1b\0"), "a\\nb\\rc\\td\\u{1b}\\u{0}");
    let bidi = "\u{061c}\u{202e}\u{2028}\u{2066}";
    assert_eq!(escape_controls(bidi), "\\u{61c}\\u{202e}\\u{2028}\\u{2066}");
    assert_eq!(escape_controls("rust-path-v1::foo::bar"), "rust-path-v1::foo::bar");
}
