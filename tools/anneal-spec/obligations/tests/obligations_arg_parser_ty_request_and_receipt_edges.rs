// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `arg_parser/ty.rs` recursion and type normalization,
//! `Request` scope/instantiation promotion, and `Receipt` census/provenance.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_obligations::{
    build, ratchet, Baseline, Discharge, Input, LabeledInput, Receipt, Request, ScopeKind, Tier,
};
use serde_json::{json, Value};

const ZERO_SHA256: &str = "0000000000000000000000000000000000000000000000000000000000000000";

fn unit_receipt() -> Value {
    json!({
        "schema_version": 3, "status": "selected_unit_verified", "taint_reasons": [],
        "experimental": false, "spec_warnings": [],
        "scope": {"kind": "selected_unit", "roots": ["demo::a"]},
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": [{"def_id": 1, "path": "demo::a", "kind": "Fn", "has_body": true,
                    "selected": true, "required": true}],
        "selected": [{"def_id": 1, "path": "demo::a", "body_index": 0}],
        "audit": {"canonicalRoot": "Trusted.MirSemantics.UnitTheorem", "axioms": ["propext"],
                  "sorryDeclarations": [], "replay": true, "exactType": true},
    })
}

fn inst_receipt(arg: &str, selected_path: &str) -> Value {
    let mut rec = unit_receipt();
    rec["scope"] = json!({
        "kind": "selected_unit",
        "roots": [],
        "instantiations": [{"path": "demo::f", "args": [arg]}],
    });
    rec["census"] = json!([{"def_id": 1, "path": "demo::f", "kind": "Fn", "has_body": true,
                            "selected": false, "required": true}]);
    rec["selected"] = json!([{"def_id": 1, "path": selected_path, "body_index": 0}]);
    rec
}

fn unit_request(scope: Value) -> Value {
    json!({"schema_version": 1, "compilation": {"crate_name": "demo"}, "scope": scope})
}

fn receipt_err(val: &Value, needle: &str, ctx: &str) {
    let err = match Receipt::from_json(val) {
        Ok(rec) => panic!("{ctx}: expected Receipt error, got {rec:?}"),
        Err(err) => err,
    };
    assert!(err.contains(needle), "{ctx}: missing `{needle}` in `{err}`");
}

fn request_err(val: &Value, needle: &str, ctx: &str) {
    let err = match Request::from_json(val) {
        Ok(req) => panic!("{ctx}: expected Request error, got {req:?}"),
        Err(err) => err,
    };
    assert!(err.contains(needle), "{ctx}: missing `{needle}` in `{err}`");
}

fn proven_conds(val: &Value, ctx: &str) -> BTreeSet<String> {
    let rec = Receipt::from_json(val)
        .unwrap_or_else(|err| panic!("{ctx}: expected valid receipt, got `{err}`"));
    match rec.discharge {
        Some(Discharge::Proven(conds)) => conds,
        other => panic!("{ctx}: expected Proven discharge, got {other:?}"),
    }
}

#[test]
fn arg_parser_ty_recursion_tuple_slice_ref_and_ptr_edges() {
    let nested_30 = format!("{}u8", "&".repeat(30));
    let nested_31 = format!("{}u8", "&".repeat(31));
    Receipt::from_json(&inst_receipt(&nested_30, &format!("demo::f::<{nested_30}>")))
        .unwrap_or_else(|err| panic!("depth 32 ref chain should parse: {err}"));
    receipt_err(
        &inst_receipt(&nested_31, &format!("demo::f::<{nested_31}>")),
        "neither a selected census function",
        "depth > 32 ref chain",
    );

    for (arg, sel) in [
        ("!", "demo::f::<!>"),
        ("()", "demo::f::<()>"),
        ("u8", "demo::f::<(u8)>"),
        ("(u8, u16)", "demo::f::<(u8, u16,)>"),
        ("[u8]", "demo::f::<[u8]>"),
        ("&'static mut u8", "demo::f::<&'a mut u8>"),
        ("*const u8", "demo::f::<*const u8>"),
        ("*mut u8", "demo::f::<*mut u8>"),
        ("for<'a> fn(&'a u8)", "demo::f::<for<'b> fn(&'b u8)>"),
        ("unsafe fn(u8) -> u16", "demo::f::<unsafe fn(u8,) -> u16>"),
        ("extern fn(u8, ...)", "demo::f::<extern \"C\" fn(u8, ...)>"),
        ("extern fn()", "demo::f::<extern \"\\x43\" fn()>"),
        ("extern fn()", "demo::f::<extern \"\\u{43}\" fn()>"),
        ("255", "demo::f::<0xff>"),
        ("255", "demo::f::<0Xff>"),
        ("10", "demo::f::<0b1010>"),
        ("63", "demo::f::<0o77>"),
        ("1000", "demo::f::<1_000>"),
        ("0", "demo::f::<-0>"),
        ("true", "demo::f::<true>"),
        ("false", "demo::f::<false>"),
        ("f16", "demo::f::<f16>"),
        ("f128", "demo::f::<f128>"),
        ("NonZeroU8", "demo::f::<core::num::NonZero<u8>>"),
        ("NonZeroU16", "demo::f::<core::num::NonZero<u16>>"),
        ("NonZeroI8", "demo::f::<core::num::NonZero<i8>>"),
        ("std::num::NonZeroUsize", "demo::f::<core::num::NonZero<usize>>"),
        ("NonZeroI128", "demo::f::<core::num::NonZero<i128>>"),
        ("NonZeroIsize", "demo::f::<core::num::NonZero<isize>>"),
    ] {
        Receipt::from_json(&inst_receipt(arg, sel))
            .unwrap_or_else(|err| panic!("expected `{arg}` == `{sel}` to match: {err}"));
    }

    // Deliberate `CompilerOnly` catch-all forms in `ArgMode::Compiler`
    // (`dyn`, qualified `<T as Tr>::Item`, const `{ ... }`) match spec args.
    for (arg, sel) in [
        ("TraitObj", "demo::f::<dyn Tr>"),
        ("u8", "demo::f::<<u8 as Tr>::Item>"),
        ("1", "demo::f::<{ 1 }>"),
    ] {
        Receipt::from_json(&inst_receipt(arg, sel))
            .unwrap_or_else(|err| panic!("expected CompilerOnly `{arg}` == `{sel}`: {err}"));
    }

    for (arg, sel, ctx) in [
        ("!", "demo::f::<()>", "never vs unit"),
        ("true", "demo::f::<false>", "true vs false"),
        ("f16", "demo::f::<f32>", "f16 vs f32"),
        ("f128", "demo::f::<f64>", "f128 vs f64"),
        ("(u8, u16)", "demo::f::<(u8 u16)>", "tuple missing comma"),
        ("[u8]", "demo::f::<[u8>", "unclosed slice"),
        ("&'static mut u8", "demo::f::<&u8>", "mut vs shared ref"),
        ("*const u8", "demo::f::<*mut u8>", "const vs mut raw ptr"),
        ("*const u8", "demo::f::<*u8>", "bare ptr without const/mut"),
        ("for<'b fn()", "demo::f::<fn()>", "unclosed hrtb"),
        ("unsafe fn()", "demo::f::<fn()>", "unsafe vs safe fn ptr"),
        ("fn()", "demo::f::<extern \"C\" fn()>", "rust vs C abi"),
        ("fn(u8, ...)", "demo::f::<fn(u8, ...)>", "rust abi variadic"),
        (
            "extern \"C\" fn(u8, ..., u16)",
            "demo::f::<extern \"C\" fn(u8, ..., u16)>",
            "var trailing",
        ),
        ("extern \"C fn()", "demo::f::<extern \"C\" fn()>", "unclosed abi string"),
        ("extern \"\\x80\" fn()", "demo::f::<extern \"\\x80\" fn()>", "non-ascii hex abi"),
        ("extern \"\\u{}\" fn()", "demo::f::<extern \"\\u{}\" fn()>", "empty unicode abi"),
        ("extern \"\\zC\" fn()", "demo::f::<extern \"\\zC\" fn()>", "bad escape abi"),
        ("extern \"\" fn()", "demo::f::<extern \"\" fn()>", "empty abi string"),
        ("extern \"C!\" fn()", "demo::f::<extern \"C!\" fn()>", "invalid abi char"),
        ("fn(u8, u16)", "demo::f::<fn(u8 u16)>", "fn ptr missing comma"),
        ("fn() -> u8", "demo::f::<fn()>", "fn ptr missing ret"),
        ("4", "demo::f::<4foo>", "bad uint suffix"),
        ("-5", "demo::f::<5>", "negative vs positive"),
        ("u8", "demo::f::<u8", "unclosed angle bracket"),
    ] {
        receipt_err(&inst_receipt(arg, sel), "neither a selected census function", ctx);
    }
}

#[test]
fn request_schema_crate_name_and_scope_promotion_edges() {
    let mut bad_ver = unit_request(json!({"kind": "crate"}));
    bad_ver["schema_version"] = json!(2);
    request_err(&bad_ver, "request schema_version must be 1", "schema_version=2");

    let mut no_crate = unit_request(json!({"kind": "crate"}));
    no_crate["compilation"] = json!({});
    let no_crate_req = Request::from_json(&no_crate).expect("missing crate_name valid");
    assert_eq!(no_crate_req.crate_name, None);
    assert_eq!(no_crate_req.scope_kind, ScopeKind::Crate);

    let mut bad_crate = unit_request(json!({"kind": "crate"}));
    bad_crate["compilation"]["crate_name"] = json!(42);
    request_err(&bad_crate, "/compilation/crate_name must be a string", "non-string crate");

    let promo = Request::from_json(&unit_request(json!({
        "kind": "selected_unit",
        "roots": ["demo::a"],
        "instantiations": [
            {"path": "demo::a", "args": ["'static"]},
            {"path": "demo::b", "args": ["'_"]},
            {"path": "demo::c", "args": []},
            {"path": "demo::d", "args": ["u8"]},
        ],
    })))
    .expect("promotion request valid");
    assert_eq!(promo.scope_kind, ScopeKind::SelectedUnit);
    assert_eq!(promo.roots, vec!["demo::a", "demo::b", "demo::c"]);
    assert_eq!(promo.instantiated, vec![("demo::d".to_owned(), vec!["u8".to_owned()])]);

    let empty_scope =
        unit_request(json!({"kind": "selected_unit", "roots": [], "instantiations": []}));
    request_err(&empty_scope, "/scope needs at least one root or instantiation", "empty scope");

    let bad_kind = unit_request(json!({"kind": "bogus"}));
    request_err(&bad_kind, "unrecognized request scope kind `bogus`", "bad scope kind");
}

#[test]
fn receipt_census_selected_and_generic_collision_edges() {
    let mut dup_def = unit_receipt();
    dup_def["census"] = json!([
        {"def_id": 1, "path": "demo::a", "kind": "Fn", "has_body": true,
         "selected": true, "required": true},
        {"def_id": 1, "path": "demo::b", "kind": "Fn", "has_body": true,
         "selected": false, "required": true},
    ]);
    receipt_err(&dup_def, "receipt census lists def_id 1 twice", "duplicate def_id");

    let mut dup_path = unit_receipt();
    dup_path["census"] = json!([
        {"def_id": 1, "path": "demo::a", "kind": "Fn", "has_body": true,
         "selected": true, "required": true},
        {"def_id": 2, "path": "demo::a", "kind": "Fn", "has_body": true,
         "selected": false, "required": true},
    ]);
    receipt_err(&dup_path, "receipt census lists selected function `demo::a` twice", "dup path");

    let mut oob_sel = unit_receipt();
    oob_sel["selected"] = json!([{"def_id": 99, "path": "demo::a", "body_index": 0}]);
    receipt_err(&oob_sel, "/selected/0 names def_id 99, which is not a census function", "no def");

    let mut gen_collide = unit_receipt();
    gen_collide["scope"] = json!({
        "kind": "selected_unit",
        "roots": [],
        "instantiations": [{"path": "demo::gen", "args": []}],
    });
    gen_collide["census"] = json!([
        {"def_id": 1, "path": "demo::gen", "kind": "Fn", "has_body": true,
         "selected": false, "required": true},
        {"def_id": 2, "path": "demo::gen::T", "kind": "TyParam", "has_body": false,
         "selected": false, "required": false},
    ]);
    gen_collide["selected"] = json!([{"def_id": 1, "path": "demo::gen", "body_index": 0}]);
    let collide_err = "/selected/0 `demo::gen` collides with generic census function `demo::gen`";
    receipt_err(&gen_collide, collide_err, "generic census collision");

    let mut bad_unsel = unit_receipt();
    bad_unsel["census"] = json!([
        {"def_id": 1, "path": "demo::a", "kind": "Fn", "has_body": true,
         "selected": false, "required": true},
    ]);
    bad_unsel["scope"]["roots"] = json!([]);
    bad_unsel["scope"]["instantiations"] = json!([{"path": "demo::other", "args": ["u8"]}]);
    receipt_err(&bad_unsel, "/selected/0 `demo::a` is neither a selected census", "unsel entry");

    let mut sel_disagree = unit_receipt();
    sel_disagree["selected"] = json!([]);
    receipt_err(
        &sel_disagree,
        "receipt `selected` disagrees with the census `selected`",
        "disagree",
    );
}

#[test]
fn receipt_envelope_horizon_provenance_and_ratchet_edges() {
    let mut env_rec = unit_receipt();
    let map = env_rec.as_object_mut().expect("object");
    map.remove("spec_warnings");
    env_rec["spec_closure_sha256"] = json!(ZERO_SHA256);
    env_rec["experimental"] = json!(true);
    env_rec["horizon"] = json!({"kind": "bounded", "k": 8});
    env_rec["audit"]["canonicalRoot"] = json!("Trusted.Framework.UnitMirEnvelopeTheorem");
    env_rec["audit"]["mirProfileVersion"] = json!(2);
    env_rec["audit"]["specificationEnvelope"] = json!({
        "refutations": [],
        "stubs": [],
        "entries": [],
        "gaps": [
            "waivedInhabitation(w1)",
            "assumedExternalCallee(c1)",
            "configuredReferenceScope(r1)",
            "targetProfileScope(v2)",
            "unbridgedSemantics(x)",
            "callerMemoryThreadIsolation(x)",
            "callerRawPtrAliasing(x)",
            "unverifiedDownstream(k)",
            "customGap",
        ],
    });
    env_rec["correspondence_provenance"] = json!({"schema_version": 1, "applicable": false});
    let env_conds = proven_conds(&env_rec, "profile_v2 envelope");
    assert_eq!(
        env_conds,
        BTreeSet::from([
            "assumed_external_callee:c1".to_owned(),
            "bounded_horizon:8".to_owned(),
            "caller_memory_thread_isolation".to_owned(),
            "caller_raw_ptr_aliasing".to_owned(),
            "candidate_tier_model".to_owned(),
            "configured_reference_scope:r1".to_owned(),
            "envelope_gap:customGap".to_owned(),
            "panic_runtime_abstraction".to_owned(),
            "selected_unit_scope".to_owned(),
            "spec_lint_not_run".to_owned(),
            "target_profile_scope:v2".to_owned(),
            "unbridged_semantics".to_owned(),
            "waived_inhabitation:w1".to_owned(),
        ]),
        "profile_v2 envelope conditions must match exact normalized set",
    );

    let mut bad_exp = unit_receipt();
    bad_exp["experimental"] = json!("yes");
    receipt_err(&bad_exp, "receipt `experimental` must be a boolean", "experimental non-bool");

    let mut hor_other = unit_receipt();
    hor_other["horizon"] = json!({"kind": "other"});
    assert!(proven_conds(&hor_other, "horizon other").contains("horizon:other"));

    let mut corr_rec = unit_receipt();
    corr_rec["correspondence_provenance"] = json!({
        "schema_version": 1,
        "applicable": false,
        "taint_reasons": ["t1"],
        "qualifiers": {"scope_kind": "partial", "choice_total": false, "assumed_seams": ["s"]},
        "claim_kind": "sound_approx",
    });
    let corr_conds = proven_conds(&corr_rec, "v1 correspondence provenance");
    for expected in [
        "correspondence_not_bound",
        "correspondence_taint:t1",
        "correspondence_scope:partial",
        "correspondence_taint:choice_total_false",
        "correspondence_taint:assumed_seams_present",
        "correspondence_claim:sound_approx",
    ] {
        assert!(corr_conds.contains(expected), "missing `{expected}` in {corr_conds:?}");
    }
    corr_rec["correspondence_provenance"]["taint_reasons"] = json!("bad");
    receipt_err(
        &corr_rec,
        "/correspondence_provenance/taint_reasons must be an array of strings",
        "bad corr taint_reasons",
    );

    let mut full_corr = unit_receipt();
    full_corr["correspondence_provenance"] = json!({
        "schema_version": 1,
        "applicable": true,
        "qualifiers": {"scope_kind": "full_gate", "choice_total": true, "assumed_seams": []},
        "claim_kind": "exact_refines",
    });
    let clean_conds = proven_conds(&full_corr, "full_gate exact_refines");
    assert_eq!(clean_conds, BTreeSet::from(["selected_unit_scope".to_owned()]));

    let parsed = Receipt::from_json(&unit_receipt()).expect("valid receipt");
    let inputs = [LabeledInput { label: "r.json".into(), input: Input::Receipt(parsed) }];
    let ledger_no_audit = build(&inputs, Some("demo"), false).expect("build without audit");
    let ledger_audit = build(&inputs, Some("demo"), true).expect("build with audit");
    assert_eq!(ledger_audit.items["rust-path-v1::demo::a"].tier, Tier::Assumed);

    let base_audit = Baseline::from_json(&ledger_audit.to_json()).expect("audit baseline");
    let base_no_audit = Baseline::from_json(&ledger_no_audit.to_json()).expect("no-audit base");
    let err_with = ratchet(&base_audit, &ledger_no_audit).expect_err("with vs without");
    assert!(err_with.contains("baseline was built with --audit-assumptions"), "{err_with}");
    let err_without = ratchet(&base_no_audit, &ledger_audit).expect_err("without vs with");
    assert!(
        err_without.contains("baseline was built without --audit-assumptions"),
        "{err_without}"
    );
}
