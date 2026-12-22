// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use anneal_obligations::{
    Baseline, Discharge, Input, LabeledInput, Receipt, Request, ScopeKind, Tier,
};
use serde_json::json;

use super::{receipt, request, run, stderr, stdout};

fn de(s: &str) -> serde_json::Value {
    serde_json::from_str(s).unwrap()
}

fn crate_receipt(extra: serde_json::Value) -> serde_json::Value {
    let mut r = de(r#"{"schema_version":3,"status":"crate_verified","taint_reasons":[],
"experimental":false,"spec_warnings":[],"scope":{"kind":"crate"},"configuration":{
"crate_name":"demo"},"correspondence_provenance":{"schema_version":1},"census":[{"def_id":1,
"path":"a","kind":"Fn","has_body":true,"selected":true,"required":true}],"selected":[
{"def_id":1,"path":"a","body_index":0}],"audit":{"canonicalRoot":
"Trusted.MirSemantics.CrateTheorem","axioms":["propext"],"sorryDeclarations":[],"replay":true,
"exactType":true}}"#);
    if let (Some(dst), Some(src)) = (r.as_object_mut(), extra.as_object()) {
        for (k, v) in src {
            dst.insert(k.clone(), v.clone());
        }
    }
    r
}

#[test]
fn cli_flags_text_output_spec_src_root_and_crate_errors() {
    let dir = super::Scratch::new("cli-edges");
    let r = dir.write("r.json", &receipt());
    let q = dir.write("q.json", &request(&["b"]));
    let (rs, qs, ds) = (r.to_str().unwrap(), q.to_str().unwrap(), dir.0.to_str().unwrap());

    for f in ["--format", "--ratchet", "--crate", "--request", "--spec-src-root", "--spec"] {
        let out = run([f]);
        assert!(out.status.code() == Some(2) && stderr(&out).contains("needs a value"), "{f}");
    }
    for (args, needle) in [
        (&["--ratchet", "a", "--ratchet", "b", "--receipt", rs][..], "--ratchet may be given once"),
        (&["--crate", "a", "--crate", "b", "--receipt", rs], "--crate may be given once"),
        (&["--spec-src-root", "a", "--spec-src-root", "b", "--spec", "x"], "given once"),
        (&["--spec-src-root", ds, "--receipt", rs], "needs at least one --spec"),
        (&["--receipt", ds], "cannot read"),
        (&["--ratchet", ds, "--receipt", rs], "cannot read"),
        (&["--ratchet", "/nonexistent/base.json", "--receipt", rs], "cannot read"),
    ] {
        let out = run(args);
        assert!(out.status.code() == Some(2) && stderr(&out).contains(needle), "{args:?}");
    }

    let bad_utf8 = dir.0.join("bad.json");
    fs::write(&bad_utf8, [0xff, 0xfe]).unwrap();
    for args in [
        [Path::new("--receipt"), &bad_utf8].as_slice(),
        &[Path::new("--receipt"), &r, Path::new("--ratchet"), &bad_utf8],
    ] {
        let out = run(args);
        assert!(out.status.code() == Some(2) && stderr(&out).contains("cannot read"));
    }

    let mut other_crate = receipt();
    other_crate["configuration"]["crate_name"] = json!("other");
    let oc = dir.write("other.json", &other_crate);
    let out = run([Path::new("--receipt"), &r, Path::new("--receipt"), &oc]);
    assert!(out.status.code() == Some(2) && stderr(&out).contains("for crate `other`"));
    let out = run([Path::new("--crate"), Path::new("wrong"), Path::new("--receipt"), &r]);
    assert!(out.status.code() == Some(2) && stderr(&out).contains("for crate `demo`"));

    // `--spec-src-root` resolves `--spec`, rejects bad `--spec` inputs, and
    // renders `--format text` and `--audit-assumptions`.
    let src_root = dir.0.join("src");
    fs::create_dir_all(src_root.join("sub")).unwrap();
    fs::write(src_root.join("sub/mod_item.rs"), "pub fn h() {}\n").unwrap();
    let bad_spec = dir.0.join("bad_spec.rs");
    fs::write(&bad_spec, "pub fn broken( {\n").unwrap();

    let sr = src_root.to_str().unwrap();
    let mut s_args =
        vec!["--format", "text", "--receipt", rs, "--request", qs, "--spec-src-root", sr];
    s_args.extend(["--spec", "sub/mod_item.rs"]);
    let out = run(s_args);
    assert!(out.status.success(), "{}", stderr(&out));
    let txt = stdout(&out);
    for needle in [
        "proven_conditional  rust-path-v1::a",
        "deferred            rust-path-v1::b",
        "crate: demo",
        "2 items, 1 unproven",
    ] {
        assert!(txt.contains(needle), "missing {needle:?} in {txt}");
    }

    let miss_sp = run(["--spec-src-root", sr, "--spec", "missing.rs"]);
    assert!(miss_sp.status.code() == Some(2) && stderr(&miss_sp).contains("cannot read"));
    let bad_sp = run(["--spec", bad_spec.to_str().unwrap()]);
    assert_eq!(bad_sp.status.code(), Some(2), "{}", stderr(&bad_sp));

    let out_audit = run(["--receipt", rs, "--audit-assumptions"]);
    let atxt = stdout(&out_audit);
    assert!(out_audit.status.success() && atxt.contains("view: --audit-assumptions"));
    assert!(atxt.contains("assumed             rust-path-v1::a"), "{atxt}");
}

#[test]
fn cli_ratchet_weakening_regression_unproven_growth_and_tiebreak() {
    let dir = super::Scratch::new("ratchet-edges");
    let r = dir.write("r.json", &receipt());
    let q = dir.write("q.json", &request(&["b"]));
    let (rs, qs) = (r.to_str().unwrap(), q.to_str().unwrap());

    let base_out = run(["--format", "json", "--receipt", rs, "--request", qs]);
    assert!(base_out.status.success());
    let base_p = dir.0.join("base.json");
    fs::write(&base_p, &base_out.stdout).unwrap();
    let bs = base_p.to_str().unwrap();

    // Strengthening (`experimental: false` + crate scope -> `proven_closed`)
    // passes `--ratchet`.
    let stronger = dir.write(
        "strong.json",
        &crate_receipt(de(r#"{"census":[
{"def_id":1,"path":"a","kind":"Fn","has_body":true,"selected":true,"required":true},
{"def_id":2,"path":"b","kind":"Fn","has_body":true,"selected":true,"required":true}],
"selected":[{"def_id":1,"path":"a","body_index":0},{"def_id":2,"path":"b","body_index":1}]}"#)),
    );
    let ss = stronger.to_str().unwrap();
    assert!(run(["--receipt", ss, "--ratchet", bs]).status.success());

    // Gaining a condition (`bounded_horizon:4`) triggers `weakened:`, while
    // passing `weak_p` before `r` still prefers fewer conditions on tie-break.
    let mut weak_val = receipt();
    weak_val["horizon"] = json!({"kind": "bounded", "k": 4});
    let weak_p = dir.write("weak.json", &weak_val);
    let ws = weak_p.to_str().unwrap();
    let weak_out = run(["--receipt", ws, "--request", qs, "--ratchet", bs]);
    assert_eq!(weak_out.status.code(), Some(1));
    assert!(
        stderr(&weak_out).contains("weakened: rust-path-v1::a: new conditions [bounded_horizon:4]")
    );
    let tie_out = run(["--receipt", ws, "--receipt", rs, "--request", qs, "--ratchet", bs]);
    assert!(tie_out.status.success(), "{}", stderr(&tie_out));

    // Replacing verified receipt with `proof_failed` + uncontracted `c`
    // triggers `regressed:` + `unproven items increased:`.
    let fail_r = dir.write(
        "fail.json",
        &json!({"schema_version": 3, "status": "proof_failed", "taint_reasons": []}),
    );
    let grow = dir.write(
        "grow.json",
        &de(r#"{"schema_version":3,"status":"selected_unit_verified",
"taint_reasons":[],"experimental":true,"spec_warnings":[],"scope":{"kind":"selected_unit",
"roots":["c"]},"configuration":{"crate_name":"demo"},"correspondence_provenance":{
"schema_version":1},"census":[
{"def_id":1,"path":"a","kind":"Fn","has_body":true,"selected":false,"required":false},
{"def_id":2,"path":"b","kind":"Fn","has_body":true,"selected":false,"required":true},
{"def_id":3,"path":"c","kind":"Fn","has_body":true,"selected":true,"required":true}],
"selected":[{"def_id":3,"path":"c","body_index":0}],
"audit":{"canonicalRoot":"Trusted.MirSemantics.UnitTheorem","axioms":["propext"],
"sorryDeclarations":[],"replay":true,"exactType":true}}"#),
    );
    let (fs, gs) = (fail_r.to_str().unwrap(), grow.to_str().unwrap());
    let fail_out = run(["--receipt", fs, "--receipt", gs, "--request", qs, "--ratchet", bs]);
    assert_eq!(fail_out.status.code(), Some(1));
    let ferr = stderr(&fail_out);
    assert!(ferr.contains("regressed: rust-path-v1::a: proven_conditional -> uncontracted"));
    assert!(ferr.contains("unproven items increased: 1 -> 2"), "{ferr}");

    // `missing:` finding, hand-written baseline omitting `conditions`, and
    // schema mismatch exit 2.
    let bj = |sch: &str, items: serde_json::Value| {
        let mut v = json!({"schema": sch, "crate": "demo", "audit_assumptions": false});
        v["items"] = items;
        v
    };
    let miss_i = json!([{"id": "rust-path-v1::x", "tier": "deferred"}]);
    let hand_i = json!([{"id": "rust-path-v1::a", "tier": "proven_conditional"}]);
    let miss_n = "missing: rust-path-v1::x (was deferred)";
    for (name, val, rc, code, needle) in [
        ("miss.json", bj("anneal-obligations/1", miss_i), rs, 1, miss_n),
        ("hand.json", bj("anneal-obligations/1", hand_i), ss, 0, ""),
        ("bad.json", bj("wrong", json!([])), rs, 2, "schema"),
    ] {
        let bp = dir.write(name, &val);
        let out = run(["--receipt", rc, "--ratchet", bp.to_str().unwrap()]);
        assert!(out.status.code() == Some(code) && stderr(&out).contains(needle), "{name}");
    }
}

#[test]
fn receipt_status_scope_census_and_envelope_validation_edges() {
    for st in ["compiler_failed", "proof_failed", "tool_failed", "unsupported"] {
        let p =
            Receipt::from_json(&json!({"schema_version": 3, "status": st, "taint_reasons": []}))
                .unwrap();
        assert!(p.crate_name.is_none() && p.discharge.is_none() && p.functions.is_empty());
    }
    for (v, needle) in
        [(json!([]), "JSON object"), (json!({"schema_version": 2}), "schema_version must be 3")]
    {
        assert!(Receipt::from_json(&v).unwrap_err().contains(needle));
    }
    for row in r#"{"status":"bogus"}::unrecognized receipt status;
{"status":"crate_verified","taint_reasons":["x"]}::disagrees with taint_reasons;
{"status":"tainted_crate_verified","taint_reasons":[]}::disagrees with taint_reasons;
{"status":"tainted_selected_unit_verified","taint_reasons":["x"]}::disagrees with scope kind;
{"scope":{"kind":"weird"}}::unrecognized receipt scope kind;
{"scope":{"kind":"crate","roots":["a"]}}::roots is not allowed;
{"scope":{"kind":"crate","instantiations":[]}}::instantiations is not allowed;
{"experimental":"yes"}::experimental` must be a boolean;
{"correspondence_provenance":{"schema_version":1,"applicable":1}}::applicable must be a boolean;
{"spec_warnings":[{"code":""}]}::code must be non-empty;
{"audit":{"canonicalRoot":"Trusted.MirSemantics.UnitTheorem","axioms":[],"sorryDeclarations":[],
"replay":true,"exactType":true}}::disagrees with scope kind"#
        .split(';')
    {
        let (ov, needle) = row.trim().split_once("::").unwrap();
        let err = Receipt::from_json(&crate_receipt(de(ov))).unwrap_err();
        assert!(err.contains(needle), "missing {needle:?} in {err}");
    }

    let mut bad_muts = Vec::new();
    let mut r1 = crate_receipt(json!({}));
    r1["census"][0]["selected"] = json!(false);
    bad_muts.push((r1, "leaves function `a` unselected"));
    let mut r2 = crate_receipt(json!({}));
    r2["census"]
        .as_array_mut()
        .unwrap()
        .push(de(r#"{"def_id":1,"path":"b","kind":"Fn","has_body":true,"selected":true}"#));
    bad_muts.push((r2, "lists def_id 1 twice"));
    let mut r3 = crate_receipt(json!({}));
    r3["selected"][0]["def_id"] = json!(99);
    bad_muts.push((r3, "not a census function with a body"));
    let (mut r4, mut r5, mut r6) = (receipt(), receipt(), receipt());
    r4["scope"]["roots"] = json!([""]);
    r5["scope"]["roots"] = json!([]);
    r6["scope"]["roots"] = json!(["b"]);
    bad_muts.extend([
        (r4, "entries must be non-empty"),
        (r5, "at least one root"),
        (r6, "disagrees with the census"),
    ]);
    for (v, needle) in bad_muts {
        assert!(Receipt::from_json(&v).unwrap_err().contains(needle));
    }

    // Envelope receipt errors plus v2 gaps, shims, horizon, and specWarnings.
    let h = "a".repeat(64);
    let env_base = |gaps: serde_json::Value, mir_v: u64, refs: serde_json::Value| {
        crate_receipt(json!({
            "spec_closure_sha256": h, "horizon": {"kind": "other"},
            "tcb_shims": [{"id": "s1", "status": "assumed"}],
            "model_system_relation": {"kind": "none"},
            "audit": {
                "canonicalRoot": "Trusted.Framework.CrateMirEnvelopeTheorem",
                "axioms": ["propext"], "sorryDeclarations": [], "replay": true, "exactType": true,
                "mirProfileVersion": mir_v, "specWarnings": [{"code": "W1"}],
                "specificationEnvelope": {
                    "refutations": refs, "stubs": ["ext_fn"],
                    "entries": [{"identity": "id1", "require_inhabited": false}], "gaps": gaps
                }
            }
        }))
    };
    let e_ref = Receipt::from_json(&env_base(json!([]), 2, json!(["ref"]))).unwrap_err();
    assert!(e_ref.contains("refutations"));
    let e_ver = Receipt::from_json(&env_base(json!([]), 3, json!([]))).unwrap_err();
    assert!(e_ver.contains("must be 1 or 2"));
    let mut no_cl = env_base(json!([]), 2, json!([]));
    no_cl.as_object_mut().unwrap().remove("spec_closure_sha256");
    assert!(Receipt::from_json(&no_cl).unwrap_err().contains("spec_closure_sha256"));

    let gaps = de(r#"["selectedUnitScope","rawLegacySpec","waivedInhabitation(x)",
"assumedExternalCallee(y)","configuredReferenceScope(z)","targetProfileScope(p2)",
"unbridgedSemantics(u)","callerMemoryThreadIsolation(c)","callerRawPtrAliasing(r)",
"unverifiedDownstream(d)","customGap"]"#);
    let mut env_ok = env_base(gaps, 2, json!([]));
    env_ok.as_object_mut().unwrap().remove("spec_warnings");
    let Discharge::Proven(conds) = Receipt::from_json(&env_ok).unwrap().discharge.unwrap() else {
        panic!("expected proven");
    };
    for c in "assumed_external_callee:ext_fn waived_inhabitation:id1 selected_unit_scope \
raw_legacy_spec waived_inhabitation:x assumed_external_callee:y configured_reference_scope:z \
target_profile_scope:p2 unbridged_semantics caller_memory_thread_isolation \
caller_raw_ptr_aliasing envelope_gap:customGap tcb_shim:assumed:s1 horizon:other \
model_system_relation:none spec_lint_not_run spec_warning:W1"
        .split(' ')
    {
        assert!(conds.contains(c), "missing {c} in {conds:?}");
    }
    let e_v1 = env_base(json!(["unbridgedSemantics(u)", "unverifiedDownstream(d)"]), 1, json!([]));
    let Discharge::Proven(c1) = Receipt::from_json(&e_v1).unwrap().discharge.unwrap() else {
        panic!("expected proven");
    };
    assert!(
        c1.contains("unbridged_semantics") && !c1.contains("envelope_gap:unverifiedDownstream(d)")
    );

    // Incomplete discharge flags: unrecognized root, `!replay`, `!exactType`,
    // nonfoundation axioms, `sorryAx` / `sorry_declarations`.
    let inc = Receipt::from_json(&crate_receipt(de(r#"{"sorry_declarations":["helper_decl"],
"audit":{"canonicalRoot":"Custom.Root","axioms":["MyAx"],"sorryDeclarations":[],"replay":false,
"exactType":false}}"#)))
    .unwrap();
    let Discharge::Incomplete(reasons) = inc.discharge.unwrap() else { panic!("expected inc") };
    for r in "sorry_in_proof nonfoundation_axiom:MyAx no_kernel_replay inexact_theorem_type \
unrecognized_canonical_root"
        .split(' ')
    {
        assert!(reasons.contains(r), "missing {r} in {reasons:?}");
    }
}

#[test]
fn request_ratchet_ledger_and_tier_api_edges() {
    for row in r#"[]::JSON object;{"schema_version":2}::schema_version must be 1;
{"schema_version":1,"compilation":{"crate_name":5},"scope":{"kind":"crate"}}::must be a string;
{"schema_version":1,"compilation":{},"scope":{"kind":"crate","roots":["a"]}}::
not allowed on a crate request;
{"schema_version":1,"compilation":{},"scope":{"kind":"crate","instantiations":[]}}::
not allowed on a crate request;
{"schema_version":1,"compilation":{},"scope":{"kind":"selected_unit","roots":[]}}::
at least one root or instantiation;
{"schema_version":1,"compilation":{},"scope":{"kind":"weird"}}::unrecognized request scope kind"#
        .split(';')
    {
        let (j, needle) = row.trim().split_once("::").unwrap();
        let err = Request::from_json(&de(j)).unwrap_err();
        assert!(err.contains(needle.trim()), "missing {needle:?} in {err}");
    }

    let req = Request::from_json(&de(r#"{"schema_version":1,"compilation":{"crate_name":"demo"},
"scope":{"kind":"selected_unit","roots":[],"instantiations":[
{"path":"mono","args":["'static"]},{"path":"gen_fn","args":["'_","u8"]}]}}"#))
    .unwrap();
    assert_eq!(req.scope_kind, ScopeKind::SelectedUnit);
    assert_eq!(req.roots, vec!["mono".to_string()]);
    assert_eq!(req.instantiated, vec![("gen_fn".into(), vec!["'_".into(), "u8".into()])]);

    for row in r#"1::JSON object;{"schema":"anneal-obligations/1","crate":5}::string or null;
{"schema":"anneal-obligations/1","crate":null,"audit_assumptions":false,
"items":[{"id":"x","tier":"bogus"}]}::unrecognized tier;
{"schema":"anneal-obligations/1","crate":null,"audit_assumptions":false,
"items":[{"id":"x","tier":"deferred"},{"id":"x","tier":"deferred"}]}::lists `x` twice"#
        .split(';')
    {
        let (j, needle) = row.trim().split_once("::").unwrap();
        assert!(Baseline::from_json(&de(j)).unwrap_err().contains(needle));
    }

    let mut items = BTreeMap::new();
    items.insert("rust-path-v1::a".into(), (Tier::ProvenClosed, BTreeSet::new()));
    let rc = Receipt::from_json(&receipt()).unwrap();
    let inp = LabeledInput { label: "r".into(), input: Input::Receipt(rc) };
    let ledger = anneal_obligations::build(&[inp], None, false).unwrap();
    let base_audit = Baseline { crate_name: Some("demo".into()), audit_assumptions: true, items };
    let e_aud = anneal_obligations::ratchet(&base_audit, &ledger).unwrap_err();
    assert!(e_aud.contains("with --audit-assumptions"));
    let base =
        Baseline { crate_name: Some("other".into()), audit_assumptions: false, ..base_audit };
    let e_cr = anneal_obligations::ratchet(&base, &ledger).unwrap_err();
    assert!(e_cr.contains("is for crate `other`"));

    assert_eq!(Tier::ALL.into_iter().filter(|t| t.is_proven()).count(), 2);
    assert_eq!(Tier::from_name("envelope_minted"), Some(Tier::EnvelopeMinted));
    assert_eq!(Tier::from_name("nope"), None);
}
