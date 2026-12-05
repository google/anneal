// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_obligations` canonical request hashing, receipt
//! envelope/horizon/provenance parsing, `SpecSource` and `spec_inputs`
//! escaping, crate/region-arg binding, and `Ledger::to_text` formatting.

#![forbid(unsafe_code)]

use anneal_obligations::{
    build, spec_inputs, Discharge, Input, LabeledInput, Receipt, Request, SpecSource, Tier,
};
use anneal_spec_lower::Source;
use serde_json::{json, Value};

fn full_unit_request_json() -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "src", "crate_root": "src/lib.rs", "crate_name": "demo",
            "crate_type": "lib", "panic": "unwind", "overflow_checks": true,
            "edition": "2024", "target": "x86_64-unknown-linux-gnu",
            "cfg": ["b_flag", "a_flag"],
            "env": {"Z": "9", "A": "1"},
            "source_files": ["src/lib.rs", "src/extra.rs"],
            "stdlib_crate": "core"
        },
        "scope": {
            "kind": "selected_unit",
            "roots": ["demo::r1", "demo::r0"],
            "instantiations": [{"path": "demo::g", "args": ["'a", "u8"]}]
        },
        "proof": {
            "source_root": "lean",
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "specification_module": "Specs.demo.Main",
            "theorem_module": null,
            "spec_closure": "closure_v1",
            "sources": [{"module": "Spec", "path": "Spec.lean", "role": "specification"}]
        }
    })
}

fn minimal_verified_receipt(crate_scope: bool) -> Value {
    let scope = if crate_scope {
        json!({"kind": "crate"})
    } else {
        json!({"kind": "selected_unit", "roots": ["demo::a"]})
    };
    let status = if crate_scope { "crate_verified" } else { "selected_unit_verified" };
    let root = if crate_scope {
        "Trusted.MirSemantics.CrateTheorem"
    } else {
        "Trusted.MirSemantics.UnitTheorem"
    };
    let mut selected = vec![json!({"def_id": 1, "path": "demo::a", "body_index": 0})];
    if crate_scope {
        selected.push(json!({"def_id": 2, "path": "demo::b", "body_index": 0}));
    }
    json!({
        "schema_version": 3,
        "status": status,
        "taint_reasons": [],
        "experimental": false,
        "spec_warnings": [],
        "scope": scope,
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": [
            {"def_id": 1, "path": "demo::a", "kind": "Fn", "has_body": true, "selected": true},
            {"def_id": 2, "path": "demo::b", "kind": "Fn", "has_body": true,
             "selected": crate_scope}
        ],
        "selected": selected,
        "audit": {
            "canonicalRoot": root,
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true
        }
    })
}

fn assert_err<T: std::fmt::Debug>(label: &str, res: Result<T, String>, needle: &str) {
    let err = res.expect_err(label);
    assert!(err.contains(needle), "{label}: expected `{needle}`, got `{err}`");
}

#[test]
fn request_sha256_canonical_hash_and_schema_rejection_edges() {
    let full = full_unit_request_json();
    let req = Request::from_json(&full).unwrap();
    let sha_full = req.request_sha256.expect("full request should produce canonical sha256");
    assert_eq!(sha_full, "3af26c95a739d59234d3c136096947e70f6a8fb5c0c8d8a38d180e928608d035");

    // Empty `proof.sources: []` uses `[]` rather than multiline array indent.
    let mut empty_proof_sources = full.clone();
    empty_proof_sources["proof"]["sources"] = json!([]);
    let sha_empty_src = Request::from_json(&empty_proof_sources).unwrap().request_sha256.unwrap();
    assert_eq!(sha_empty_src, "4dd5263036e407d61b32e4cb7b775637b72b5e8122ffd64acf50c0dea66e77b1");

    // Omitting any required `/compilation` path key falls back to `Ok(None)`.
    for omitted in ["source_root", "crate_root", "crate_name", "source_files"] {
        let mut stub = full.clone();
        stub["compilation"].as_object_mut().unwrap().remove(omitted);
        assert_eq!(Request::from_json(&stub).unwrap().request_sha256, None, "omit {omitted}");
    }

    // Schema/type errors inside canonical_request_sha256 fail closed.
    type MutCase<'a> = (&'a str, fn(&mut Value));
    let bad_cases: [MutCase<'_>; 21] = [
        ("/proof must be an object", |v| v["proof"] = json!(42)),
        ("unknown field `extra` in request", |v| v["extra"] = json!(1)),
        ("unknown field `/compilation/bogus`", |v| v["compilation"]["bogus"] = json!(1)),
        ("/compilation/source_root must be a string", |v| {
            v["compilation"]["source_root"] = json!(9);
        }),
        ("unrecognized `/compilation/crate_type`", |v| {
            v["compilation"]["crate_type"] = json!("dylib");
        }),
        ("unrecognized `/compilation/panic`", |v| v["compilation"]["panic"] = json!("trap")),
        ("/compilation/overflow_checks must be a boolean", |v| {
            v["compilation"]["overflow_checks"] = json!("yes");
        }),
        ("/compilation/cfg must be an array of strings", |v| v["compilation"]["cfg"] = json!([1])),
        ("/compilation/env must be an object", |v| v["compilation"]["env"] = json!([])),
        ("/compilation/env values must be strings", |v| {
            v["compilation"]["env"] = json!({"K": 5});
        }),
        ("/compilation/source_files must be an array of strings", |v| {
            v["compilation"]["source_files"] = json!([true]);
        }),
        ("/compilation/stdlib_crate must be a string", |v| {
            v["compilation"]["stdlib_crate"] = json!(7);
        }),
        ("unknown field `/scope/extra` in request", |v| v["scope"]["extra"] = json!(1)),
        ("unknown field `/scope/instantiations/0/extra`", |v| {
            v["scope"]["instantiations"][0]["extra"] = json!(1);
        }),
        ("unknown field `/proof/extra` in request", |v| v["proof"]["extra"] = json!(1)),
        ("/proof/source_root must be a string", |v| {
            v["proof"].as_object_mut().unwrap().remove("source_root");
        }),
        ("/proof/spec_closure must be a string or null", |v| {
            v["proof"]["spec_closure"] = json!([])
        }),
        ("/proof/sources must be an array", |v| v["proof"]["sources"] = json!({})),
        ("/proof/sources/0 must be an object", |v| v["proof"]["sources"] = json!(["x"])),
        ("/proof/sources/0/module must be a string", |v| {
            v["proof"]["sources"][0]["module"] = json!(false);
        }),
        ("unrecognized `/proof/sources/0/role`", |v| {
            v["proof"]["sources"][0]["role"] = json!("helper");
        }),
    ];
    for (needle, mutate) in bad_cases {
        let mut doc = full.clone();
        mutate(&mut doc);
        assert_err(needle, Request::from_json(&doc), needle);
    }

    let mut crate_extra = json!({
        "schema_version": 1,
        "compilation": full["compilation"].clone(),
        "scope": {"kind": "crate", "extra": true},
        "proof": full["proof"].clone(),
    });
    assert_err(
        "crate extra",
        Request::from_json(&crate_extra),
        "unknown field `/scope/extra` on crate",
    );
    crate_extra["scope"] = json!({"kind": "crate"});
    let crate_req = Request::from_json(&crate_extra).unwrap();
    assert_ne!(crate_req.request_sha256.unwrap(), sha_full);
}

#[test]
fn receipt_envelope_horizon_sorry_and_provenance_edges() {
    // Envelope receipt + horizon + correspondence_provenance condition folding.
    let mut env_rcpt = minimal_verified_receipt(false);
    env_rcpt["spec_closure_sha256"] = json!("a".repeat(64));
    env_rcpt["horizon"] = json!({"kind": "bounded", "k": 12});
    env_rcpt["correspondence_provenance"] = json!({
        "schema_version": 1,
        "applicable": false,
        "taint_reasons": ["custom_taint"],
        "qualifiers": {
            "scope_kind": "partial_gate",
            "choice_total": false,
            "assumed_seams": ["seam_1"]
        },
        "claim_kind": "weak_refines"
    });
    env_rcpt["audit"]["canonicalRoot"] = json!("Trusted.Framework.UnitMirEnvelopeTheorem");
    env_rcpt["audit"]["mirProfileVersion"] = json!(2);
    env_rcpt["audit"]["specificationEnvelope"] = json!({
        "stubs": ["ext_fn"],
        "entries": [{"identity": "demo::a", "require_inhabited": false}],
        "gaps": [
            "waivedInhabitation(demo::g)",
            "targetProfileScope(v2)",
            "unverifiedDownstream(ld)",
        ],
        "refutations": []
    });
    let parsed = Receipt::from_json(&env_rcpt).unwrap();
    let Some(Discharge::Proven(conds)) = parsed.discharge else {
        panic!("expected proven discharge, got {:?}", parsed.discharge);
    };
    for expected in [
        "assumed_external_callee:ext_fn",
        "waived_inhabitation:demo::a",
        "waived_inhabitation:demo::g",
        "target_profile_scope:v2",
        "unbridged_semantics",
        "caller_memory_thread_isolation",
        "bounded_horizon:12",
        "correspondence_taint:custom_taint",
        "correspondence_scope:partial_gate",
        "correspondence_taint:choice_total_false",
        "correspondence_taint:assumed_seams_present",
        "correspondence_claim:weak_refines",
    ] {
        assert!(conds.contains(expected), "missing `{expected}` in {conds:?}");
    }
    assert!(!conds.iter().any(|c| c.contains("unverifiedDownstream")));
    assert!(!conds.contains("correspondence_not_bound"));

    // Top-level `/sorry_declarations` taints a receipt to `Incomplete`.
    let mut sorry_rcpt = minimal_verified_receipt(false);
    sorry_rcpt["sorry_declarations"] = json!(["demo::a"]);
    let sorry_parsed = Receipt::from_json(&sorry_rcpt).unwrap();
    let Some(Discharge::Incomplete(reasons)) = sorry_parsed.discharge else {
        panic!("expected incomplete discharge");
    };
    assert!(reasons.contains("sorry_in_proof"));

    // Reject malformed horizon, sorry_declarations, envelope, and provenance.
    type MutCase<'a> = (&'a str, fn(&mut Value));
    let bad_rcpts: [MutCase<'_>; 8] = [
        ("/sorry_declarations must be an array of strings", |v| {
            v["sorry_declarations"] = json!("oops");
        }),
        ("/horizon must be an object", |v| v["horizon"] = json!("unbounded")),
        ("/correspondence_provenance/taint_reasons must be an array", |v| {
            v["correspondence_provenance"]["taint_reasons"] = json!([1]);
        }),
        ("/correspondence_provenance/qualifiers must be an object", |v| {
            v["correspondence_provenance"]["qualifiers"] = json!([]);
        }),
        ("/correspondence_provenance/claim_kind must be a string", |v| {
            v["correspondence_provenance"]["claim_kind"] = json!(true);
        }),
        ("envelope receipt requires `spec_closure_sha256`", |v| {
            v["audit"]["canonicalRoot"] = json!("Trusted.Framework.UnitMirEnvelopeTheorem");
        }),
        ("/audit/specificationEnvelope/entries must be an array", |v| {
            v["spec_closure_sha256"] = json!("b".repeat(64));
            v["audit"]["canonicalRoot"] = json!("Trusted.Framework.UnitMirEnvelopeTheorem");
            v["audit"]["specificationEnvelope"] =
                json!({"stubs": [], "entries": {}, "gaps": [], "refutations": []});
        }),
        ("/audit/specificationEnvelope/entries/0 must be an object", |v| {
            v["spec_closure_sha256"] = json!("b".repeat(64));
            v["audit"]["canonicalRoot"] = json!("Trusted.Framework.UnitMirEnvelopeTheorem");
            v["audit"]["specificationEnvelope"] =
                json!({"stubs": [], "entries": [1], "gaps": [], "refutations": []});
        }),
    ];
    for (needle, mutate) in bad_rcpts {
        let mut doc = minimal_verified_receipt(false);
        mutate(&mut doc);
        assert_err(needle, Receipt::from_json(&doc), needle);
    }
}

#[test]
fn crate_request_region_instantiation_and_spec_source_edges() {
    // Crate-scoped request propagates onto all census items and requires a
    // matching whole-crate receipt (selected-unit receipt stays Deferred).
    let base_req = full_unit_request_json();
    let crate_req_json = json!({
        "schema_version": 1,
        "compilation": base_req["compilation"].clone(),
        "scope": {"kind": "crate"},
        "proof": base_req["proof"].clone(),
    });
    let crate_req = Request::from_json(&crate_req_json).unwrap();
    let crate_sha = crate_req.request_sha256.clone().unwrap();

    let make_crate_inputs = |lbl: &str, rcpt: &Value| {
        vec![
            LabeledInput { label: "r.json".into(), input: Input::Request(crate_req.clone()) },
            LabeledInput {
                label: lbl.into(),
                input: Input::Receipt(Receipt::from_json(rcpt).unwrap()),
            },
        ]
    };

    let mut unit_rcpt_json = minimal_verified_receipt(false);
    unit_rcpt_json["request_sha256"] = json!(crate_sha);
    let unit_ledger =
        build(&make_crate_inputs("u.json", &unit_rcpt_json), Some("demo"), false).unwrap();
    assert_eq!(unit_ledger.items["rust-path-v1::demo::a"].tier, Tier::Deferred);
    assert_eq!(unit_ledger.items["rust-path-v1::demo::b"].tier, Tier::Deferred);

    let mut crate_rcpt_json = minimal_verified_receipt(true);
    crate_rcpt_json["request_sha256"] = json!(crate_sha);
    let crate_ledger =
        build(&make_crate_inputs("c.json", &crate_rcpt_json), Some("demo"), false).unwrap();
    assert_eq!(crate_ledger.items["rust-path-v1::demo::a"].tier, Tier::ProvenClosed);
    assert_eq!(crate_ledger.items["rust-path-v1::demo::b"].tier, Tier::ProvenClosed);

    // Region-only lifetimes (`'static`, `'_`) promote; `'a` stays generic.
    let reg_req = Request::from_json(&json!({
        "schema_version": 1,
        "compilation": {"crate_name": "demo"},
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [
                {"path": "demo::a", "args": [" 'static ", "'_"]},
                {"path": "demo::b", "args": ["'a"]}
            ]
        }
    }))
    .unwrap();
    assert_eq!(reg_req.roots, vec!["demo::a".to_owned()]);
    assert_eq!(reg_req.instantiated, vec![("demo::b".to_owned(), vec!["'a".to_owned()])]);

    // `SpecSource::targets` binds synthetic target paths without digests.
    let spec_src = SpecSource::from(vec!["demo::a".to_owned()]);
    assert_eq!(spec_src.target_paths(), &["demo::a".to_owned()]);
    let spec_inputs_only = vec![
        LabeledInput { label: "spec.rs".into(), input: Input::Spec(spec_src) },
        LabeledInput {
            label: "u.json".into(),
            input: Input::Receipt(Receipt::from_json(&minimal_verified_receipt(false)).unwrap()),
        },
    ];
    let spec_ledger = build(&spec_inputs_only, Some("demo"), false).unwrap();
    assert_eq!(spec_ledger.items["rust-path-v1::demo::a"].tier, Tier::Deferred);

    // `spec_inputs` escapes control and bidi chars in `Source.label` on error.
    let bad_sources = [Source {
        label: "bad\n\u{202E}file.rs".into(),
        module: vec!["demo".into()],
        text: "external_spec! { #[spec] fn a(); #[spec] fn a(); }".into(),
    }];
    let spec_err = spec_inputs(&bad_sources).expect_err("duplicate spec target should fail");
    assert!(spec_err.contains("bad\\n\\u{202e}file.rs"), "got `{spec_err}`");
    assert!(spec_err.contains("E_ANNEAL_DUPLICATE_TARGET"), "got `{spec_err}`");
    assert!(spec_err.contains("specified more than once"), "got `{spec_err}`");
}

#[test]
fn ledger_to_text_and_audit_assumptions_edges() {
    // Empty items omit leading blank line and render crate + summary counts.
    let empty_ledger = build(&[], Some("cr\nate\u{202E}name"), true).unwrap();
    let empty_txt = empty_ledger.to_text();
    assert!(empty_txt.starts_with("crate: cr\\nate\\u{202e}name\n"), "got:\n{empty_txt}");
    assert!(empty_txt.contains("view: --audit-assumptions"));
    assert!(empty_txt.contains("0 items, 0 unproven\n"));

    // Non-empty items render escaped IDs, `[conditions]`, Assumed downgrade,
    // blank line separator before summary, and per-tier counts.
    let mut rcpt = minimal_verified_receipt(false);
    rcpt["census"][0]["path"] = json!("demo::a\nbad\u{202E}");
    rcpt["selected"][0]["path"] = json!("demo::a\nbad\u{202E}");
    rcpt["scope"]["roots"] = json!(["demo::a\nbad\u{202E}"]);
    rcpt["horizon"] = json!({"kind": "bounded\nline", "k": 4});
    let inputs = vec![LabeledInput {
        label: "rcpt.json".into(),
        input: Input::Receipt(Receipt::from_json(&rcpt).unwrap()),
    }];
    let ledger = build(&inputs, Some("demo"), true).unwrap();
    assert_eq!(ledger.items["rust-path-v1::demo::a\nbad\u{202E}"].tier, Tier::Assumed);
    assert_eq!(ledger.items["rust-path-v1::demo::b"].tier, Tier::Uncontracted);

    let txt = ledger.to_text();
    assert!(txt.contains(
        "assumed             rust-path-v1::demo::a\\nbad\\u{202e}  \
         [horizon:bounded\\nline, selected_unit_scope]\n"
    ));
    assert!(txt.contains("\n\ncrate: demo\n"));
    assert!(txt.contains("2 items, 2 unproven\n"));
    assert!(txt.contains("  assumed             1\n"));
    assert!(txt.contains("  uncontracted        1\n"));
}
