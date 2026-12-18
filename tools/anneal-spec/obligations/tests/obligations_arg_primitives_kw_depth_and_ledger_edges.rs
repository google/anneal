// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_obligations` CLI JSON path labels, SHA-256
//! 56-byte block padding, source statuses, ratchet deferred conditions,
//! envelope gap preservation, and generic-arg parsing/compatibility edges.

#![forbid(unsafe_code)]

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_obligations::{
    build, ratchet, Baseline, Discharge, Entry, Input, LabeledInput, Receipt, Request, Tier,
};
use serde_json::{json, Value};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("anneal-ob-edges-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create scratch dir");
        Self(dir)
    }

    fn write(&self, name: &str, val: &Value) -> PathBuf {
        let p = self.0.join(name);
        fs::write(&p, serde_json::to_string_pretty(val).expect("serialize json"))
            .expect("write file");
        p
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn unit_receipt(census: Value, selected: Value, scope: Value) -> Value {
    json!({
        "schema_version": 3, "status": "selected_unit_verified", "taint_reasons": [],
        "experimental": false, "spec_warnings": [], "scope": scope,
        "configuration": {"crate_name": "demo"},
        "correspondence_provenance": {"schema_version": 1},
        "census": census, "selected": selected,
        "audit": {"canonicalRoot": "Trusted.MirSemantics.UnitTheorem", "axioms": ["propext"],
                  "sorryDeclarations": [], "replay": true, "exactType": true},
    })
}

fn inst_receipt(census_path: &str, selected_path: &str, r_arg: &str) -> Value {
    unit_receipt(
        json!([{"def_id": 1, "path": census_path, "kind": "Fn",
                "has_body": true, "selected": false, "required": true}]),
        json!([{"def_id": 1, "path": selected_path, "body_index": 0}]),
        json!({"kind": "selected_unit", "roots": [],
               "instantiations": [{"path": census_path, "args": [r_arg]}]}),
    )
}

fn inst_req(crate_name: &str, path: &str, args: &[&str]) -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "src", "crate_root": "src/lib.rs", "crate_name": crate_name,
            "source_files": ["src/lib.rs"],
        },
        "scope": {"kind": "selected_unit", "roots": [],
                  "instantiations": [{"path": path, "args": args}]},
        "proof": {"source_root": "lean", "specification": "Spec.specs", "theorem": "Proof.v",
                  "specification_module": null, "theorem_module": null, "sources": []},
    })
}

fn build_entry(req_v: Value, mut rcpt_v: Value, id: &str, bind_sha: bool) -> Entry {
    let req = Request::from_json(&req_v).expect("valid request");
    if bind_sha {
        rcpt_v["request_sha256"] = json!(req.request_sha256.as_deref().expect("request_sha256"));
    }
    let rcpt = Receipt::from_json(&rcpt_v).expect("valid receipt");
    let ledger = build(
        &[
            LabeledInput { label: "r.json".into(), input: Input::Receipt(rcpt) },
            LabeledInput { label: "q.json".into(), input: Input::Request(req) },
        ],
        None,
        false,
    )
    .expect("build ledger");
    ledger
        .items
        .get(&format!("rust-path-v1::{id}"))
        .unwrap_or_else(|| panic!("missing item `{id}` in {:?}", ledger.items))
        .clone()
}

fn assert_binds(census: &str, selected: &str, req_args: &[&str], rcpt_arg: &str, matched: bool) {
    let entry = build_entry(
        inst_req("demo", census, req_args),
        inst_receipt(census, selected, rcpt_arg),
        selected,
        true,
    );
    let has_req = entry.contracts.contains("request:q.json");
    assert_eq!(
        has_req, matched,
        "census={census} selected={selected} req_args={req_args:?} rcpt_arg={rcpt_arg}"
    );
    if matched {
        assert_eq!(entry.tier, Tier::ProvenConditional);
    }
}

#[test]
fn cli_json_paths_sha256_56_boundary_ledger_status_and_ratchet_edges() {
    // 632-byte canonical request (`632 % 64 == 56`) takes the two-block
    // length-padding tail (`rem.len() < 56` vs `<= 56` boundary).
    let root_56 = "demo::axxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx";
    let expected_sha = "1d891b9eda0758e71010a29c97fcb21602b5efa6638d3c41c9da92e17c1ab3c4";
    let req_56_json = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "src", "crate_root": "src/lib.rs", "crate_name": "demo",
            "crate_type": "lib", "panic": "unwind", "edition": "2024",
            "target": "x86_64-unknown-linux-gnu", "cfg": [], "env": {},
            "source_files": ["src/lib.rs"],
        },
        "scope": {"kind": "selected_unit", "roots": [root_56]},
        "proof": {
            "source_root": "lean", "specification": "Spec.specs", "theorem": "Proof.verify",
            "specification_module": null, "theorem_module": null, "sources": [],
        },
    });
    let parsed_req = Request::from_json(&req_56_json).expect("parse 56-mod-64 request");
    assert_eq!(parsed_req.request_sha256.as_deref(), Some(expected_sha));

    let mut rcpt_56 = unit_receipt(
        json!([{"def_id": 1, "path": root_56, "kind": "Fn",
                "has_body": true, "selected": true, "required": true}]),
        json!([{"def_id": 1, "path": root_56, "body_index": 0}]),
        json!({"kind": "selected_unit", "roots": [root_56]}),
    );
    rcpt_56["request_sha256"] = json!(expected_sha);

    let dir = Scratch::new("cli-json");
    let req_path = dir.write("req.json", &req_56_json);
    let rcpt_path = dir.write("rcpt.json", &rcpt_56);
    let out = Command::new(env!("CARGO_BIN_EXE_cargo-anneal-obligations"))
        .args(["--format", "json", "--request"])
        .arg(&req_path)
        .arg("--receipt")
        .arg(&rcpt_path)
        .output()
        .expect("run cargo-anneal-obligations");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let doc: Value = serde_json::from_slice(&out.stdout).expect("parse CLI JSON");
    let (req_s, rcpt_s) = (req_path.display().to_string(), rcpt_path.display().to_string());
    let srcs = doc["sources"].as_array().expect("sources");
    assert!(srcs.iter().any(|s| s["kind"] == "request" && s["path"] == req_s));
    assert!(srcs.iter().any(|s| s["kind"] == "receipt" && s["path"] == rcpt_s));
    let item = &doc["items"][0];
    assert_eq!(item["tier"], "proven_conditional");
    assert_eq!(item["contracts"], json!([format!("request:{req_s}")]));
    assert_eq!(item["evidence"], json!(rcpt_s));

    // Mismatched sha256 fails to bind (`Tier::Deferred`).
    let mut rcpt_bad = rcpt_56.clone();
    rcpt_bad["request_sha256"] = json!("0".repeat(64));
    assert_eq!(build_entry(req_56_json, rcpt_bad, root_56, false).tier, Tier::Deferred);

    // `Ledger::build` preserves `SourceInfo.status` only for `Input::Receipt`.
    let ledger = build(
        &[
            LabeledInput {
                label: "r.json".into(),
                input: Input::Receipt(Receipt::from_json(&rcpt_56).expect("rcpt")),
            },
            LabeledInput { label: "q.json".into(), input: Input::Request(parsed_req) },
        ],
        None,
        false,
    )
    .expect("build");
    assert_eq!(ledger.sources[0].status.as_deref(), Some("selected_unit_verified"));
    assert_eq!(ledger.sources[1].status, None);

    // `ratchet` ignores new `Deferred` conditions, flags `ProvenConditional`.
    let base = Baseline {
        crate_name: Some("demo".into()),
        audit_assumptions: false,
        items: BTreeMap::from([
            ("rust-path-v1::d".into(), (Tier::Deferred, BTreeSet::new())),
            ("rust-path-v1::p".into(), (Tier::ProvenConditional, BTreeSet::from(["c1".into()]))),
        ]),
    };
    let mk_entry = |tier: Tier, conds: &[&str]| Entry {
        tier,
        conditions: conds.iter().map(|s| (*s).to_owned()).collect(),
        ..Entry::default()
    };
    let mut cur = ledger;
    cur.items = BTreeMap::from([
        ("rust-path-v1::d".into(), mk_entry(Tier::Deferred, &["missing_proof"])),
        ("rust-path-v1::p".into(), mk_entry(Tier::ProvenConditional, &["c1"])),
    ]);
    assert_eq!(ratchet(&base, &cur).expect("ratchet deferred"), Vec::<String>::new());
    cur.items.get_mut("rust-path-v1::p").unwrap().conditions.insert("c2".into());
    let weakened = ratchet(&base, &cur).expect("ratchet weakened");
    assert!(weakened.iter().any(|f| f.contains("weakened: rust-path-v1::p")), "{weakened:?}");

    // Non-`unverifiedDownstream(...)` parenthesized gaps stay in `conditions`.
    let mut env_rcpt = unit_receipt(
        json!([{"def_id": 1, "path": "demo::a", "kind": "Fn",
                "has_body": true, "selected": true, "required": true}]),
        json!([{"def_id": 1, "path": "demo::a", "body_index": 0}]),
        json!({"kind": "selected_unit", "roots": ["demo::a"]}),
    );
    env_rcpt["spec_closure_sha256"] = json!("0".repeat(64));
    env_rcpt["audit"] = json!({
        "canonicalRoot": "Trusted.Framework.UnitMirEnvelopeTheorem",
        "mirProfileVersion": 2,
        "axioms": ["propext"], "sorryDeclarations": [],
        "specificationEnvelope": {
            "refutations": [], "stubs": [], "entries": [],
            "gaps": ["customGap(foo)", "unverifiedDownstream(bar)"],
        },
        "replay": true, "exactType": true,
    });
    let parsed_env = Receipt::from_json(&env_rcpt).expect("parse envelope receipt");
    let Some(Discharge::Proven(conds)) = parsed_env.discharge else { panic!("expected Proven") };
    assert!(conds.contains("envelope_gap:customGap(foo)"), "{conds:?}");
    assert!(!conds.contains("envelope_gap:unverifiedDownstream(bar)"), "{conds:?}");
}

#[test]
fn arg_parser_kw_ident_empty_turbofish_fn_ptr_depth_and_compiler_expr_edges() {
    assert_binds("demo::f", "demo::f::<&mut_alias>", &["&mut_alias"], "&mut_alias", true);
    assert_binds("demo::f", "demo::f::<dyn_trait>", &["dyn_trait"], "dyn_trait", true);
    assert_binds("demo::f", "demo::f::<dyn_trait>", &["u8"], "dyn_trait", false);
    assert_binds("demo::f", "demo::f::<&mut u8>", &["&mut u8"], "&mut u8", true);
    assert_binds("demo::f", "demo::f::<&mut_alias>", &["&mut _alias"], "&mut_alias", false);

    assert_binds("demo::f", "demo::f::<_Hidden>", &["_Hidden"], "_Hidden", true);
    assert_binds("demo::f", "demo::f::<u8>", &["9Bad"], "u8", false);
    assert!(Receipt::from_json(&inst_receipt("demo::f", "demo::f::<9Bad>", "9Bad")).is_err());

    // Empty segment before turbofish (`::<u8>::foo`) fails closed cleanly.
    let empty_tf = build_entry(
        inst_req("demo", "::<u8>::foo", &["u8"]),
        inst_receipt("demo::f", "demo::f::<u8>", "u8"),
        "demo::f::<u8>",
        true,
    );
    assert!(!empty_tf.contracts.contains("request:q.json"));
    assert!(Receipt::from_json(&inst_receipt("demo::f", "::<u8>::foo", "u8")).is_err());

    // Depth tracking in `fn(...)` inputs and outputs enforces `depth <= 32`.
    let ok_in = format!("{}u8{}", "fn(".repeat(15), ")".repeat(15));
    let deep_in = format!("{}u8{}", "fn(".repeat(16), ")".repeat(16));
    assert_binds("demo::f", &format!("demo::f::<{ok_in}>"), &[&ok_in], &ok_in, true);
    let deep_in_r = inst_receipt("demo::f", &format!("demo::f::<{deep_in}>"), &deep_in);
    assert!(Receipt::from_json(&deep_in_r).is_err());
    let ok_out = format!("{}u8", "fn() -> ".repeat(15));
    let deep_out = format!("{}u8", "fn() -> ".repeat(16));
    assert_binds("demo::f", &format!("demo::f::<{ok_out}>"), &[&ok_out], &ok_out, true);
    let deep_out_r = inst_receipt("demo::f", &format!("demo::f::<{deep_out}>"), &deep_out);
    assert!(Receipt::from_json(&deep_out_r).is_err());

    // Brace const `{ 1 }` is accepted in compiler mode, rejected in request.
    assert_binds("demo::f", "demo::f::<{ 1 }>", &["1"], "1", true);
    assert_binds("demo::f", "demo::f::<{ 1 }>", &["{ 1 }"], "1", false);

    // Trailing underscore before integer suffix (`1_u8`) vs invalid forms.
    assert_binds("demo::f", "demo::f::<1u8>", &["1_u8"], "1u8", true);
    assert_binds("demo::f", "demo::f::<1u8>", &["1_u8x"], "1u8", false);

    // Balanced `dyn Bound<[u8; 1], u16>` parses; unbalanced `dyn Bound(` fails.
    assert_binds(
        "demo::<impl Tr<dyn Bound<[u8; 1], u16>> for T>::m",
        "demo::<u8 as Tr<dyn Bound<[u8; 1], u16>>>::m",
        &["u8"],
        "u8",
        true,
    );
    let bad_c = inst_receipt("demo::<impl Tr for T>::m", "demo::<dyn Bound( as Tr>::m", "u8");
    assert!(Receipt::from_json(&bad_c).is_err());
}

#[test]
fn adt_compat_nonzero_prim_nonwildcard_and_single_inst_edges() {
    // One-stdlib-root (`alloc::Vec` vs `my_crate::Vec`) and non-allowlisted
    // bare monomorphic leaf (`CustomError` vs `core::ops::CustomError`).
    let mono = |c_path: &str, s_path: &str| {
        Receipt::from_json(&unit_receipt(
            json!([{"def_id": 1, "path": c_path, "kind": "Fn",
                    "has_body": true, "selected": false, "required": true}]),
            json!([{"def_id": 1, "path": s_path, "body_index": 0}]),
            json!({"kind": "selected_unit", "roots": [],
                   "instantiations": [{"path": c_path, "args": []}]}),
        ))
    };
    assert!(mono("<alloc::string::String as Tr>::f", "<std::string::String as Tr>::f").is_ok());
    assert!(mono("<alloc::Vec as Tr>::f", "<my_crate::Vec as Tr>::f").is_err());
    assert!(mono("<String as Tr>::f", "<alloc::string::String as Tr>::f").is_ok());
    assert!(mono("<CustomError as Tr>::f", "<core::ops::CustomError as Tr>::f").is_err());

    // `crate::LocalTy` vs `my_crate::LocalTy` (when crate is `my_crate`),
    // `::RootType` vs `::RootType`/`RootType`, and `::foo` vs `foo::foo`.
    let mut rcpt_mc = inst_receipt("demo::f", "demo::f::<my_crate::LocalTy>", "my_crate::LocalTy");
    rcpt_mc["configuration"] = json!({"crate_name": "my_crate"});
    let mc_check = |arg: &str| {
        build_entry(
            inst_req("my_crate", "demo::f", &[arg]),
            rcpt_mc.clone(),
            "demo::f::<my_crate::LocalTy>",
            true,
        )
    };
    let e_mc = mc_check("crate::LocalTy");
    assert!(e_mc.contracts.contains("request:q.json") && e_mc.tier == Tier::ProvenConditional);
    // Same-crate-root re-export tolerance: `my_crate::sub::LocalTy` binds to
    // `my_crate::LocalTy` unless the census names a distinct concrete ADT.
    assert!(mc_check("my_crate::sub::LocalTy").contracts.contains("request:q.json"));
    assert!(!mc_check("other_crate::LocalTy").contracts.contains("request:q.json"));

    assert_binds("demo::f", "demo::f::<::RootType>", &["::RootType"], "::RootType", true);
    assert_binds("demo::f", "demo::f::<RootType>", &["::RootType"], "RootType", false);
    assert_binds("demo::f", "demo::f::<foo::foo>", &["::foo"], "foo::foo", false);
    assert_binds("demo::f", "demo::f::<foo::foo>", &["foo::foo"], "foo::foo", true);

    // `::u8` and `u8::Item` must not collapse to `Prim("u8")`.
    assert_binds("demo::f", "demo::f::<u8>", &["u8"], "u8", true);
    assert_binds("demo::f", "demo::f::<u8>", &["::u8"], "u8", false);
    assert_binds("demo::f", "demo::f::<u8>", &["u8::Item"], "u8", false);

    // Primitives `bool`/`char`/`str`/`f32`/`f64` must not become wildcards.
    for prim in ["bool", "char", "str", "f32", "f64"] {
        assert_binds("demo::f", &format!("demo::f::<{prim}>"), &[prim], prim, true);
        let wild =
            inst_receipt(&format!("demo::<impl Tr for {prim}>::m"), "demo::<u8 as Tr>::m", "u8");
        assert!(Receipt::from_json(&wild).is_err(), "{prim} must not wildcard-match u8");
    }

    // `std::num::NonZeroU8` aliases `core::num::NonZero<u8>`; user type fails.
    let nz = "core::num::NonZero<u8>";
    assert_binds("demo::f", "demo::f::<std::num::NonZeroU8>", &[nz], "std::num::NonZeroU8", true);
    let u_nz = "my_crate::foo::NonZeroU8";
    assert_binds("demo::f", &format!("demo::f::<{u_nz}>"), &[nz], u_nz, false);

    // Non-generic `demo::<impl Foo>::bar` must not match non-empty args;
    // 2-segment default trait method `MyTrait::default_fn` must match.
    let rcpt_mono = unit_receipt(
        json!([{"def_id": 1, "path": "demo::<impl Foo>::bar", "kind": "AssocFn",
                "has_body": true, "selected": false, "required": true}]),
        json!([{"def_id": 1, "path": "demo::<impl Foo>::bar::<'_>", "body_index": 0}]),
        json!({"kind": "selected_unit", "roots": [],
               "instantiations": [{"path": "demo::<impl Foo>::bar", "args": []}]}),
    );
    assert!(Receipt::from_json(&rcpt_mono).is_ok());
    let mut rcpt_bad_mono = rcpt_mono;
    rcpt_bad_mono["scope"]["instantiations"] =
        json!([{"path": "demo::<impl Foo>::bar", "args": ["Foo"]}]);
    assert!(Receipt::from_json(&rcpt_bad_mono).is_err());

    assert_binds("MyTrait::default_fn", "<u8 as MyTrait>::default_fn", &["u8"], "u8", true);
    assert!(Receipt::from_json(&inst_receipt("default_fn", "<u8 as MyTrait>::default_fn", "u8"))
        .is_err());
}
