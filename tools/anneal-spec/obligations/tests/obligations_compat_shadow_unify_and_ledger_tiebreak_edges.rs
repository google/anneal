// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for path/alias compatibility, concrete-type shadowing,
//! pattern unification, generic/path parsing, and ledger tie-breaks.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_obligations::{build, Input, LabeledInput, Receipt, Request, Tier};
use serde_json::{json, Value};

fn census_fn(def_id: u64, path: &str, selected: bool) -> Value {
    json!({"def_id": def_id, "path": path, "kind": "Fn", "has_body": true, "selected": selected})
}

fn census_item(path: &str, kind: &str) -> Value {
    json!({"def_id": 999, "path": path, "kind": kind, "has_body": false, "selected": false})
}

fn try_unit_match(
    crate_name: &str,
    census_entries: Vec<Value>,
    inst_path: &str,
    inst_args: &[&str],
    selected_path: &str,
) -> Result<Receipt, String> {
    let val = json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "taint_reasons": [],
        "experimental": false,
        "spec_warnings": [],
        "correspondence_provenance": {},
        "configuration": { "crate_name": crate_name },
        "scope": {
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": inst_path, "args": inst_args}],
        },
        "census": census_entries,
        "selected": [{"def_id": 1, "path": selected_path}],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": true,
            "exactType": true,
        },
    });
    Receipt::from_json(&val)
}

fn make_crate_request(crate_name: &str, root_file: &str, spec_mod: &str) -> (Request, String) {
    let req_json = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": ".",
            "crate_root": root_file,
            "crate_name": crate_name,
            "source_files": [root_file],
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": ".",
            "specification_module": spec_mod,
            "sources": [],
        },
    });
    let req = Request::from_json(&req_json).expect("valid crate request");
    let sha = req.request_sha256.clone().expect("canonical request_sha256");
    (req, sha)
}

fn demo_crate_receipt(
    req_sha: Option<&str>,
    replay: bool,
    experimental: bool,
    taints: &[&str],
    fns: &[&str],
) -> Receipt {
    let status = if taints.is_empty() { "crate_verified" } else { "tainted_crate_verified" };
    let cen: Vec<Value> =
        fns.iter().enumerate().map(|(idx, p)| census_fn(idx as u64 + 1, p, true)).collect();
    let sel: Vec<Value> = fns
        .iter()
        .enumerate()
        .map(|(idx, p)| json!({"def_id": idx as u64 + 1, "path": p}))
        .collect();
    let mut obj = json!({
        "schema_version": 3,
        "status": status,
        "taint_reasons": taints,
        "experimental": experimental,
        "spec_warnings": [],
        "correspondence_provenance": {},
        "configuration": { "crate_name": "demo" },
        "scope": { "kind": "crate" },
        "census": cen,
        "selected": sel,
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.CrateTheorem",
            "axioms": ["propext"],
            "sorryDeclarations": [],
            "replay": replay,
            "exactType": true,
        },
    });
    if let Some(sha) = req_sha {
        obj["request_sha256"] = json!(sha);
    }
    Receipt::from_json(&obj).expect("valid crate receipt")
}

fn labeled_rec(label: &str, receipt: Receipt) -> LabeledInput {
    LabeledInput { label: label.into(), input: Input::Receipt(receipt) }
}

fn labeled_req(label: &str, req: Request) -> LabeledInput {
    LabeledInput { label: label.into(), input: Input::Request(req) }
}

#[test]
fn test_compat_aliases_prefixes_and_concrete_shadowing_edges() {
    let good_fn = "unsafe extern \"C\" fn(u8, ...) -> u16";
    let base_args = ["true", "'a'", "-5", "&mut u8", "*const u8", "[u8; 4]", good_fn];
    let sel_rich = format!("demo::f::<true, 'a', -5, &mut u8, *const u8, [u8; 4], {good_fn}>");
    assert!(try_unit_match(
        "demo",
        vec![census_fn(1, "demo::f", false)],
        "demo::f",
        &base_args,
        &sel_rich
    )
    .is_ok());

    for (slot, bad) in [
        (0usize, "false"),
        (1, "'b'"),
        (2, "5"),
        (3, "&u8"),
        (4, "*mut u8"),
        (5, "[u8; 5]"),
        (6, "extern \"C\" fn(u8, ...) -> u16"),
        (6, "unsafe extern \"sysv64\" fn(u8, ...) -> u16"),
        (6, "unsafe extern \"C\" fn(u8) -> u16"),
        (6, "unsafe extern \"C\" fn(u8, u8, ...) -> u16"),
        (6, "unsafe extern \"C\" fn(u8, ...) -> u32"),
    ] {
        let mut args = base_args;
        args[slot] = bad;
        assert!(
            try_unit_match(
                "demo",
                vec![census_fn(1, "demo::f", false)],
                "demo::f",
                &args,
                &sel_rich
            )
            .is_err(),
            "slot {slot} = {bad} should fail"
        );
    }

    // Trailing defaults, stdlib/re-export aliases, prefix stripping, shadowing.
    type Extra<'a> = &'a [(&'a str, &'a str)];
    let path_cases: &[(&str, Extra<'_>, &str, &str, bool)] = &[
        ("demo", &[], "(u8, i8)", "(u8, i16)", false),
        ("demo", &[], "[u8]", "[u16]", false),
        ("demo", &[], "std::foo::Tag", "core::foo::Tag", true),
        ("demo", &[], "alloc::vec::Vec<u8, Global>", "alloc::vec::Vec<u8>", true),
        ("demo", &[], "alloc::vec::Vec<u8>", "alloc::vec::Vec<u8, MyAlloc>", false),
        ("core", &[("core::MyAlias", "TyAlias")], "crate::core::MyAlias", "u8", true),
        ("demo", &[("core::MyAlias", "TyAlias")], "core::MyAlias", "u8", false),
        ("demo", &[("sub::Alias", "TyAlias")], "Alias", "u8", true),
        ("demo", &[("sub::Alias", "TyAlias"), ("Alias", "Struct")], "Alias", "u8", false),
        ("demo", &[], "crate::m::L", "demo::m::L", true),
        ("demo", &[], "demo::m::L", "demo::m::L", true),
        ("demo", &[], "::crate::m::L", "demo::m::L", false),
        ("demo", &[], "::Foo", "Foo", false),
        ("demo", &[], "::ext::Foo", "ext::Foo", true),
        ("demo", &[], "Sub", "sub::Sub", true),
        ("demo", &[("Sub", "Struct")], "Sub", "sub::Sub", false),
        ("demo", &[], "ext::Leaf", "ext::inner::Leaf", true),
        ("demo", &[("ext::Leaf", "Struct")], "ext::Leaf", "ext::inner::Leaf", false),
    ];
    for &(krate, extra, req_arg, sel_arg, expect_ok) in path_cases {
        let fn_path = format!("{krate}::f");
        let mut cen = vec![census_fn(1, &fn_path, false)];
        cen.extend(extra.iter().map(|&(p, k)| census_item(p, k)));
        let sel = format!("{fn_path}::<{sel_arg}>");
        let res = try_unit_match(krate, cen, &fn_path, &[req_arg], &sel);
        assert_eq!(res.is_ok(), expect_ok, "{krate} {req_arg} vs {sel_arg}: {res:?}");
    }
}

#[test]
fn test_unify_impl_pattern_and_bindings_edges() {
    let cases: &[(&str, &[&str], &str, bool)] = &[
        ("<impl Pair<T, T>>::m", &["u8"], "<impl Pair<u8, u8>>::m", true),
        ("<impl Pair<T, T>>::m", &["u8"], "<impl Pair<u8, u16>>::m", false),
        ("<impl Pair<T, T>>::m", &["u8"], "<impl Pair<u16, u8>>::m", false),
        ("<impl Pair<[u8; N], [u16; N]>>::m", &["4"], "<impl Pair<[u8; 4], [u16; 4]>>::m", true),
        ("<impl Pair<[u8; N], [u16; N]>>::m", &["4"], "<impl Pair<[u8; 4], [u16; 5]>>::m", false),
        ("<impl Pair<[u8; N], [u16; N]>>::m", &["4"], "<impl Pair<[u8; 5], [u16; 4]>>::m", false),
        ("<impl Pair<[u8; 4], T>>::m", &["u16"], "<impl Pair<[u8; N], u16>>::m", false),
        ("<impl Pair<&mut T, U>>::m", &["u8", "u16"], "<impl Pair<&u8, u16>>::m", false),
        ("<impl Pair<unsafe fn(T), U>>::m", &["u8", "u16"], "<impl Pair<fn(u8), u16>>::m", false),
        ("<impl Pair<[bool], T>>::m", &["u16"], "<impl Pair<[u8], u16>>::m", false),
        ("<impl Pair<T, Unchanged>>::m", &["u8"], "<impl Pair<u8, Unchanged>>::m", true),
        ("<impl Wrap<[u8; N], T>>::m", &["u16"], "<impl Wrap<[u8; N], u16>>::m", true),
        ("<impl Wrap<[u8; N], T>>::m", &["u16"], "<impl Wrap<[u8; M], u16>>::m", false),
        ("<impl Boxed<T>>::m", &["u8"], "<impl Boxed<u8, u16>>::m", false),
        ("<impl Pair<Boxed<T, U>, T>>::m", &["u8", "u8"], "<impl Pair<Boxed<u8>, u8>>::m", true),
        ("<impl Boxed<T, Option>>::m", &["u8"], "<impl Boxed<u8, core::option::Option>>::m", true),
        ("<impl Boxed<T, U>>::m", &["u8"], "<impl Boxed<u8, u16>>::m", false),
        (
            "<impl Boxed<T, Option>>::m",
            &["u8", "Option", "u8"],
            "<impl Boxed<u8, core::option::Option>>::m",
            false,
        ),
    ];
    for &(cen_path, args, sel_path, expect_ok) in cases {
        let res =
            try_unit_match("demo", vec![census_fn(1, cen_path, false)], cen_path, args, sel_path);
        assert_eq!(res.is_ok(), expect_ok, "{cen_path} vs {sel_path} with {args:?}: {res:?}");
    }
}

#[test]
fn test_generic_arg_and_path_parse_edges() {
    let deep_ok = format!("{}(((S<>))){}", "Option<".repeat(9), ">".repeat(9));
    let deep_over = format!("{}((((S<>)))){}", "Option<".repeat(9), ">".repeat(9));
    let deep_sel = format!("demo::f::<{}S<>{}>", "Option<".repeat(9), ">".repeat(9));
    let cen_std = vec![census_fn(1, "demo::f", false)];
    assert!(try_unit_match("demo", cen_std.clone(), "demo::f", &[&deep_ok], &deep_sel).is_ok());
    assert!(try_unit_match("demo", cen_std, "demo::f", &[&deep_over], &deep_sel).is_err());

    let cases: &[(&str, &[&str], &str, bool)] = &[
        ("<impl Pair<Empty<>, T>>::m", &["u8"], "<impl Pair<Empty<>, u8>>::m", true),
        ("demo::f", &["u8"], "demo::f::<u8,>", true),
        ("demo::f", &["u8"], "demo::f::<u8", false),
        ("demo::f", &["-0"], "demo::f::<0>", true),
        ("demo::f", &["0"], "demo::f::<-0>", true),
        // `true::Foo` and `false<u8>` parse as paths, not `bool` literals.
        ("demo::f", &["true::Foo"], "demo::f::<true::Foo>", true),
        ("demo::f", &["true"], "demo::f::<true::Foo>", false),
        ("demo::f", &["false<u8>"], "demo::f::<false<u8>>", true),
        ("demo::f", &["0X1_Au8", "0B10_10i32", "0O1_7usize"], "demo::f::<26, 10, 15>", true),
        ("demo::f", &["0X1_Az32"], "demo::f::<26>", false),
        ("demo::f", &["0"], "demo::f::<{ '>', (a -> [1, 2]) }>", true),
        ("demo::f", &["0"], "demo::f::<{ (1 }>", false),
        ("<impl S>", &[], "<impl S>", false),
        ("<impl<'a> Tr<'a> for S<T>>::m", &["u8"], "<impl<'a> Tr<'a> for S<u8>>::m", true),
        ("<impl>::m", &[], "<impl>::m", false),
        ("<impl<'a>>::m", &[], "<impl<'a>>::m", false),
        ("demo::r#type", &["u8"], "demo::type::<u8>", true),
        ("demo::r#0", &["u8"], "demo::0::<u8>", false),
        ("<S<T> as Tr<u8>>::m", &["u8"], "<S<u8> as Tr<u8>>::m", true),
        ("<S<T> as a::Tr<u8>::B>::m", &["u8"], "<S<u8> as a::Tr<u8>::B>::m", false),
        ("demo::f::", &["u8"], "demo::f::<u8>", false),
        ("demo::::f", &["u8"], "demo::f::<u8>", false),
    ];
    for &(path, args, sel_p, expect_ok) in cases {
        let res = try_unit_match("demo", vec![census_fn(1, path, false)], path, args, sel_p);
        assert_eq!(res.is_ok(), expect_ok, "{path} vs {sel_p} ({args:?}): {res:?}");
    }
}

#[test]
fn test_ledger_candidate_tiebreaks_multicontract_and_audit_assumptions() {
    let fns = &["demo::closed", "demo::cond_tie", "demo::multi", "demo::inc"];
    let (req_a, sha_a) = make_crate_request("demo", "src/a.rs", "Spec.a");
    let (req_b, sha_b) = make_crate_request("demo", "src/b.rs", "Spec.b");
    let (req_c, sha_c) = make_crate_request("demo", "src/c.rs", "Spec.c");

    // Equal-tier Candidate::beats tie-breaks for uncontracted items.
    let r_c2 = demo_crate_receipt(None, true, true, &["alpha"], fns);
    let r_b = demo_crate_receipt(None, true, false, &["beta"], fns);
    let r_z = demo_crate_receipt(None, true, false, &["alpha"], fns);
    let r_a = demo_crate_receipt(None, true, false, &["alpha"], fns);
    let tie_ledger = build(
        &[
            labeled_rec("a_aa_beta", r_b),
            labeled_rec("a_two_conds", r_c2),
            labeled_rec("z_alpha.json", r_z),
            labeled_rec("a_alpha.json", r_a),
        ],
        None,
        false,
    )
    .expect("build tiebreak ledger");
    let tie_item = &tie_ledger.items["rust-path-v1::demo::cond_tie"];
    assert_eq!(tie_item.tier, Tier::ProvenConditional);
    assert_eq!(tie_item.conditions, BTreeSet::from(["taint:alpha".to_owned()]));
    assert_eq!(tie_item.evidence.as_deref(), Some("a_alpha.json"));

    // Multi-contract union of conditions and weakest_proven evidence pick.
    let rec_a = demo_crate_receipt(Some(&sha_a), true, false, &["cond_a"], fns);
    let rec_b = demo_crate_receipt(Some(&sha_b), true, true, &["cond_b"], fns);
    let rec_c = demo_crate_receipt(Some(&sha_c), true, false, &["cond_c"], fns);
    let multi_ledger = build(
        &[
            labeled_req("req_a", req_a.clone()),
            labeled_req("req_b", req_b.clone()),
            labeled_req("req_c", req_c.clone()),
            labeled_rec("rec_a", rec_a),
            labeled_rec("rec_b", rec_b),
            labeled_rec("rec_c", rec_c),
        ],
        None,
        false,
    )
    .expect("build multi-contract ledger");
    let multi_entry = &multi_ledger.items["rust-path-v1::demo::multi"];
    assert_eq!(multi_entry.tier, Tier::ProvenConditional);
    assert_eq!(
        multi_entry.conditions,
        BTreeSet::from([
            "candidate_tier_model".into(),
            "taint:cond_a".into(),
            "taint:cond_b".into(),
            "taint:cond_c".into()
        ])
    );
    assert_eq!(multi_entry.evidence.as_deref(), Some("rec_b"));

    // Incomplete multi-contract stays Deferred with incomplete reasons.
    let rec_fail_z = demo_crate_receipt(Some(&sha_a), false, false, &[], fns);
    let rec_fail_a = demo_crate_receipt(Some(&sha_b), false, false, &[], fns);
    let rec_fail_y = demo_crate_receipt(Some(&sha_c), false, false, &[], fns);
    let audited = build(
        &[
            labeled_req("req_a", req_a),
            labeled_req("req_b", req_b),
            labeled_req("req_c", req_c),
            labeled_rec("z_bad.json", rec_fail_z),
            labeled_rec("y_bad.json", rec_fail_y),
            labeled_rec("a_bad.json", rec_fail_a),
        ],
        None,
        true,
    )
    .expect("audit_assumptions build");
    assert_eq!(audited.items["rust-path-v1::demo::inc"].tier, Tier::Deferred);
    assert!(audited.items["rust-path-v1::demo::inc"].conditions.contains("no_kernel_replay"));
    assert_eq!(audited.items["rust-path-v1::demo::inc"].evidence.as_deref(), Some("a_bad.json"));

    // audit_assumptions converts ProvenConditional -> Assumed only.
    let rec_closed = demo_crate_receipt(None, true, false, &[], &["demo::closed"]);
    let rec_cond = demo_crate_receipt(None, true, true, &[], &["demo::cond"]);
    let audit_cmp = build(&[labeled_rec("c", rec_closed), labeled_rec("k", rec_cond)], None, true)
        .expect("audit cmp");
    assert_eq!(audit_cmp.items["rust-path-v1::demo::closed"].tier, Tier::ProvenClosed);
    assert_eq!(audit_cmp.items["rust-path-v1::demo::cond"].tier, Tier::Assumed);
}
