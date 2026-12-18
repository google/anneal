// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for canonical `request_sha256` computation,
//! callable trait path parsing, and Kuhn bipartite instantiation unification.

#![forbid(unsafe_code)]

use anneal_obligations::{build, Input, LabeledInput, Receipt, Request, Tier};
use serde_json::{json, Value};

fn full_request() -> Value {
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "src", "crate_root": "src/lib.rs", "crate_name": "demo",
            "crate_type": "lib", "panic": "unwind", "overflow_checks": false,
            "edition": "2024", "target": "x86_64-unknown-linux-gnu",
            "cfg": [], "env": {}, "source_files": ["src/lib.rs"], "stdlib_crate": null
        },
        "scope": {
            "kind": "selected_unit",
            "roots": ["root_fn"],
            "instantiations": [{"path": "gen_fn", "args": ["u8"]}]
        },
        "proof": {
            "source_root": "proofs", "specification": "Spec.specs", "theorem": "Proof.verify",
            "specification_module": null, "theorem_module": null, "spec_closure": null,
            "sources": [{"module": "Spec", "path": "Spec.lean", "role": "specification"}]
        }
    })
}

fn req_sha(val: &Value) -> String {
    Request::from_json(val).unwrap().request_sha256.expect("expected canonical request_sha256")
}

fn set_field(val: &mut Value, path: &[&str], leaf: Value) {
    let mut cur = val;
    for seg in &path[..path.len() - 1] {
        cur = if let Ok(idx) = seg.parse::<usize>() { &mut cur[idx] } else { &mut cur[*seg] };
    }
    cur[*path.last().unwrap()] = leaf;
}

fn check_binding(
    label: &str,
    census_path: &str,
    selected_path: &str,
    inst_path: &str,
    args: &[&str],
    ty_aliases: &[&str],
    expected_match: bool,
) {
    let mut req_val = full_request();
    let scope = json!({
        "kind": "selected_unit",
        "roots": [],
        "instantiations": [{"path": inst_path, "args": args}]
    });
    req_val["scope"] = scope.clone();
    let request = Request::from_json(&req_val).unwrap();
    let hash = request.request_sha256.clone().unwrap();
    let mut census = vec![json!({
        "def_id": 1, "path": census_path, "kind": "Fn",
        "has_body": true, "selected": false, "required": true
    })];
    for (idx, alias) in ty_aliases.iter().enumerate() {
        census.push(json!({
            "def_id": idx + 2, "path": alias, "kind": "TyAlias",
            "has_body": false, "selected": false, "required": false
        }));
    }
    let rec_val = json!({
        "schema_version": 3, "status": "selected_unit_verified", "taint_reasons": [],
        "experimental": true, "spec_warnings": [], "request_sha256": hash, "scope": scope,
        "configuration": {"crate_name": "demo"}, "correspondence_provenance": {"schema_version": 1},
        "census": census,
        "selected": [{"def_id": 1, "path": selected_path, "body_index": 0}],
        "audit": {
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem", "axioms": ["propext"],
            "sorryDeclarations": [], "replay": true, "exactType": true
        }
    });
    match (expected_match, Receipt::from_json(&rec_val)) {
        (true, Ok(receipt)) => {
            let inputs = [
                LabeledInput { label: "req.json".into(), input: Input::Request(request) },
                LabeledInput { label: "rec.json".into(), input: Input::Receipt(receipt) },
            ];
            let ledger = build(&inputs, Some("demo"), false).unwrap();
            let key = format!("rust-path-v1::{selected_path}");
            assert_eq!(
                ledger.items.get(&key).map(|e| e.tier),
                Some(Tier::ProvenConditional),
                "[{label}] expected ProvenConditional"
            );
        }
        (false, Err(err)) => {
            assert!(
                err.contains("neither a selected census function nor an instantiation"),
                "[{label}] unexpected mismatch error: {err}"
            );
        }
        (true, Err(err)) => panic!("[{label}] expected instantiation match, got Err: {err}"),
        (false, Ok(_)) => panic!("[{label}] expected mismatch, but Receipt::from_json succeeded"),
    }
}

#[test]
fn request_sha256_unknown_fields_and_type_validation() {
    let missing_proof = json!({
        "schema_version": 1, "compilation": {"crate_name": "demo"}, "scope": {"kind": "crate"}
    });
    assert_eq!(Request::from_json(&missing_proof).unwrap().request_sha256, None);

    let mut missing_comp = full_request();
    missing_comp["compilation"].as_object_mut().unwrap().remove("source_root");
    assert_eq!(Request::from_json(&missing_comp).unwrap().request_sha256, None);

    let cases: &[(&str, &[&str], Value, &str)] = &[
        ("root_unk", &["extra"], json!(1), "unknown field `extra` in request"),
        ("comp_unk", &["compilation", "extra"], json!(1), "unknown field `/compilation/extra`"),
        (
            "bad_cty",
            &["compilation", "crate_type"],
            json!("cdylib"),
            "unrecognized `/compilation/crate_type`",
        ),
        (
            "bad_panic",
            &["compilation", "panic"],
            json!("trap"),
            "unrecognized `/compilation/panic`",
        ),
        (
            "bad_ovf",
            &["compilation", "overflow_checks"],
            json!("yes"),
            "/compilation/overflow_checks must be a boolean",
        ),
        (
            "bad_env",
            &["compilation", "env"],
            json!({"K": 1}),
            "/compilation/env values must be strings",
        ),
        (
            "bad_std",
            &["compilation", "stdlib_crate"],
            json!(1),
            "/compilation/stdlib_crate must be a string",
        ),
        (
            "crate_unk",
            &["scope"],
            json!({"kind": "crate", "extra": 1}),
            "unknown field `/scope/extra` on crate request",
        ),
        ("unit_unk", &["scope", "extra"], json!(1), "unknown field `/scope/extra` in request"),
        (
            "inst_unk",
            &["scope", "instantiations", "0", "extra"],
            json!(1),
            "unknown field `/scope/instantiations/0/extra`",
        ),
        ("proof_unk", &["proof", "extra"], json!(1), "unknown field `/proof/extra`"),
        (
            "bad_smod",
            &["proof", "specification_module"],
            json!(1),
            "/proof/specification_module must be a string or null",
        ),
        (
            "bad_tmod",
            &["proof", "theorem_module"],
            json!(1),
            "/proof/theorem_module must be a string or null",
        ),
        (
            "bad_sc",
            &["proof", "spec_closure"],
            json!(1),
            "/proof/spec_closure must be a string or null",
        ),
        (
            "src_unk",
            &["proof", "sources", "0", "extra"],
            json!(1),
            "unknown field `/proof/sources/0/extra`",
        ),
        (
            "bad_role",
            &["proof", "sources", "0", "role"],
            json!("other"),
            "unrecognized `/proof/sources/0/role`",
        ),
    ];
    for (label, path, leaf, needle) in cases {
        let mut req = full_request();
        set_field(&mut req, path, leaf.clone());
        let err = Request::from_json(&req)
            .expect_err(&format!("[{label}] expected error containing {needle:?}"));
        assert!(err.contains(needle), "[{label}] missing {needle:?} in {err:?}");
    }
}

#[test]
fn request_sha256_canonical_normalization_invariants() {
    let base = full_request();
    let base_sha = req_sha(&base);

    let minimal = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": "src", "crate_root": "src/lib.rs",
            "crate_name": "demo", "source_files": ["src/lib.rs"]
        },
        "scope": {
            "kind": "selected_unit", "roots": ["root_fn"],
            "instantiations": [{"path": "gen_fn", "args": ["u8"]}]
        },
        "proof": {
            "source_root": "proofs",
            "sources": [{"module": "Spec", "path": "Spec.lean", "role": "specification"}]
        }
    });
    assert_eq!(req_sha(&minimal), base_sha);

    let mut overflow_true = base.clone();
    overflow_true["compilation"]["overflow_checks"] = json!(true);
    assert_ne!(req_sha(&overflow_true), base_sha);

    let mut with_stdlib = base.clone();
    with_stdlib["compilation"]["stdlib_crate"] = json!("core");
    assert_ne!(req_sha(&with_stdlib), base_sha);

    let mut with_closure = base.clone();
    with_closure["proof"]["spec_closure"] = json!("abcd");
    assert_ne!(req_sha(&with_closure), base_sha);

    // Empty instantiations array normalizes identically to absent field.
    let mut no_insts = base.clone();
    no_insts["scope"].as_object_mut().unwrap().remove("instantiations");
    let mut empty_insts = no_insts.clone();
    empty_insts["scope"]["instantiations"] = json!([]);
    assert_eq!(req_sha(&empty_insts), req_sha(&no_insts));

    // Instantiations are sorted and deduplicated; sources preserve order.
    let mut unsorted = base.clone();
    unsorted["scope"]["instantiations"] = json!([
        {"path": "z_fn", "args": ["u16"]},
        {"path": "a_fn", "args": ["u8"]},
        {"path": "a_fn", "args": ["u8"]}
    ]);
    let mut sorted = base.clone();
    sorted["scope"]["instantiations"] =
        json!([{"path": "a_fn", "args": ["u8"]}, {"path": "z_fn", "args": ["u16"]}]);
    assert_eq!(req_sha(&unsorted), req_sha(&sorted));

    let mut src_a = base.clone();
    src_a["proof"]["sources"] = json!([
        {"module": "Spec", "path": "Spec.lean", "role": "specification"},
        {"module": "Proof", "path": "Proof.lean", "role": "proof"}
    ]);
    let mut src_b = base.clone();
    src_b["proof"]["sources"] = json!([
        {"module": "Proof", "path": "Proof.lean", "role": "proof"},
        {"module": "Spec", "path": "Spec.lean", "role": "specification"}
    ]);
    assert_ne!(req_sha(&src_a), req_sha(&src_b));
}

#[test]
fn path_parse_and_generic_arg_normalization_edges() {
    let run = |lbl, cen, sel, args, ok| check_binding(lbl, cen, sel, cen, args, &[], ok);
    run("impl_tr", "<impl<T> Tr for S<T>>::m", "<impl Tr for S<u8>>::m", &["u8"], true);
    run("impl_inh", "<impl S<T>>::m", "<impl S<u8>>::m", &["u8"], true);
    run("qual_as", "<S<T> as ::core::ops::Tr>::m", "<S<u8> as ::core::ops::Tr>::m", &["u8"], true);
    run("raw_id", "demo::r#match_fn::<T>", "demo::match_fn::<u8>", &["u8"], true);
    let w = "<impl<T> W<T>>::m";
    run("neg_zero", w, "<impl W<-0>>::m", &["0o0"], true);
    run("oct_8", w, "<impl W<8>>::m", &["0o10"], true);
    run("neg_1", w, "<impl W<-1>>::m", &["1"], false);
    run("char_eq", w, "<impl W<'z'>>::m", &["'z'"], true);
    run("char_ne", w, "<impl W<'a'>>::m", &["'b'"], false);
    run("bool_eq", w, "<impl W<true>>::m", &["true"], true);
    run("bool_ne", w, "<impl W<true>>::m", &["false"], false);
    run("ref_mut_ok", w, "<impl W<&mut u8>>::m", &["&mut u8"], true);
    run("ref_mut", w, "<impl W<&mut u8>>::m", &["&u8"], false);
    run("ptr_mut_ok", w, "<impl W<*mut u8>>::m", &["*mut u8"], true);
    run("ptr_mut", w, "<impl W<*mut u8>>::m", &["*const u8"], false);
    run(
        "fn_ok",
        w,
        "<impl W<for<'a> unsafe extern \"C\" fn(u8, ...) -> bool>>::m",
        &["for<'b> unsafe extern \"C\" fn(u8, ...) -> bool"],
        true,
    );
    run(
        "fn_uns",
        w,
        "<impl W<unsafe extern \"C\" fn(u8, ...) -> bool>>::m",
        &["extern \"C\" fn(u8, ...) -> bool"],
        false,
    );
    run("fn_abi", w, "<impl W<extern \"C\" fn(u8)>>::m", &["fn(u8)"], false);
    run("fn_var", w, "<impl W<extern \"C\" fn(u8, ...)>>::m", &["extern \"C\" fn(u8)"], false);
}

#[test]
fn unify_impl_pattern_array_adt_and_kuhn_matching() {
    let run =
        |lbl, cen, sel, args, aliases, ok| check_binding(lbl, cen, sel, cen, args, aliases, ok);
    run(
        "arr_ok",
        "<impl<T, const N: usize> [T; N]>::m",
        "<impl [u8; 4]>::m",
        &["u8", "4"],
        &[],
        true,
    );
    run(
        "arr_conflict",
        "<impl<T, U, const N: usize> P<[T; N], [U; N]>>::m",
        "<impl P<[u8; 4], [u16; 5]>>::m",
        &["u8", "u16", "4"],
        &[],
        false,
    );
    run("arr_const_ok", "<impl<T> [T; 4]>::m", "<impl [u8; 4]>::m", &["u8"], &[], true);
    run("arr_const", "<impl<T> [T; 4]>::m", "<impl [u8; 5]>::m", &["u8"], &[], false);
    run("rep_param_ok", "<impl<T> P<T, T>>::m", "<impl P<u8, u8>>::m", &["u8"], &[], true);
    run("rep_param", "<impl<T> P<T, T>>::m", "<impl P<u8, u16>>::m", &["u8"], &[], false);
    run("adt_many", "<impl<T> H<T>>::m", "<impl H<u8, u16>>::m", &["u8"], &[], false);
    run("adt_wild", "<impl<A, B> H<A, B>>::m", "<impl H<u8>>::m", &["u8", "u16"], &[], true);
    run(
        "prelude_opt",
        "<impl<T, Option> P<T, Option>>::m",
        "<impl P<u8, core::option::Option>>::m",
        &["u8"],
        &[],
        true,
    );
    run("min_arity", "<impl<A, B> P<A, B>>::m", "<impl P<u8, u16>>::m", &["u8"], &[], false);
    run("max_arity", "<impl<A> H<A>>::m", "<impl H<u8>>::m", &["u8", "u16"], &[], false);
    run("disconn", "<impl<A, B> P<A, B>>::m", "<impl P<u8, u16>>::m", &["u8", "u32"], &[], false);
    run(
        "kuhn_aug",
        "<impl<A, B> P<A, B>>::m",
        "<impl P<u8, u16>>::m",
        &["Alias", "u8"],
        &["Alias"],
        true,
    );
}
