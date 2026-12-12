// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use anneal_scaffold::{render, validate_module_name, Error, MAX_JSON_DEPTH, SCHEMA_VERSION};
use serde_json::{json, Value};

fn basic_block(stmt_count: usize, terminator: Value) -> Value {
    let statements: Vec<Value> = (0..stmt_count).map(|idx| json!(idx)).collect();
    json!({ "statements": statements, "terminator": terminator })
}

fn body_obj(
    identity: &str,
    is_unsafe: bool,
    arg_count: u64,
    local_tys: Vec<Value>,
    blocks: Value,
) -> Value {
    json!({
        "identity": identity,
        "is_unsafe": is_unsafe,
        "arg_count": arg_count,
        "local_tys": local_tys,
        "blocks": blocks,
    })
}

fn simple_body(identity: &str, blocks: Value) -> Value {
    body_obj(identity, false, 0, vec![json!({ "kind": "unit" })], blocks)
}

fn capture_doc(profile: u64, bodies: Vec<Value>) -> Value {
    json!({
        "schema_version": SCHEMA_VERSION,
        "program": {
            "mir_profile_version": profile,
            "bodies": bodies,
        },
    })
}

fn assert_render_err(capture_json: &str, needle: &str) {
    let Error(msg) = render(capture_json, "AutoScaffold").unwrap_err();
    assert!(msg.contains(needle), "expected `{needle}` in `{msg}`");
}

#[test]
fn json_depth_and_top_level_capture_validation() {
    // Valid JSON strings with escaped quotes, trailing backslashes, and braces.
    let deep_str_id = format!("rust-path-v1::\"{{{}\\", "{".repeat(5000));
    let ret_block = json!([basic_block(0, json!({ "kind": "ret" }))]);
    let str_doc = capture_doc(1, vec![simple_body(&deep_str_id, ret_block.clone())]).to_string();
    assert!(render(&str_doc, "AutoScaffold").is_ok());

    // Exact MAX_JSON_DEPTH (4096 = root object + 4095 nested arrays) succeeds.
    let nested_exact =
        format!("{}0{}", "[".repeat(MAX_JSON_DEPTH - 1), "]".repeat(MAX_JSON_DEPTH - 1));
    let base_body = simple_body("rust-path-v1::ok", ret_block);
    let exact_doc = format!(
        "{{\"schema_version\":{SCHEMA_VERSION},\"extra\":{nested_exact},\
         \"program\":{{\"mir_profile_version\":1,\"bodies\":[{base_body}]}}}}"
    );
    assert!(render(&exact_doc, "AutoScaffold").is_ok());

    // Depth 4097 after a string ending in `\\` must exceed MAX_JSON_DEPTH.
    let over_depth =
        format!("[\"a\\\\\",{}0{}]", "[".repeat(MAX_JSON_DEPTH), "]".repeat(MAX_JSON_DEPTH));
    assert_render_err(&over_depth, "more than 4096 deep");

    assert_render_err("", "no JSON value");
    assert_render_err("   \n ", "no JSON value");
    assert_render_err("{}{}", "more than one JSON value");
    assert_render_err("{} @", "malformed capture:");
    assert_render_err("{}", "schema_version (missing)");
    assert_render_err(
        &json!({ "schema_version": SCHEMA_VERSION - 1 }).to_string(),
        "unsupported capture schema_version",
    );
    assert_render_err(
        &json!({ "schema_version": SCHEMA_VERSION + 1 }).to_string(),
        "unsupported capture schema_version",
    );
    assert_render_err(
        &json!({ "schema_version": SCHEMA_VERSION }).to_string(),
        "capture has no `program` field",
    );
    for bad_profile in [0u64, 3u64] {
        let doc = capture_doc(bad_profile, vec![]).to_string();
        assert_render_err(&doc, "unsupported mir_profile_version");
    }
    let bad_bodies = json!({
        "schema_version": SCHEMA_VERSION,
        "program": { "mir_profile_version": 1, "bodies": {} },
    });
    assert_render_err(&bad_bodies.to_string(), "program.bodies is not an array");
    assert_render_err(&capture_doc(1, vec![]).to_string(), "program.bodies is empty");

    // Module name checks including dot-separated components and reserved roots.
    assert!(validate_module_name("AutoScaffold.Sub_1").is_ok());
    for invalid in ["", "lower", "Bad.", "Bad.1x", "Bad-Name"] {
        assert!(validate_module_name(invalid).is_err(), "accepted `{invalid}`");
    }
    for reserved in ["Captured", "Trusted.MirAst", "Expected.Claim", "Lake"] {
        let msg = validate_module_name(reserved).unwrap_err().0;
        assert!(msg.contains("reserved Lean module name"), "unexpected `{msg}`");
    }
}

#[test]
fn slug_derivation_collision_disambiguation_and_ordering() {
    let ret_block = json!([basic_block(0, json!({ "kind": "ret" }))]);
    let dup_doc = capture_doc(
        1,
        vec![
            simple_body("rust-path-v1::same", ret_block.clone()),
            simple_body("rust-path-v1::same", ret_block.clone()),
        ],
    );
    assert_render_err(&dup_doc.to_string(), "duplicate body identity `rust-path-v1::same`");

    // `a::b` and `a_b` collide at `b_a_b`; `b_a_b_1` is taken by `a_b_1`,
    // so they receive `_2` and `_3` in ASCII identity order (`:` < `_`).
    let forward = [
        simple_body("rust-path-v1::a::b", ret_block.clone()),
        simple_body("rust-path-v1::a_b", ret_block.clone()),
        simple_body("rust-path-v1::a_b_1", ret_block.clone()),
        simple_body("rust-path-v1::---", ret_block.clone()),
        simple_body("custom::fn", ret_block),
    ];
    let out_fwd = render(&capture_doc(2, forward.to_vec()).to_string(), "AutoScaffold").unwrap();
    let mut reversed = forward;
    reversed.reverse();
    let out_rev = render(&capture_doc(2, reversed.to_vec()).to_string(), "AutoScaffold").unwrap();

    // Emitted namespace declarations appear sorted by slug in both runs.
    let sorted_ns = [
        "namespace b_a_b_1",
        "namespace b_a_b_2",
        "namespace b_a_b_3",
        "namespace b_body",
        "namespace b_custom_fn",
    ];
    let (mut prev_fwd, mut prev_rev) = (0usize, 0usize);
    for marker in sorted_ns {
        let pos_fwd = out_fwd.find(marker).expect(marker);
        let pos_rev = out_rev.find(marker).expect(marker);
        assert!(pos_fwd > prev_fwd && pos_rev > prev_rev, "{marker} out of sorted order");
        (prev_fwd, prev_rev) = (pos_fwd, pos_rev);
    }

    // Verify collision identity->slug assignments stay invariant on reversal.
    for (slug, fwd_id, rev_id) in [("b_a_b_2", 0, 4), ("b_a_b_3", 1, 3), ("b_a_b_1", 2, 2)] {
        let prefix = format!(
            "namespace {slug}\n\n/-- The `DefId` of this body in `Captured.program`. -/\n\
             abbrev defId : DefId :="
        );
        assert!(out_fwd.contains(&format!("{prefix} {fwd_id}")), "fwd {slug}");
        assert!(out_rev.contains(&format!("{prefix} {rev_id}")), "rev {slug}");
    }

    // `bodiesVerified`'s `hAll` tuple lists hypotheses in original index order.
    let tuple_str = |hyps: &[&str]| {
        format!(
            "0 Captured.program.bodies := \u{27e8}\n    {},\n    True.intro\u{27e9}",
            hyps.join(",\n    ")
        )
    };
    let fwd_hyps = ["h_a_b_2", "h_a_b_3", "h_a_b_1", "h_body", "h_custom_fn"];
    let rev_hyps = ["h_custom_fn", "h_body", "h_a_b_1", "h_a_b_3", "h_a_b_2"];
    assert!(out_fwd.contains(&tuple_str(&fwd_hyps)), "missing fwd hAll");
    assert!(out_rev.contains(&tuple_str(&rev_hyps)), "missing rev hAll");
}

#[test]
fn terminator_edges_validation_and_acyclic_fuel_dfs() {
    // Exercise all 11 terminators (4 statements + 11 terminators = 15 fuel).
    let all_terms = json!([
        basic_block(1, json!({ "kind": "goto", "block": 1 })),
        basic_block(
            0,
            json!({ "kind": "switch_int", "otherwise": 2, "targets": [[0, 3], [1, 4]] })
        ),
        basic_block(0, json!({ "kind": "assert", "target": 5 })),
        basic_block(0, json!({ "kind": "core_call", "target": 5 })),
        basic_block(0, json!({ "kind": "call", "target": 5 })),
        basic_block(0, json!({ "kind": "sysroot_call", "target": 6 })),
        basic_block(0, json!({ "kind": "call_ne", "target": 7 })),
        basic_block(0, json!({ "kind": "drop", "target": 8 })),
        basic_block(0, json!({ "kind": "ret" })),
        basic_block(2, json!({ "kind": "unreachable" })),
        basic_block(1, json!({ "kind": "unsupported" })),
    ]);
    // 3 statements + 5 terminators = 8 fuel.
    let null_calls = json!([
        basic_block(
            0,
            json!({ "kind": "switch_int", "otherwise": 1, "targets": [[0, 2], [1, 3], [2, 4]] })
        ),
        basic_block(1, json!({ "kind": "core_call", "target": Value::Null })),
        basic_block(0, json!({ "kind": "call", "target": Value::Null })),
        basic_block(0, json!({ "kind": "sysroot_call", "target": Value::Null })),
        basic_block(2, json!({ "kind": "call_ne", "target": Value::Null })),
    ]);
    // Diamond DAG (0 -> {1, 2} -> 3) checks black (color == 2) node revisit.
    let diamond = json!([
        basic_block(1, json!({ "kind": "switch_int", "otherwise": 2, "targets": [[0, 1]] })),
        basic_block(2, json!({ "kind": "goto", "block": 3 })),
        basic_block(0, json!({ "kind": "goto", "block": 3 })),
        basic_block(1, json!({ "kind": "ret" })),
    ]);
    let self_loop = json!([basic_block(0, json!({ "kind": "goto", "block": 0 }))]);
    let two_cycle = json!([
        basic_block(0, json!({ "kind": "goto", "block": 1 })),
        basic_block(0, json!({ "kind": "goto", "block": 0 })),
    ]);
    let disconnected_cycle = json!([
        basic_block(0, json!({ "kind": "goto", "block": 1 })),
        basic_block(0, json!({ "kind": "ret" })),
        basic_block(0, json!({ "kind": "goto", "block": 2 })),
    ]);

    let doc = capture_doc(
        1,
        vec![
            simple_body("rust-path-v1::all_terms", all_terms),
            simple_body("rust-path-v1::null_calls", null_calls),
            simple_body("rust-path-v1::diamond", diamond),
            simple_body("rust-path-v1::self_loop", self_loop),
            simple_body("rust-path-v1::two_cycle", two_cycle),
            simple_body("rust-path-v1::disconnected_cycle", disconnected_cycle),
        ],
    );
    let rendered = render(&doc.to_string(), "AutoScaffold").unwrap();
    let ns_slice = |ns: &str| {
        rendered
            .split(&format!("namespace {ns}"))
            .nth(1)
            .unwrap()
            .split(&format!("end {ns}"))
            .next()
            .unwrap()
    };
    assert!(ns_slice("b_all_terms").contains("abbrev fuel : Nat := 15"));
    assert!(ns_slice("b_null_calls").contains("abbrev fuel : Nat := 8"));
    assert!(ns_slice("b_diamond").contains("abbrev fuel : Nat := 8"));
    for cyclic in ["b_self_loop", "b_two_cycle", "b_disconnected_cycle"] {
        assert!(!ns_slice(cyclic).contains("abbrev fuel"), "{cyclic} unexpectedly got fuel");
    }

    // Fail-closed terminator and block graph errors.
    let bad_terms = [
        (json!({ "kind": "call" }), "call has a missing or malformed `target`"),
        (json!({ "kind": "core_call" }), "core_call has a missing or malformed `target`"),
        (
            json!({ "kind": "sysroot_call", "target": "0" }),
            "sysroot_call has a missing or malformed `target`",
        ),
        (
            json!({ "kind": "call_ne", "target": false }),
            "call_ne has a missing or malformed `target`",
        ),
        (json!({ "kind": "goto" }), "goto has a missing or malformed `block`"),
        (
            json!({ "kind": "drop", "target": Value::Null }),
            "drop has a missing or malformed `target`",
        ),
        (json!({ "kind": "assert", "target": -1 }), "assert has a missing or malformed `target`"),
        (
            json!({ "kind": "switch_int", "otherwise": 0, "targets": [[0]] }),
            "switch_int has a missing or malformed `targets`",
        ),
        (json!({ "kind": "bogus" }), "unknown terminator kind `bogus`"),
        (json!({}), "terminator has no kind"),
        (json!({ "kind": "goto", "block": 1 }), "block 0 targets missing block 1"),
    ];
    for (term, needle) in bad_terms {
        let blocks = json!([basic_block(0, term)]);
        assert_render_err(
            &capture_doc(1, vec![simple_body("rust-path-v1::bad", blocks)]).to_string(),
            needle,
        );
    }
    let bad_shape = [
        (json!([{ "terminator": { "kind": "ret" } }]), "block 0 has no statements array"),
        (json!([{ "statements": [] }]), "block 0 has no terminator"),
    ];
    for (blocks, needle) in bad_shape {
        assert_render_err(
            &capture_doc(1, vec![simple_body("rust-path-v1::bad", blocks)]).to_string(),
            needle,
        );
    }
}

#[test]
fn profile_versions_and_body_info_validation_edges() {
    let unit = json!({ "kind": "unit" });
    let bool_ty = json!({ "kind": "bool" });
    let i32_ty = json!({ "kind": "int", "width": "i32", "signed": true });
    let char_ty = json!({ "kind": "char" });
    let ret_block = json!([basic_block(0, json!({ "kind": "ret" }))]);

    let body_unsafe = body_obj(
        "rust-path-v1::fn_a",
        true,
        2,
        vec![unit.clone(), bool_ty.clone(), i32_ty, char_ty],
        ret_block.clone(),
    );
    let body_safe = body_obj(
        "rust-path-v1::fn_b",
        false,
        1,
        vec![unit.clone(), bool_ty.clone()],
        ret_block.clone(),
    );

    let v1_out =
        render(&capture_doc(1, vec![body_unsafe.clone(), body_safe.clone()]).to_string(), "V1Mod")
            .unwrap();
    let v2_out =
        render(&capture_doc(2, vec![body_unsafe, body_safe]).to_string(), "V2Mod").unwrap();

    for expected in [
        "theorem admitted : BodyStaticAdmitted Captured.program body = true := rfl",
        "theorem bodiesVerified {specs : Specs}",
        "BodyVerified Captured.program b_fn_a.defId b_fn_a.body",
        "theorem isUnsafe_eq : body.isUnsafe = true := rfl",
        "theorem isUnsafe_eq : body.isUnsafe = false := rfl",
        "[MirTy.bool, (MirTy.int IntWidth.i32 true)]",
        "abbrev defId : DefId := 0",
        "abbrev defId : DefId := 1",
        "Trusted.MirAst.stringAppend",
    ] {
        assert!(v1_out.contains(expected), "v1 missing `{expected}`");
    }
    for expected in [
        "theorem admitted : BodyStaticAdmittedV2 Captured.program body = true := rfl",
        "theorem bodiesVerified {specs : SpecsV2}",
        "BodyVerifiedV2 Captured.program b_fn_a.defId b_fn_a.body",
    ] {
        assert!(v2_out.contains(expected), "v2 missing `{expected}`");
    }
    assert!(!v2_out.contains("BodyStaticAdmitted Captured.program"));
    assert!(!v1_out.contains("BodyStaticAdmittedV2"));

    // Exact boundary: 1 arg with 1 local fails; 1 arg with 2 locals succeeds.
    let one_local = body_obj("rust-path-v1::few", false, 1, vec![unit.clone()], ret_block.clone());
    assert_render_err(&capture_doc(1, vec![one_local]).to_string(), "fewer locals than arguments");

    let mut missing_id = simple_body("rust-path-v1::x", ret_block.clone());
    missing_id.as_object_mut().unwrap().remove("identity");
    assert_render_err(&capture_doc(1, vec![missing_id]).to_string(), "has no `identity`");

    let field_mutations = [
        ("identity", json!(123), "identity is not a string"),
        ("is_unsafe", json!(1), "is_unsafe is not a boolean"),
        ("arg_count", json!(-1), "arg_count is not a count"),
        ("arg_count", json!("1"), "arg_count is not a count"),
        ("local_tys", json!({}), "local_tys is not an array"),
        ("blocks", json!({}), "blocks is not an array"),
    ];
    for (field_name, bad_value, needle) in field_mutations {
        let mut bad_body = simple_body("rust-path-v1::x", ret_block.clone());
        bad_body.as_object_mut().unwrap().insert(field_name.to_owned(), bad_value);
        assert_render_err(&capture_doc(1, vec![bad_body]).to_string(), needle);
    }
}
