// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `PROFILE_V2`, `acyclic_fuel`, terminator edges, and
//! top-level / `body_info` validation in `anneal_scaffold::render`.

#![forbid(unsafe_code)]

use anneal_scaffold::{render, SCHEMA_VERSION};
use serde_json::{json, Value};

fn body_with(
    identity: &str,
    is_unsafe: bool,
    arg_count: usize,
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

fn simple_body(identity: &str, is_unsafe: bool, blocks: Value) -> Value {
    body_with(identity, is_unsafe, 0, vec![json!({ "kind": "unit" })], blocks)
}

fn capture_v(version: u64, bodies: Vec<Value>) -> String {
    json!({
        "schema_version": SCHEMA_VERSION,
        "program": { "mir_profile_version": version, "bodies": bodies },
    })
    .to_string()
}

fn ret_blocks() -> Value {
    json!([{ "statements": [], "terminator": { "kind": "ret" } }])
}

fn render_ok(capture: &str) -> String {
    render(capture, "AutoScaffold").unwrap_or_else(|e| panic!("unexpected error: {e}"))
}

fn render_err(capture: &str) -> String {
    render(capture, "AutoScaffold").unwrap_err().0
}

fn block(stmts: usize, terminator: Value) -> Value {
    json!({ "statements": vec![json!({}); stmts], "terminator": terminator })
}

#[test]
fn profile_v2_emits_v2_names_and_is_unsafe_flag() {
    let u_body = body_with(
        "rust-path-v1::unsafe_fn",
        true,
        1,
        vec![json!({ "kind": "unit" }), json!({ "kind": "bool" })],
        ret_blocks(),
    );
    let s_body = simple_body("rust-path-v1::safe_fn", false, ret_blocks());
    let rendered = render_ok(&capture_v(2, vec![u_body, s_body]));

    assert!(rendered.contains("BodyStaticAdmittedV2 Captured.program body = true := rfl"));
    assert!(rendered.contains("theorem bodiesVerified {specs : SpecsV2}"));
    assert!(rendered.contains(
        "(h_safe_fn :\n      BodyVerifiedV2 Captured.program b_safe_fn.defId b_safe_fn.body"
    ));
    assert!(rendered.contains(
        "(h_unsafe_fn :\n      BodyVerifiedV2 Captured.program b_unsafe_fn.defId b_unsafe_fn.body"
    ));
    assert!(rendered.contains("(fun defId body => BodyVerifiedV2 Captured.program defId body"));
    assert!(rendered
        .contains("BodyVerifiedV2 Captured.program defId body (specs.safety body.identity) := by"));

    // V1 names must not leak into V2 output.
    assert!(!rendered.contains("BodyStaticAdmitted "));
    assert!(!rendered.contains("{specs : Specs}"));
    assert!(!rendered.contains("BodyVerified "));

    let (_, safe_sec) = rendered.split_once("namespace b_safe_fn").unwrap();
    let (safe_sec, _) = safe_sec.split_once("end b_safe_fn").unwrap();
    assert!(safe_sec.contains("theorem isUnsafe_eq : body.isUnsafe = false := rfl"));

    let (_, unsafe_sec) = rendered.split_once("namespace b_unsafe_fn").unwrap();
    let (unsafe_sec, _) = unsafe_sec.split_once("end b_unsafe_fn").unwrap();
    assert!(unsafe_sec.contains("theorem isUnsafe_eq : body.isUnsafe = true := rfl"));

    for bad in [json!(0), json!(3), json!("2"), json!(null)] {
        let raw = json!({
            "schema_version": SCHEMA_VERSION,
            "program": { "mir_profile_version": bad, "bodies": [] },
        })
        .to_string();
        assert!(render_err(&raw).contains("unsupported mir_profile_version"), "{bad}");
    }
}

#[test]
fn fuel_diamond_dag_revisit_vs_cycles_and_terminators() {
    // Multi-block diamond DAG: block 3 is reached via 1 and 2 (`color == 2`).
    let diamond = json!([
        block(1, json!({ "kind": "switch_int", "targets": [["0", 1]], "otherwise": 2 })),
        block(2, json!({ "kind": "goto", "block": 3 })),
        block(3, json!({ "kind": "goto", "block": 3 })),
        block(1, json!({ "kind": "ret" })),
    ]);
    let out = render_ok(&capture_v(2, vec![simple_body("rust-path-v1::diamond", false, diamond)]));
    assert!(out.contains("abbrev fuel : Nat := 11"), "{out}");

    // Acyclic terminators: drop, assert, unreachable, unsupported, calls.
    let ret = || block(0, json!({ "kind": "ret" }));
    let acyclic_cases: &[(&str, Value, usize)] = &[
        ("drop", json!([block(2, json!({ "kind": "drop", "target": 1 })), ret()]), 4),
        ("assert", json!([block(1, json!({ "kind": "assert", "target": 1 })), ret()]), 3),
        ("unreachable", json!([block(1, json!({ "kind": "unreachable" }))]), 2),
        ("unsupported", json!([block(2, json!({ "kind": "unsupported" }))]), 3),
        ("call_ne_null", json!([block(1, json!({ "kind": "call_ne", "target": null }))]), 2),
        ("call_ne_some", json!([block(0, json!({ "kind": "call_ne", "target": 1 })), ret()]), 2),
        ("call_via_null", json!([block(0, json!({ "kind": "call_via", "target": null }))]), 1),
        ("call_via_some", json!([block(2, json!({ "kind": "call_via", "target": 1 })), ret()]), 4),
    ];
    for (name, blocks, expected_fuel) in acyclic_cases {
        let cap = capture_v(
            2,
            vec![simple_body(&format!("rust-path-v1::{name}"), false, blocks.clone())],
        );
        let rendered = render_ok(&cap);
        assert!(
            rendered.contains(&format!("abbrev fuel : Nat := {expected_fuel}")),
            "{name}: {rendered}"
        );
    }

    // Cyclic graphs (`color == 1`) omit `abbrev fuel`, including dead loops.
    let cycles: &[(&str, Value)] = &[
        ("self_loop", json!([block(2, json!({ "kind": "goto", "block": 0 }))])),
        (
            "two_cycle",
            json!([
                block(1, json!({ "kind": "goto", "block": 1 })),
                block(1, json!({ "kind": "goto", "block": 0 })),
            ]),
        ),
        (
            "disconnected_loop",
            json!([
                block(0, json!({ "kind": "ret" })),
                block(0, json!({ "kind": "goto", "block": 1 })),
            ]),
        ),
    ];
    for (name, blocks) in cycles {
        let cap = capture_v(
            2,
            vec![simple_body(&format!("rust-path-v1::{name}"), false, blocks.clone())],
        );
        let rendered = render_ok(&cap);
        assert!(!rendered.contains("abbrev fuel"), "{name}: {rendered}");
    }
}

#[test]
fn malformed_drop_switch_int_and_optional_call_terminators_fail() {
    let check_blocks = |blocks: Value, needle: &str, label: &str| {
        let cap = capture_v(2, vec![simple_body("rust-path-v1::bad", false, blocks)]);
        let err = render_err(&cap);
        assert!(err.contains(needle), "{label}: expected `{needle}` in `{err}`");
    };

    // Malformed `drop`.
    for (label, term) in [
        ("drop_missing", json!({ "kind": "drop" })),
        ("drop_str", json!({ "kind": "drop", "target": "0" })),
        ("drop_neg", json!({ "kind": "drop", "target": -1 })),
        ("drop_null", json!({ "kind": "drop", "target": null })),
        ("drop_bool", json!({ "kind": "drop", "target": true })),
    ] {
        check_blocks(json!([block(0, term)]), "drop has a missing or malformed `target`", label);
    }
    check_blocks(
        json!([block(0, json!({ "kind": "drop", "target": 1 }))]),
        "block 0 targets missing block 1",
        "drop_dangling",
    );

    // Malformed `switch_int`.
    for (label, term) in [
        ("sw_no_other", json!({ "kind": "switch_int", "targets": [] })),
        ("sw_str_other", json!({ "kind": "switch_int", "targets": [], "otherwise": "0" })),
        ("sw_neg_other", json!({ "kind": "switch_int", "targets": [], "otherwise": -1 })),
        ("sw_null_other", json!({ "kind": "switch_int", "targets": [], "otherwise": null })),
    ] {
        check_blocks(
            json!([block(0, term)]),
            "switch_int has a missing or malformed `otherwise`",
            label,
        );
    }
    for (label, term) in [
        ("sw_no_targets", json!({ "kind": "switch_int", "otherwise": 0 })),
        ("sw_obj_targets", json!({ "kind": "switch_int", "otherwise": 0, "targets": {} })),
        ("sw_non_arr_pair", json!({ "kind": "switch_int", "otherwise": 0, "targets": [1] })),
        ("sw_short_pair", json!({ "kind": "switch_int", "otherwise": 0, "targets": [["0"]] })),
        ("sw_str_blk", json!({ "kind": "switch_int", "otherwise": 0, "targets": [["0", "0"]] })),
        ("sw_neg_blk", json!({ "kind": "switch_int", "otherwise": 0, "targets": [["0", -1]] })),
    ] {
        check_blocks(
            json!([block(0, term)]),
            "switch_int has a missing or malformed `targets`",
            label,
        );
    }
    check_blocks(
        json!([block(0, json!({ "kind": "switch_int", "targets": [["0", 5]], "otherwise": 0 }))]),
        "block 0 targets missing block 5",
        "sw_dangling_target",
    );
    check_blocks(
        json!([block(0, json!({ "kind": "switch_int", "targets": [["0", 0]], "otherwise": 5 }))]),
        "block 0 targets missing block 5",
        "sw_dangling_otherwise",
    );

    // Malformed `call_ne` and `call_via` (`OptionalBlock`).
    for kind in ["call_ne", "call_via"] {
        let msg = format!("{kind} has a missing or malformed `target`");
        check_blocks(json!([block(0, json!({ "kind": kind }))]), &msg, kind);
        for bad in [json!("1"), json!(-1), json!(true), json!({})] {
            check_blocks(
                json!([block(0, json!({ "kind": kind, "target": bad }))]),
                &msg,
                &format!("{kind}_{bad}"),
            );
        }
        check_blocks(
            json!([block(0, json!({ "kind": kind, "target": 9 }))]),
            "block 0 targets missing block 9",
            &format!("{kind}_dangling"),
        );
    }

    // Dangling `assert` and malformed block fields.
    check_blocks(
        json!([block(0, json!({ "kind": "assert", "target": 2 }))]),
        "block 0 targets missing block 2",
        "assert_dangling",
    );
    check_blocks(
        json!([{ "statements": "bad", "terminator": { "kind": "ret" } }]),
        "block 0 has no statements array",
        "bad_stmts",
    );
    check_blocks(json!([{ "statements": [] }]), "block 0 has no terminator", "no_term");
    check_blocks(
        json!([{ "statements": [], "terminator": {} }]),
        "block 0: terminator has no kind",
        "no_kind",
    );
}

#[test]
fn top_level_and_body_info_validation_rejects_malformed_fields() {
    let cases: &[(&str, Value, &str)] = &[
        (
            "missing_program",
            json!({ "schema_version": SCHEMA_VERSION }),
            "capture has no `program` field",
        ),
        (
            "missing_profile_version",
            json!({ "schema_version": SCHEMA_VERSION, "program": { "bodies": [] } }),
            "program has no `mir_profile_version` field",
        ),
        (
            "missing_bodies",
            json!({ "schema_version": SCHEMA_VERSION, "program": { "mir_profile_version": 2 } }),
            "program has no `bodies` field",
        ),
        (
            "non_array_bodies",
            json!({
                "schema_version": SCHEMA_VERSION,
                "program": { "mir_profile_version": 2, "bodies": {} },
            }),
            "program.bodies is not an array",
        ),
    ];
    for (label, doc, needle) in cases {
        let err = render_err(&doc.to_string());
        assert!(err.contains(needle), "{label}: expected `{needle}` in `{err}`");
    }

    let base = simple_body("rust-path-v1::a", false, ret_blocks());
    let check_body =
        |mutate: &dyn Fn(&mut serde_json::Map<String, Value>), needle: &str, tag: &str| {
            let mut obj = base.as_object().unwrap().clone();
            mutate(&mut obj);
            let err = render_err(&capture_v(2, vec![Value::Object(obj)]));
            assert!(err.contains(needle), "{tag}: expected `{needle}` in `{err}`");
        };

    for field in ["identity", "is_unsafe", "arg_count", "local_tys", "blocks"] {
        check_body(
            &|obj| {
                obj.remove(field);
            },
            &format!("program.bodies[0] has no `{field}` field"),
            &format!("missing_{field}"),
        );
    }

    let bad_fields: &[(&str, Value, &str)] = &[
        ("identity", json!(123), "program.bodies[0].identity is not a string"),
        ("is_unsafe", json!("true"), "program.bodies[0].is_unsafe is not a boolean"),
        ("arg_count", json!(-1), "program.bodies[0].arg_count is not a count"),
        ("arg_count", json!("0"), "program.bodies[0].arg_count is not a count"),
        ("arg_count", json!(true), "program.bodies[0].arg_count is not a count"),
        ("local_tys", json!({}), "program.bodies[0].local_tys is not an array"),
        ("blocks", json!({}), "program.bodies[0].blocks is not an array"),
    ];
    for (field, val, needle) in bad_fields {
        check_body(
            &|obj| {
                obj.insert((*field).to_owned(), val.clone());
            },
            needle,
            &format!("bad_{field}_{val}"),
        );
    }

    let unit = json!({ "kind": "unit" });
    let bool_ty = json!({ "kind": "bool" });
    for (label, arg_count, locals) in [
        ("zero_zero", 0, vec![]),
        ("eq_two", 2, vec![unit.clone(), bool_ty]),
        ("lt_two", 2, vec![unit]),
    ] {
        let err = render_err(&capture_v(
            2,
            vec![body_with("rust-path-v1::a", false, arg_count, locals, ret_blocks())],
        ));
        assert!(
            err.contains("program.bodies[0] has fewer locals than arguments"),
            "{label}: {err}"
        );
    }
}
