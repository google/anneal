// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::fmt::Debug;

use cargo_anneal::core::inspect::strict_json::{
    DEFAULT_MAX_RECEIPT_JSON_BYTES, MAX_CONFIGURABLE_RECEIPT_JSON_BYTES, MAX_JSON_DEPTH,
    MAX_RECEIPT_JSON_BYTES, ObjectCursor, StrictJsonDom, escape_json_pointer_token,
    validate_max_receipt_json_bytes,
};
use serde_json::{Value, json};

fn assert_err_contains<T: Debug>(res: Result<T, String>, needle: &str) {
    let err = res.expect_err("expected error result");
    assert!(err.contains(needle), "expected error containing {needle:?}, got: {err:?}");
}

#[test]
fn strict_json_byte_caps_depth_boundaries_and_scalar_preservation() {
    assert_eq!(MAX_RECEIPT_JSON_BYTES, DEFAULT_MAX_RECEIPT_JSON_BYTES);
    assert_eq!(DEFAULT_MAX_RECEIPT_JSON_BYTES, 64 * 1024 * 1024);
    assert_eq!(MAX_CONFIGURABLE_RECEIPT_JSON_BYTES, 1024 * 1024 * 1024);
    assert_eq!(MAX_JSON_DEPTH, 64);

    // Byte cap validation boundaries.
    assert_err_contains(validate_max_receipt_json_bytes(0), "at least 1");
    assert_eq!(validate_max_receipt_json_bytes(1).unwrap(), 1);
    let ceil = MAX_CONFIGURABLE_RECEIPT_JSON_BYTES as u64;
    assert_eq!(validate_max_receipt_json_bytes(ceil).unwrap(), MAX_CONFIGURABLE_RECEIPT_JSON_BYTES);
    assert_err_contains(validate_max_receipt_json_bytes(ceil + 1), "hard ceiling");
    assert_err_contains(validate_max_receipt_json_bytes(u64::MAX), "hard ceiling");

    // Exact byte-cap boundary on parse_with_max_bytes.
    assert_eq!(StrictJsonDom::parse_with_max_bytes(br#"{}"#, 2).unwrap(), json!({}));
    assert_err_contains(
        StrictJsonDom::parse_with_max_bytes(br#"{ }"#, 2),
        "exceeds 2-byte cap (3 bytes)",
    );
    assert_err_contains(StrictJsonDom::parse_with_max_bytes(br#"{}"#, 0), "at least 1");
    assert_err_contains(
        StrictJsonDom::parse_with_max_bytes(br#"{}"#, MAX_CONFIGURABLE_RECEIPT_JSON_BYTES + 1),
        "hard ceiling",
    );
    let over_default = vec![b' '; DEFAULT_MAX_RECEIPT_JSON_BYTES + 1];
    assert_err_contains(
        StrictJsonDom::parse(&over_default),
        &format!("{DEFAULT_MAX_RECEIPT_JSON_BYTES}-byte cap"),
    );

    // Exact depth=64 passes for arrays and objects; depth=65 fails.
    let arr_ok = format!("{}1{}", "[".repeat(MAX_JSON_DEPTH), "]".repeat(MAX_JSON_DEPTH));
    assert!(StrictJsonDom::parse(arr_ok.as_bytes()).is_ok(), "depth {MAX_JSON_DEPTH} array");

    let arr_too_deep =
        format!("{}1{}", "[".repeat(MAX_JSON_DEPTH + 1), "]".repeat(MAX_JSON_DEPTH + 1));
    assert_err_contains(
        StrictJsonDom::parse(arr_too_deep.as_bytes()),
        &format!("JSON nesting depth exceeds {MAX_JSON_DEPTH}"),
    );

    let obj_ok = format!(
        "{}{{\"leaf\":7}}{}",
        "{\"k\":".repeat(MAX_JSON_DEPTH - 1),
        "}".repeat(MAX_JSON_DEPTH - 1)
    );
    let mut cur = &StrictJsonDom::parse(obj_ok.as_bytes()).unwrap();
    for _ in 0..(MAX_JSON_DEPTH - 1) {
        cur = &cur["k"];
    }
    assert_eq!(cur["leaf"], json!(7));

    let obj_too_deep =
        format!("{}{{}}{}", "{\"k\":".repeat(MAX_JSON_DEPTH), "}".repeat(MAX_JSON_DEPTH));
    assert_err_contains(
        StrictJsonDom::parse(obj_too_deep.as_bytes()),
        &format!("JSON nesting depth exceeds {MAX_JSON_DEPTH}"),
    );

    // Whitespace padding and every JSON value variant survive StrictVisitor.
    let rich = concat!(
        " \n\t {",
        "\"t\":true,\"f\":false,\"neg\":-42,",
        "\"big\":18446744073709551615,\"flt\":3.5,",
        "\"str\":\"hi\\u0021\",\"nul\":null,",
        "\"arr\":[],\"obj\":{}",
        "} \r\n "
    );
    let parsed = StrictJsonDom::parse(rich.as_bytes()).unwrap();
    assert_eq!(parsed["t"], Value::Bool(true));
    assert_eq!(parsed["f"], Value::Bool(false));
    assert_eq!(parsed["neg"].as_i64(), Some(-42));
    assert_eq!(parsed["big"].as_u64(), Some(u64::MAX));
    assert_eq!(parsed["flt"].as_f64(), Some(3.5));
    assert_eq!(parsed["str"], Value::String("hi!".to_owned()));
    assert_eq!(parsed["nul"], Value::Null);
    assert_eq!(parsed["arr"], json!([]));
    assert_eq!(parsed["obj"], json!({}));

    assert_eq!(StrictJsonDom::parse(b"null").unwrap(), Value::Null);
    assert_eq!(StrictJsonDom::parse(b"\"abc\"").unwrap(), json!("abc"));
}

#[test]
fn strict_json_rejects_utf8_trailing_syntax_and_escaped_duplicates() {
    assert_err_contains(StrictJsonDom::parse(&[0xFF, 0xFE]), "not valid UTF-8");
    assert_err_contains(StrictJsonDom::parse(br"{} 1"), "trailing tokens after receipt JSON");
    assert_err_contains(StrictJsonDom::parse(br"{}{}"), "trailing tokens after receipt JSON");
    assert_err_contains(StrictJsonDom::parse(br#"{"a":"#), "invalid strict receipt JSON");
    assert_err_contains(StrictJsonDom::parse(b"[1, 2,]"), "invalid strict receipt JSON");
    assert_err_contains(StrictJsonDom::parse(b"NaN"), "invalid strict receipt JSON");

    // Duplicate keys at root, nested object, array element, and via escape.
    for (raw, dup_key) in [
        (r#"{"a":1,"a":2}"#, "a"),
        (r#"{"outer":{"x":1,"x":2}}"#, "x"),
        (r#"{"arr":[{"k":true,"k":false}]}"#, "k"),
        (r#"{"a":1,"\u0061":2}"#, "a"),
        (r#"{"arr":[{"k":1,"\u006b":2}]}"#, "k"),
    ] {
        assert_err_contains(
            StrictJsonDom::parse(raw.as_bytes()),
            &format!("duplicate JSON object key `{dup_key}`"),
        );
    }
}

#[test]
fn escape_json_pointer_token_and_cursor_typed_field_methods() {
    // Escaping must translate `~` -> `~0` and `/` -> `~1` in one pass.
    for (raw, escaped) in [
        ("", ""),
        ("plain_key", "plain_key"),
        ("~", "~0"),
        ("/", "~1"),
        ("~/", "~0~1"),
        ("/~", "~1~0"),
        ("a/b~c~1", "a~1b~0c~01"),
    ] {
        assert_eq!(escape_json_pointer_token(raw), escaped, "token={raw:?}");
    }

    let doc = StrictJsonDom::parse(
        br#"{
            "req_val": {"x": 1},
            "opaque": {"anything": [1, 2]},
            "s": "hello",
            "opt_s_some": "world",
            "opt_s_null": null,
            "b_true": true,
            "b_false": false,
            "u_zero": 0,
            "u_max": 18446744073709551615,
            "opt_u_some": 42,
            "opt_u_null": null,
            "arr": [1, "two"],
            "opt_arr_some": ["x"],
            "opt_arr_null": null,
            "tags": ["a", "b"],
            "empty_tags": [],
            "obj": {"inner": 9},
            "opt_obj_some": {"y": true},
            "opt_obj_null": null
        }"#,
    )
    .unwrap();
    let map = doc.as_object().unwrap();
    let mut c = ObjectCursor::root(map);
    assert_eq!(c.child_pointer("k/1~2"), "/k~11~02");

    assert_eq!(c.get("absent"), None);
    assert_eq!(c.req("req_val").unwrap(), &json!({"x": 1}));
    c.mark_visited("opaque");

    assert_eq!(c.req_str("s").unwrap(), "hello");
    assert_eq!(c.opt_str("opt_s_some").unwrap(), Some("world"));
    assert_eq!(c.opt_str("opt_s_null").unwrap(), None);
    assert_eq!(c.opt_str("opt_s_missing").unwrap(), None);

    assert!(c.req_bool("b_true").unwrap());
    assert!(!c.req_bool("b_false").unwrap());

    assert_eq!(c.req_u64("u_zero").unwrap(), 0);
    assert_eq!(c.req_u64("u_max").unwrap(), u64::MAX);
    assert_eq!(c.opt_u64("opt_u_some").unwrap(), Some(42));
    assert_eq!(c.opt_u64("opt_u_null").unwrap(), None);
    assert_eq!(c.opt_u64("opt_u_missing").unwrap(), None);

    assert_eq!(c.req_array("arr").unwrap(), &vec![json!(1), json!("two")]);
    assert_eq!(c.opt_array("opt_arr_some").unwrap().unwrap(), &vec![json!("x")]);
    assert_eq!(c.opt_array("opt_arr_null").unwrap(), None);
    assert_eq!(c.opt_array("opt_arr_missing").unwrap(), None);

    assert_eq!(c.req_str_array("tags").unwrap(), vec!["a", "b"]);
    assert!(c.req_str_array("empty_tags").unwrap().is_empty());

    assert_eq!(c.req_obj("obj").unwrap().get("inner"), Some(&json!(9)));
    assert_eq!(c.opt_obj("opt_obj_some").unwrap().unwrap().get("y"), Some(&json!(true)));
    assert_eq!(c.opt_obj("opt_obj_null").unwrap(), None);
    assert_eq!(c.opt_obj("opt_obj_missing").unwrap(), None);

    let mut unknown = Vec::new();
    c.collect_unrecognized(&mut unknown);
    assert!(unknown.is_empty(), "expected all fields visited, got {unknown:?}");
}

#[test]
fn object_cursor_nested_errors_and_collect_unrecognized() {
    let doc = StrictJsonDom::parse(
        br#"{
            "s_bad": 123,
            "b_bad": "true",
            "u_neg": -1,
            "u_flt": 1.5,
            "u_str": "1",
            "arr_bad": {},
            "tags_bad": ["ok", 7],
            "obj_bad": [],
            "extra/1": 1,
            "~extra": 2,
            "z_unknown": {"nested": 3},
            "known_null": null,
            "visited_key": "ok"
        }"#,
    )
    .unwrap();
    let map = doc.as_object().unwrap();

    // Missing required fields across every req* accessor on a nested cursor.
    let mut nested = ObjectCursor::nested("/audit", map);
    assert_eq!(nested.child_pointer("k/1~2"), "/audit/k~11~02");
    assert_err_contains(nested.req("no_such"), "missing required field `/audit/no_such`");
    assert_err_contains(nested.req_str("no_such"), "missing required field `/audit/no_such`");
    assert_err_contains(nested.req_bool("no_such"), "missing required field `/audit/no_such`");
    assert_err_contains(nested.req_u64("no_such"), "missing required field `/audit/no_such`");
    assert_err_contains(nested.req_array("no_such"), "missing required field `/audit/no_such`");
    assert_err_contains(nested.req_str_array("no_such"), "missing required field `/audit/no_such`");
    assert_err_contains(nested.req_obj("no_such"), "missing required field `/audit/no_such`");

    // Type mismatch errors quote the exact nested RFC 6901 pointer.
    assert_err_contains(nested.req_str("s_bad"), "field `/audit/s_bad` must be a string");
    assert_err_contains(nested.opt_str("s_bad"), "field `/audit/s_bad` must be a string or null");
    assert_err_contains(nested.req_bool("b_bad"), "field `/audit/b_bad` must be a boolean");
    assert_err_contains(
        nested.req_u64("u_neg"),
        "field `/audit/u_neg` must be a non-negative integer",
    );
    assert_err_contains(
        nested.req_u64("u_flt"),
        "field `/audit/u_flt` must be a non-negative integer",
    );
    assert_err_contains(
        nested.req_u64("u_str"),
        "field `/audit/u_str` must be a non-negative integer",
    );
    assert_err_contains(
        nested.opt_u64("u_neg"),
        "field `/audit/u_neg` must be a non-negative integer",
    );
    assert_err_contains(
        nested.opt_u64("u_str"),
        "field `/audit/u_str` must be a non-negative integer",
    );
    assert_err_contains(nested.req_array("arr_bad"), "field `/audit/arr_bad` must be an array");
    assert_err_contains(nested.opt_array("arr_bad"), "field `/audit/arr_bad` must be an array");
    assert_err_contains(
        nested.req_str_array("tags_bad"),
        "element `/audit/tags_bad/1` must be a string",
    );
    assert_err_contains(nested.req_obj("obj_bad"), "field `/audit/obj_bad` must be an object");
    assert_err_contains(nested.opt_obj("obj_bad"), "field `/audit/obj_bad` must be an object");

    // Element pointer on root cursor also omits any prefix.
    let mut root = ObjectCursor::root(map);
    assert_err_contains(root.req_str_array("tags_bad"), "element `/tags_bad/1` must be a string");

    // Optional null + visited keys are excluded; unvisited keys append sorted.
    assert_eq!(nested.opt_str("known_null").unwrap(), None);
    assert_eq!(nested.req_str("visited_key").unwrap(), "ok");
    let mut unknown = vec!["/prior".to_owned()];
    nested.collect_unrecognized(&mut unknown);
    assert_eq!(unknown, vec!["/prior", "/audit/extra~11", "/audit/z_unknown", "/audit/~0extra"]);
}
