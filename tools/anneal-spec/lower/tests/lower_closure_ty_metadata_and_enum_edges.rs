// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for capture-closure MIR types, `ty_contains_raw_ptr`,
//! V2 `FakePtrMetadata` scanning, `render_spec_closure_golden`, and `diag`.

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    closure::{
        parse_capture_json, render_spec_closure_golden, CapturedBodySummary, ClosureDecl,
        ClosureEntry,
    },
    diag::{Diagnostic, SourceMap, SrcSpan},
};
use proc_macro2::{TokenStream, TokenTree};
use serde_json::{json, Value};

fn raw_ptr_ty(mutability: &str, pointee: Value) -> Value {
    json!({ "kind": "raw_ptr", "mutability": mutability, "pointee": pointee })
}

fn int_ty(width: &str, signed: bool) -> Value {
    json!({ "kind": "int", "width": width, "signed": signed })
}

fn ref_ty(mutability: &str, pointee: Value) -> Value {
    json!({ "kind": "ref", "mutability": mutability, "pointee": pointee })
}

fn unproj_place(local: u64) -> Value {
    json!({ "local": local, "projection": [] })
}

fn deref_place(local: u64) -> Value {
    json!({ "local": local, "projection": [{ "kind": "deref" }] })
}

fn assign_stmt(local: u64, value: Value) -> Value {
    json!({ "kind": "assign", "local": local, "value": value })
}

fn copy_op(local: u64) -> Value {
    json!({ "kind": "copy", "local": local })
}

fn ptr_meta_unary(op: Value) -> Value {
    json!({ "kind": "unary", "op": "ptr_metadata", "operand": op })
}

fn parse_one(body: Value) -> Result<CapturedBodySummary, String> {
    let doc = json!({ "scope": "unit", "mir_profile_version": 2, "bodies": [body] });
    parse_capture_json(&doc.to_string()).map(|mut prog| prog.bodies.remove(0))
}

fn has_raw_ptr_with_local(ty: Value) -> bool {
    let unit_t = json!({ "kind": "unit" });
    let body = json!({
        "identity": "crate::raw_probe",
        "is_unsafe": false,
        "arg_count": 0,
        "local_tys": [unit_t, ty]
    });
    parse_one(body).unwrap().has_raw_ptr_local
}

fn meta_body(args: u64, src: &Value, dst: &Value, stmts: Vec<Value>, term: &Value) -> bool {
    let body = json!({
        "identity": "crate::meta_fn",
        "is_unsafe": false,
        "arg_count": args,
        "local_tys": [{ "kind": "unit" }, src, dst, int_ty("i32", false)],
        "blocks": [{ "statements": stmts, "terminator": term }]
    });
    parse_one(body).unwrap().has_raw_ptr_local
}

fn valid_meta_stmts(src_local: u64, dst_local: u64) -> Vec<Value> {
    let fake = json!({ "kind": "fake_address_of", "place": deref_place(src_local) });
    vec![assign_stmt(dst_local, fake), assign_stmt(0, ptr_meta_unary(copy_op(dst_local)))]
}

fn capture_ret_ty(ret_ty: Value) -> Result<String, String> {
    let body = json!({
        "identity": "crate::ty_probe",
        "is_unsafe": false,
        "arg_count": 0,
        "local_tys": [ret_ty]
    });
    parse_one(body).and_then(|b| b.signature.map(|s| s.ret_lean))
}

#[test]
fn ty_contains_raw_ptr_and_capture_ty_variants() {
    let u32_t = int_ty("i32", false);
    let ptr_u32 = raw_ptr_ty("shared", u32_t.clone());

    // Positive recursive propagation through compound MIR types.
    let positive_tys = [
        ptr_u32.clone(),
        json!({ "kind": "range_to", "elem": ptr_u32 }),
        json!({ "kind": "range_from", "elem": ptr_u32 }),
        json!({ "kind": "range", "elem": ptr_u32 }),
        json!({ "kind": "tuple", "fields": [u32_t, ptr_u32] }),
        json!({
            "kind": "struct",
            "layout": { "id": 1, "size": 8, "align_log2": 3, "field_offsets": [0] },
            "fields": [ptr_u32]
        }),
        json!({ "kind": "box", "pointee": ptr_u32 }),
        json!({ "kind": "rec_adt", "id": 9, "defn": ptr_u32 }),
    ];
    for ty in positive_tys {
        assert!(has_raw_ptr_with_local(ty.clone()), "expected true for {ty}");
    }

    // Negative boundary MIR types return `false` for `ty_contains_raw_ptr`.
    let negative_tys = [
        ref_ty("imm", ptr_u32.clone()),
        ref_ty("not", ptr_u32.clone()),
        json!({ "kind": "slice", "elem": ptr_u32 }),
        json!({ "kind": "rec_self", "id": 9 }),
        json!({ "kind": "ordering" }),
        json!({ "kind": "overflow_pair", "width": "i8", "signed": true }),
        json!({
            "kind": "enum", "id": 2, "discr_width": "i8", "discr_signed": false,
            "tag_repr": { "kind": "zero_sized" }, "discriminants": [0]
        }),
    ];
    for ty in negative_tys {
        assert!(!has_raw_ptr_with_local(ty.clone()), "expected false for {ty}");
    }

    // Exact Lean rendering across widths, enums, overflow_pair, box, range.
    let width_cases =
        [("i8", ".i8"), ("i16", ".i16"), ("i64", ".i64"), ("i128", ".i128"), ("isize", ".isize")];
    for (width, lean_w) in width_cases {
        assert_eq!(capture_ret_ty(int_ty(width, true)).unwrap(), format!(".int {lean_w} true"));
    }
    let enum_t = json!({
        "kind": "enum", "id": 4, "discr_width": "i16", "discr_signed": true,
        "tag_repr": { "kind": "scalar", "width": "i8", "signed": false },
        "discriminants": [0, "123456789012345678901234"]
    });
    let expected_enum = ".enum { id := 4, discrWidth := .i16, discrSigned := true, \
        tagRepr := .scalar .i8 false, discriminants := [0, 123456789012345678901234] }";
    let ovf_t = json!({ "kind": "overflow_pair", "width": "i64", "signed": false });
    let rec_t = json!({ "kind": "rec_adt", "id": 7, "defn": { "kind": "rec_self", "id": 7 } });
    let scalar_cases = [
        (json!({ "kind": "char" }), ".char"),
        (json!({ "kind": "never" }), ".never"),
        (json!({ "kind": "ordering" }), ".ordering"),
        (ovf_t, ".tuple [.int .i64 false, .bool]"),
        (enum_t, expected_enum),
        (json!({ "kind": "box", "pointee": u32_t }), ".box (.int .i32 false)"),
        (json!({ "kind": "range_to", "elem": u32_t }), ".rangeTo (.int .i32 false)"),
        (json!({ "kind": "range_from", "elem": u32_t }), ".rangeFrom (.int .i32 false)"),
        (json!({ "kind": "range", "elem": u32_t }), ".range (.int .i32 false)"),
        (rec_t, ".recAdt 7 (.recSelf 7)"),
        (ref_ty("not", u32_t.clone()), ".ref .shared (.int .i32 false)"),
        (ref_ty("imm", u32_t.clone()), ".ref .shared (.int .i32 false)"),
        (raw_ptr_ty("mut", u32_t.clone()), ".rawPtr .mut (.int .i32 false)"),
    ];
    for (ty, expected) in scalar_cases {
        assert_eq!(capture_ret_ty(ty).unwrap(), expected);
    }

    // Fail-closed type parsing errors for invalid discriminants and layouts.
    let bad_discrs =
        [json!(""), json!("-1"), json!("999999999999999999999999999999999999999"), json!(true)];
    for d in bad_discrs {
        let bad_enum = json!({
            "kind": "enum", "id": 1, "discr_width": "i8", "discr_signed": false,
            "tag_repr": { "kind": "zero_sized" }, "discriminants": [d]
        });
        assert!(capture_ret_ty(bad_enum).unwrap_err().contains("invalid enum discriminant"));
    }
    let bad_struct = json!({
        "kind": "struct",
        "layout": { "id": 1, "size": 4, "align_log2": 2, "field_offsets": [0, 4] },
        "fields": [u32_t]
    });
    assert!(capture_ret_ty(bad_struct).unwrap_err().contains("field_offsets for 1 fields"));
    assert!(capture_ret_ty(json!({ "kind": "weird" })).unwrap_err().contains("unsupported"));
}

#[test]
fn fake_ptr_metadata_assign_deref_and_pointee_guards() {
    let u32_t = int_ty("i32", false);
    let i64_t = int_ty("i64", true);
    let sl_u32 = json!({ "kind": "slice", "elem": u32_t });
    let src_ref = ref_ty("shared", sl_u32.clone());
    let dst_ptr = raw_ptr_ty("shared", sl_u32.clone());
    let ret_term = json!({ "kind": "ret" });
    let check_meta = |src: &Value, dst: &Value, stmts| meta_body(1, src, dst, stmts, &ret_term);

    // Valid `assign` and `assign_place` metadata temporaries.
    assert!(!check_meta(&src_ref, &dst_ptr, valid_meta_stmts(1, 2)));
    let place_stmts = vec![
        json!({
            "kind": "assign_place",
            "place": unproj_place(2),
            "value": { "kind": "fake_address_of", "place": deref_place(1) }
        }),
        assign_stmt(0, ptr_meta_unary(json!({ "kind": "move_place", "place": unproj_place(2) }))),
    ];
    assert!(!check_meta(&src_ref, &dst_ptr, place_stmts));

    // Parameter `lid <= arg_count`, `*mut` dst, missing `blocks`, unused temp.
    let param_stmts =
        vec![assign_stmt(1, json!({ "kind": "fake_address_of", "place": deref_place(2) }))];
    let param_body = json!({
        "identity": "crate::p", "is_unsafe": false, "arg_count": 1,
        "local_tys": [{ "kind": "unit" }, dst_ptr, src_ref],
        "blocks": [{ "statements": param_stmts, "terminator": ret_term }]
    });
    assert!(parse_one(param_body).unwrap().has_raw_ptr_local);
    assert!(check_meta(&src_ref, &raw_ptr_ty("mut", sl_u32.clone()), valid_meta_stmts(1, 2)));
    let no_blocks = json!({
        "identity": "crate::nb", "is_unsafe": false, "arg_count": 1,
        "local_tys": [{ "kind": "unit" }, src_ref, dst_ptr]
    });
    assert!(parse_one(no_blocks).unwrap().has_raw_ptr_local);
    assert!(check_meta(&src_ref, &dst_ptr, Vec::new()));

    // Self-source, bad projection, bad base kind, overflow_pair, mismatch.
    assert!(check_meta(&src_ref, &dst_ptr, valid_meta_stmts(2, 2)));
    let field_proj = json!({ "local": 1, "projection": [{ "kind": "field", "idx": 0 }] });
    let empty_p =
        vec![assign_stmt(2, json!({ "kind": "fake_address_of", "place": unproj_place(1) }))];
    let field_p = vec![assign_stmt(2, json!({ "kind": "fake_address_of", "place": field_proj }))];
    assert!(check_meta(&src_ref, &dst_ptr, empty_p));
    assert!(check_meta(&src_ref, &dst_ptr, field_p));
    let box_sl = json!({ "kind": "box", "pointee": sl_u32 });
    assert!(check_meta(&box_sl, &dst_ptr, valid_meta_stmts(1, 2)));

    let ovf = json!({ "kind": "overflow_pair", "width": "i8", "signed": false });
    let ovf_tup = json!({ "kind": "tuple", "fields": [u32_t, { "kind": "bool" }] });
    for pt in [ovf, ovf_tup] {
        let src_pt = ref_ty("shared", pt.clone());
        let dst_pt = raw_ptr_ty("shared", pt);
        assert!(check_meta(&src_pt, &dst_pt, valid_meta_stmts(1, 2)));
    }
    assert!(check_meta(&ref_ty("shared", i64_t), &dst_ptr, valid_meta_stmts(1, 2)));

    // Projected `assign_place`, non-`ptr_metadata` unary op, projected read.
    let proj_dst = vec![json!({
        "kind": "assign_place",
        "place": { "local": 2, "projection": [{ "kind": "field", "idx": 0 }] },
        "value": { "kind": "fake_address_of", "place": deref_place(1) }
    })];
    assert!(check_meta(&src_ref, &dst_ptr, proj_dst));
    let bad_unary = vec![
        assign_stmt(2, json!({ "kind": "fake_address_of", "place": deref_place(1) })),
        assign_stmt(0, json!({ "kind": "unary", "op": "neg", "operand": copy_op(2) })),
    ];
    assert!(check_meta(&src_ref, &dst_ptr, bad_unary));
    let proj_read = vec![
        assign_stmt(2, json!({ "kind": "fake_address_of", "place": deref_place(1) })),
        assign_stmt(0, ptr_meta_unary(json!({ "kind": "copy_place", "place": deref_place(2) }))),
    ];
    assert!(check_meta(&src_ref, &dst_ptr, proj_read));
}

#[test]
fn fake_ptr_metadata_mentions_across_rvalues_and_terminators() {
    let sl_u32 = json!({ "kind": "slice", "elem": int_ty("i32", false) });
    let src_ref = ref_ty("shared", sl_u32.clone());
    let dst_ptr = raw_ptr_ty("shared", sl_u32);
    let ret_term = json!({ "kind": "ret" });
    let const_op = json!({ "kind": "constant" });

    // Each rvalue shape allows unrelated local `3` (`Some(false)`) and rejects
    // `lid = 2` (`Some(true)`), ruling out fail-closed `None` matches.
    let rvalues_for = |local: u64| {
        let idx_place = json!({ "local": 1, "projection": [{ "kind": "index", "local": local }] });
        [
            json!({ "kind": "discriminant", "place": idx_place }),
            json!({ "kind": "binary", "op": "add", "left": copy_op(local), "right": const_op }),
            json!({ "kind": "cast", "operand": copy_op(local) }),
            json!({ "kind": "discriminant", "place": unproj_place(local) }),
            json!({ "kind": "aggregate_tuple", "fields": [copy_op(local)] }),
            json!({ "kind": "aggregate_struct", "fields": [copy_op(local)] }),
            json!({ "kind": "aggregate_array", "elems": [copy_op(local)] }),
            json!({ "kind": "aggregate_option", "payload": copy_op(local) }),
            json!({ "kind": "aggregate_range", "start": copy_op(local), "end": const_op }),
            json!({ "kind": "aggregate_range_to", "end": copy_op(local) }),
            json!({ "kind": "aggregate_range_from", "start": copy_op(local) }),
        ]
    };
    for (ctrl_rv, bad_rv) in rvalues_for(3).into_iter().zip(rvalues_for(2)) {
        let mut ctrl_stmts = valid_meta_stmts(1, 2);
        ctrl_stmts.push(assign_stmt(0, ctrl_rv.clone()));
        assert!(!meta_body(1, &src_ref, &dst_ptr, ctrl_stmts, &ret_term), "rejected {ctrl_rv}");
        let mut bad_stmts = valid_meta_stmts(1, 2);
        bad_stmts.push(assign_stmt(0, bad_rv.clone()));
        assert!(meta_body(1, &src_ref, &dst_ptr, bad_stmts, &ret_term), "missed {bad_rv}");
    }

    // Same positive/negative control pair across every terminator shape.
    let terms_for = |local: u64| {
        [
            json!({ "kind": "switch_int", "operand": copy_op(local) }),
            json!({ "kind": "assert", "cond": copy_op(local) }),
            json!({ "kind": "core_call", "args": [copy_op(local)], "dst": unproj_place(0) }),
            json!({ "kind": "core_call", "args": [], "dst": unproj_place(local) }),
            json!({ "kind": "call", "args": [copy_op(local)], "dst": 0 }),
            json!({ "kind": "call", "args": [], "dst": local }),
            json!({ "kind": "drop", "place": unproj_place(local) }),
        ]
    };
    for (ctrl_term, bad_term) in terms_for(3).into_iter().zip(terms_for(2)) {
        let stmts = valid_meta_stmts(1, 2);
        assert!(
            !meta_body(1, &src_ref, &dst_ptr, stmts.clone(), &ctrl_term),
            "rejected {ctrl_term}"
        );
        assert!(meta_body(1, &src_ref, &dst_ptr, stmts, &bad_term), "missed {bad_term}");
    }
}

#[test]
fn render_spec_closure_golden_sorting_and_newline_edges() {
    let decls = vec![
        ClosureDecl { name: "zeta".into(), kind: "def" },
        ClosureDecl { name: "alpha".into(), kind: "theorem" },
        ClosureDecl { name: "mid".into(), kind: "def" },
    ];
    let entry = ClosureEntry {
        identity: "rust-path-v1::crate::f".into(),
        signature: "fn f()".into(),
        is_unsafe: false,
        safety_pre: None,
        behavior_pre: Some("True".into()),
        post_return: None,
        max_steps: None,
        terminates: true,
        no_unwind: true,
        no_abort: true,
        require_inhabited: true,
    };
    let rendered = render_spec_closure_golden(
        "Specs.c.m",
        "line1\nline2",
        &decls,
        &[entry],
        &[],
        &["unit"],
        &[],
        false,
    );
    let doc: Value = serde_json::from_str(&rendered).unwrap();
    assert_eq!(doc["root_spec_module"]["trailing_newline"], false);
    assert_eq!(doc["root_spec_module"]["lines"], json!(["line1", "line2"]));
    let names: Vec<&str> = doc["user_declarations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|d| d["name"].as_str().unwrap())
        .collect();
    assert_eq!(names, ["Specs.c.m.alpha", "Specs.c.m.mid", "Specs.c.m.zeta"]);
    assert_eq!(doc["non_normative_context"]["expanded_contracts"][0]["behavior_pre"], "True");

    let empty = render_spec_closure_golden("Spec", "", &[], &[], &[], &[], &[], false);
    let empty_doc: Value = serde_json::from_str(&empty).unwrap();
    assert_eq!(empty_doc["root_spec_module"]["lines"], json!([]));
}

#[test]
fn diag_src_span_join_utf8_cols_and_render() {
    let src = "/* \u{00e9}\u{1f980} */ alpha beta\n              longgamma";
    let ts: TokenStream = src.parse().unwrap();
    let spans: Vec<proc_macro2::Span> = ts
        .into_iter()
        .filter_map(|tt| matches!(tt, TokenTree::Ident(_)).then(|| tt.span()))
        .collect();
    let map = SourceMap::new(src);
    let sp_a = map.span(spans[0]);
    let sp_b = map.span(spans[1]);
    let sp_c = map.span(spans[2]);

    assert_eq!((sp_a.lo_line, sp_a.lo_col, sp_a.hi_col), (1, 10, 15));
    assert_eq!(sp_a.start_byte, 13);
    let joined_ab: SrcSpan = sp_b.join(sp_a);
    assert_eq!(joined_ab, sp_a.join(sp_b));
    assert_eq!((joined_ab.lo_col, joined_ab.hi_col, joined_ab.start_byte), (10, 20, 13));
    assert_eq!(sp_c.join(sp_a), sp_a.join(sp_c));

    let span_ab = spans[0].join(spans[1]).unwrap();
    let span_ac = spans[0].join(spans[2]).unwrap();
    let single = Diagnostic::new("E_SL", span_ab, "bad span").help("fix").render("f.rs", &map);
    assert!(single.contains("1 | /* \u{00e9}\u{1f980} */ alpha beta\n  |          ^^^^^^^^^^\n"));
    assert!(single.contains("= help: fix\n"));

    let multi = Diagnostic::new("E_ML", span_ac, "multi").render("f.rs", &map);
    assert!(multi.contains("1 | /* \u{00e9}\u{1f980} */ alpha beta\n  |          ^\n"));
    assert_eq!(
        Diagnostic::new("E_D", span_ab, "msg").help("h").to_string(),
        "error[E_D]: msg (help: h)"
    );
}
