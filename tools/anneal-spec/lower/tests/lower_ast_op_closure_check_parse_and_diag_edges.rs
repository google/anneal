// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_spec_lower` operator rendering, profile-v2 closure
//! rvalue local-mention checks, `parse_clauses` / `parse_type` diagnostics,
//! unit identifier and let-binding lowering, `BinOp::Iff` Prop rendering, and
//! `SrcSpan::join` / `Diagnostic::render` caret formatting.

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    ast::BinOp,
    closure::parse_capture_json,
    lower,
    parse::{parse_clauses, parse_expr},
    Diagnostic, LowerError, Lowered, Source, SourceMap, SrcSpan,
};
use proc_macro2::{Span, TokenStream};
use serde_json::{json, Value};

fn lower_ok(label: &str, text: &str) -> Lowered {
    let sources = [Source { label: label.into(), text: text.into(), module: Vec::new() }];
    match lower(&sources) {
        Ok(out) => out,
        Err(errs) => panic!("unexpected error for {label}:\n{}", errs[0].render(&sources)),
    }
}

fn lower_err(label: &str, text: &str) -> (LowerError, String) {
    let sources = [Source { label: label.into(), text: text.into(), module: Vec::new() }];
    match lower(&sources) {
        Ok(_) => panic!("expected error for {label}"),
        Err(mut errs) => {
            let err = errs.remove(0);
            let rendered = err.render(&sources);
            (err, rendered)
        }
    }
}

fn capture_with_rvalue(extra_rv: Value) -> Value {
    let elem_ty = json!({"kind": "bool"});
    let ref_ty = json!({"kind": "ref", "mutability": "shared", "pointee": elem_ty});
    let ptr_ty = json!({"kind": "raw_ptr", "mutability": "shared", "pointee": elem_ty});
    json!({
        "mir_profile_version": 2,
        "scope": "crate",
        "bodies": [{
            "identity": "rust-path-v1::demo::probe",
            "is_unsafe": false,
            "arg_count": 1,
            "local_tys": [elem_ty, ref_ty, ptr_ty],
            "ret_ty": elem_ty,
            "blocks": [{
                "statements": [
                    {
                        "kind": "assign",
                        "local": 2,
                        "value": {
                            "kind": "fake_address_of",
                            "place": {"local": 1, "projection": [{"kind": "deref"}]},
                        },
                    },
                    {"kind": "assign", "local": 0, "value": extra_rv},
                ],
                "terminator": {"kind": "ret"},
            }],
        }],
    })
}

fn has_raw_ptr_for(extra_rv: Value) -> bool {
    let doc = capture_with_rvalue(extra_rv).to_string();
    let summary = parse_capture_json(&doc).expect("valid v2 capture json");
    assert_eq!(summary.bodies.len(), 1);
    summary.bodies[0].has_raw_ptr_local
}

#[test]
fn binop_rust_and_iff_prop_lowering_edges() {
    // `BinOp::rust` must preserve exact Rust spellings for `<==>`, `==>`, `^`.
    assert_eq!(BinOp::Iff.rust(), "<==>");
    assert_eq!(BinOp::Implies.rust(), "==>");
    assert_eq!(BinOp::BitXor.rust(), "^");

    // `Env::binary` must lower `<==>` in `Prop` position using `\u{2194}`.
    let lowered = lower_ok(
        "iff.rs",
        "external_spec! {\n    #[spec(requires(a <==> b))]\n    fn iff_fn(a: bool, b: bool);\n}\n",
    );
    assert!(
        lowered.spec_lean.contains("\u{2194}"),
        "expected biconditional symbol in:\n{}",
        lowered.spec_lean
    );
}

#[test]
fn closure_v2_rvalue_mentions_local_edges() {
    let copy_ptr = json!({"kind": "copy", "local": 2});
    let const_op = json!({"kind": "constant"});

    // `operand_list_mentions_local_v2` propagates local-2 mentions in tuples.
    assert!(has_raw_ptr_for(json!({
        "kind": "aggregate_tuple",
        "fields": [const_op, copy_ptr],
    })));
    assert!(!has_raw_ptr_for(json!({
        "kind": "aggregate_tuple",
        "fields": [const_op],
    })));

    // `rvalue_mentions_local_v2` on `aggregate_range_to` and `range_from`.
    assert!(has_raw_ptr_for(json!({"kind": "aggregate_range_to", "end": copy_ptr})));
    assert!(!has_raw_ptr_for(json!({"kind": "aggregate_range_to", "end": const_op})));
    assert!(has_raw_ptr_for(json!({"kind": "aggregate_range_from", "start": copy_ptr})));
    assert!(!has_raw_ptr_for(json!({"kind": "aggregate_range_from", "start": const_op})));

    // `rvalue_mentions_local_v2`: `aggregate_ordering` never mentions local 2.
    assert!(!has_raw_ptr_for(json!({"kind": "aggregate_ordering"})));
}

#[test]
fn parse_clauses_group_anchor_paren_type_and_unit_lowering_edges() {
    // `unexpected` renders unexpected `Tok::Group` tokens as `"group"`.
    let group_toks: TokenStream = "[1]".parse().expect("valid token stream");
    let group_diag = parse_expr(group_toks, Span::call_site()).expect_err("expected group error");
    assert!(group_diag.message.contains("unexpected group"), "got {}", group_diag.message);

    // Also exercise `unexpected(Tok::Group(..))` through `parse_clauses`.
    let bad_clause_toks: TokenStream = "requires([1])".parse().expect("valid token stream");
    let clause_diag =
        parse_clauses(bad_clause_toks, Span::call_site()).expect_err("expected group error");
    assert_eq!(clause_diag.code, "E_ANNEAL_SPEC_SYNTAX");
    assert!(clause_diag.message.contains("unexpected group"), "got {}", clause_diag.message);

    // `parse_clauses` anchors non-ident first token errors to the token's span.
    let (err, rendered) = lower_err(
        "bad_clause.rs",
        "external_spec! {\n    #[spec(\n        123\n    )]\n    fn bad();\n}\n",
    );
    assert_eq!(err.diag.code, "E_ANNEAL_SPEC_SYNTAX", "got {rendered}");
    assert!(rendered.contains("--> bad_clause.rs:3:9"), "expected line 3 col 9 in:\n{rendered}");

    // `parse_type` unwraps `(T)`, and `Env::ident`/`Env::bind`/`Env::if_expr`
    // preserve lowered unit terms across `()`, `let`, and `if`.
    let unit_src = "external_spec! {\n\
        \x20   #[spec(requires(x == 1))]\n\
        \x20   fn paren_ok(x: (u32));\n\
        \x20   #[spec(requires({ let y: () = u; u == () && y == () }))]\n\
        \x20   fn unit_ok(u: ());\n\
        \x20   #[spec(requires((if b { u } else { () }) == ()))]\n\
        \x20   fn unit_if(b: bool, u: ());\n\
        }\n";
    let lowered = lower_ok("unit_and_paren.rs", unit_src);
    assert!(
        lowered.spec_lean.contains("((specArg _q__anneal 0) = Trusted.MirSemantics.Val.unit)"),
        "expected lowered unit argument in:\n{}",
        lowered.spec_lean
    );
    assert!(
        lowered.spec_lean.contains(":= (specArg _q__anneal 0)"),
        "expected `let y: () = u` to keep `(specArg ...)` in:\n{}",
        lowered.spec_lean
    );
    assert!(
        lowered
            .spec_lean
            .contains("then (specArg _q__anneal 1) else Trusted.MirSemantics.Val.unit"),
        "expected unit `if` arms in:\n{}",
        lowered.spec_lean
    );
}

#[test]
fn diag_src_span_join_and_render_caret_width_edges() {
    let left = SrcSpan { start_byte: 4, end_byte: 8, lo_line: 1, lo_col: 5, hi_line: 1, hi_col: 9 };
    let right =
        SrcSpan { start_byte: 10, end_byte: 16, lo_line: 1, lo_col: 11, hi_line: 1, hi_col: 17 };
    let joined_lr = left.join(right);
    let joined_rl = right.join(left);
    assert_eq!((joined_lr.start_byte, joined_lr.end_byte), (4, 16));
    assert_eq!((joined_rl.start_byte, joined_rl.end_byte), (4, 16));
    assert_eq!((joined_lr.lo_col, joined_lr.hi_col), (5, 17));
    assert_eq!((joined_rl.lo_col, joined_rl.hi_col), (5, 17));

    // Single-line `Diagnostic::render` must emit `hi_col - lo_col` carets.
    let line_src = "let abcde = 1;\n";
    let tokens: TokenStream = line_src.parse().expect("valid tokens");
    let ident_span = tokens.into_iter().nth(1).expect("second token is `abcde`").span();
    let diag = Diagnostic::new("E_ANNEAL_TEST", ident_span, "width check");
    let rendered = diag.render("caret.rs", &SourceMap::new(line_src));
    assert!(
        rendered.lines().any(|l| l == "  |     ^^^^^"),
        "expected exact 5-caret line in:\n{rendered}"
    );
}
