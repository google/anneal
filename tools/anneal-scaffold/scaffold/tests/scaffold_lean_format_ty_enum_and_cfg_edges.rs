// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `anneal_scaffold::render` covering `lean_format`
//! type/enum/identity/doc formatting and JSON framing / CFG fuel checks.

#![forbid(unsafe_code)]

use anneal_scaffold::{render, SCHEMA_VERSION};

fn ret_block() -> &'static str {
    r#"[{"statements": [], "terminator": {"kind": "ret"}}]"#
}

fn wrap_program(profile: u64, bodies_json: &str) -> String {
    format!(
        "{{\"schema_version\": {SCHEMA_VERSION}, \
         \"program\": {{\"mir_profile_version\": {profile}, \"bodies\": {bodies_json}}}}}"
    )
}

fn body_json(ident: &str, arg_count: usize, local_tys: &str, blocks: &str) -> String {
    format!(
        "{{\"identity\": \"{ident}\", \"is_unsafe\": false, \
         \"arg_count\": {arg_count}, \"local_tys\": {local_tys}, \"blocks\": {blocks}}}"
    )
}

fn adt_json(enc: &str, start: &str, discr: &str, variants: &str) -> String {
    format!(
        "{{\"kind\": \"adt_enum\", \"layout\": {{\"id\": 12, \"size\": 16, \"align_log2\": 3, \
         \"discr\": {{\"width\": \"i8\", \"signed\": false}}, \
         \"tag\": {{\"width\": \"i8\", \"signed\": false}}, \"discriminants\": [{discr}], \
         \"tag_offset\": 0, \"tag_valid_start\": \"{start}\", \"tag_valid_end\": \"1\", \
         \"encoding\": {enc}}}, \"variants\": {variants}}}"
    )
}

fn render_one_param(ty_json: &str) -> Result<String, String> {
    let locals = format!(r#"[{{"kind": "unit"}}, {ty_json}]"#);
    let body = body_json("rust-path-v1::m::f", 1, &locals, ret_block());
    render(&wrap_program(2, &format!("[{body}]")), "AutoScaffold").map_err(|e| e.0)
}

fn render_blocks(blocks_json: &str) -> Result<String, String> {
    let body = body_json("rust-path-v1::m::cfg", 0, r#"[{"kind": "unit"}]"#, blocks_json);
    render(&wrap_program(1, &format!("[{body}]")), "AutoScaffold").map_err(|e| e.0)
}

fn expect_err_with(label: &str, res: Result<String, String>, needle: &str) {
    let err = res.expect_err(&format!("{label}: expected error `{needle}`"));
    assert!(err.contains(needle), "{label}: expected `{needle}`, got `{err}`");
}

#[test]
fn nullary_wrapper_int_overflow_and_composite_lean_ty_rendering() {
    let params = [
        r#"{"kind": "bool"}"#,
        r#"{"kind": "char"}"#,
        r#"{"kind": "ordering"}"#,
        r#"{"kind": "unit"}"#,
        r#"{"kind": "never"}"#,
        r#"{"kind": "str"}"#,
        r#"{"kind": "slice", "elem": {"kind": "bool"}}"#,
        r#"{"kind": "vec", "elem": {"kind": "char"}}"#,
        r#"{"kind": "box", "pointee": {"kind": "unit"}}"#,
        r#"{"kind": "range_to", "elem": {"kind": "int", "width": "i8", "signed": true}}"#,
        r#"{"kind": "range_from", "elem": {"kind": "int", "width": "i16", "signed": false}}"#,
        r#"{"kind": "range", "elem": {"kind": "int", "width": "i64", "signed": true}}"#,
        r#"{"kind": "option", "elem": {"kind": "int", "width": "isize", "signed": false}}"#,
        r#"{"kind": "overflow_pair", "width": "i128", "signed": false}"#,
        r#"{"kind": "tuple", "fields": [{"kind": "bool"}, {"kind": "unit"}]}"#,
        r#"{"kind": "struct",
            "layout": {"id": 4, "size": 8, "align_log2": 3, "field_offsets": [0, 4]},
            "fields": [{"kind": "int", "width": "i32", "signed": true}, {"kind": "bool"}]}"#,
        r#"{"kind": "ref", "mutability": "shared", "pointee": {"kind": "str"}}"#,
        r#"{"kind": "raw_ptr", "mutability": "mut",
            "pointee": {"kind": "array", "elem": {"kind": "never"}, "len": 4}}"#,
        r#"{"kind": "enum", "id": 7, "discr_width": "i8", "discr_signed": false,
            "tag_repr": {"kind": "zero_sized"}, "discriminants": ["0"]}"#,
        r#"{"kind": "enum", "id": 8, "discr_width": "i32", "discr_signed": true,
            "tag_repr": {"kind": "scalar", "width": "i16", "signed": true},
            "discriminants": ["1", "2"]}"#,
        r#"{"kind": "rec_adt", "id": 9, "defn": {"kind": "rec_self", "id": 9}}"#,
    ];
    let locals = format!(r#"[{{"kind": "unit"}}, {}]"#, params.join(", "));
    let body = body_json("rust-path-v1::k::all", params.len(), &locals, ret_block());
    let lean = render(&wrap_program(2, &format!("[{body}]")), "AutoScaffold").unwrap();

    for expected in [
        "MirTy.bool",
        "MirTy.char",
        "MirTy.ordering",
        "MirTy.unit",
        "MirTy.never",
        "MirTy.str",
        "(MirTy.slice MirTy.bool)",
        "(MirTy.vec MirTy.char)",
        "(MirTy.box MirTy.unit)",
        "(MirTy.rangeTo (MirTy.int IntWidth.i8 true))",
        "(MirTy.rangeFrom (MirTy.int IntWidth.i16 false))",
        "(MirTy.range (MirTy.int IntWidth.i64 true))",
        "(MirTy.option (MirTy.int IntWidth.isize false))",
        "(MirTy.tuple [(MirTy.int IntWidth.i128 false), MirTy.bool])",
        "(MirTy.tuple [MirTy.bool, MirTy.unit])",
        "(MirTy.struct_ (StructLayout.mk 4 8 3 [0, 4]) \
         [(MirTy.int IntWidth.i32 true), MirTy.bool])",
        "(MirTy.ref Mutability.shared MirTy.str)",
        "(MirTy.rawPtr Mutability.mut (MirTy.array MirTy.never 4))",
        "(MirTy.enum { id := 7, discrWidth := IntWidth.i8, discrSigned := false, \
         tagRepr := EnumTagRepr.zeroSized, discriminants := [0] })",
        "(MirTy.enum { id := 8, discrWidth := IntWidth.i32, discrSigned := true, \
         tagRepr := (EnumTagRepr.scalar IntWidth.i16 true), discriminants := [1, 2] })",
        "(MirTy.recAdt 9 (MirTy.recSelf 9))",
        // > 16 params must emit balanced `_root_.List.append`.
        "_root_.List.append",
    ] {
        assert!(lean.contains(expected), "missing `{expected}` in:\n{lean}");
    }
}

#[test]
fn adt_enum_encodings_identity_chunks_and_doc_escaping() {
    let vars = r#"[{"kind": "unit"}, {"kind": "bool"}]"#;
    let lean_single =
        render_one_param(&adt_json(r#"{"kind": "single"}"#, "0", r#""0", "1""#, vars)).unwrap();
    assert!(lean_single.contains("encoding := AdtTagEncoding.single"));

    let lean_direct =
        render_one_param(&adt_json(r#"{"kind": "direct"}"#, "0", r#""0", "1""#, vars)).unwrap();
    assert!(lean_direct.contains("encoding := AdtTagEncoding.direct"));

    let niche_enc = r#"{"kind": "niche", "untagged": 1, "first": 2, "last": 3, "start": "10"}"#;
    let lean_niche = render_one_param(&adt_json(niche_enc, "0", r#""0", "1""#, vars)).unwrap();
    assert!(lean_niche.contains(
        "(MirTy.adtEnum { id := 12, size := 16, alignLog2 := 3, discrWidth := IntWidth.i8, \
         discrSigned := false, discriminants := [0, 1], tagOffset := 0, tagWidth := IntWidth.i8, \
         tagSigned := false, tagValidStart := 0, tagValidEnd := 1, \
         encoding := (AdtTagEncoding.niche 1 2 3 10) } [MirTy.unit, MirTy.bool])"
    ));

    // Check `lean_identity` for empty, short (<= 16), and long (> 16) strings,
    // plus `doc_text` escaping of backticks, `/-`, `-/`, and non-ASCII chars.
    let empty_b = body_json("", 0, r#"[{"kind": "unit"}]"#, ret_block());
    let short_b = body_json("short_id", 0, r#"[{"kind": "unit"}]"#, ret_block());
    let long_b =
        body_json("rust-path-v1::k::very_long_fn", 0, r#"[{"kind": "unit"}]"#, ret_block());
    let doc_b = body_json(r#"a`b/-c-/d\u03bb"#, 0, r#"[{"kind": "unit"}]"#, ret_block());
    let bodies = format!("[{empty_b}, {short_b}, {long_b}, {doc_b}]");
    let multi = render(&wrap_program(2, &bodies), "AutoScaffold").unwrap();
    assert!(multi.contains("(_root_.String.ofList [])"));
    assert!(multi.contains("(_root_.String.ofList [(_root_.Char.ofNat 115)"));
    assert!(multi.contains("Trusted.MirAst.stringAppend"));
    assert!(multi.contains(r"### `a'b/ -c- /d\u{3bb}`"));
    assert!(!multi.contains("`a`b"));
}

#[test]
fn lean_ty_and_adt_enum_negative_error_matrix() {
    let adt_ok = adt_json(r#"{"kind": "single"}"#, "0", r#""0""#, r#"[{"kind": "unit"}]"#);
    assert!(render_one_param(&adt_ok).is_ok());

    let no_var = "{
        \"kind\": \"adt_enum\",
        \"layout\": {
            \"id\": 1, \"size\": 4, \"align_log2\": 2,
            \"discr\": {\"width\": \"i8\", \"signed\": false},
            \"tag\": {\"width\": \"i8\", \"signed\": false},
            \"discriminants\": [\"0\"], \"tag_offset\": 0,
            \"tag_valid_start\": \"0\", \"tag_valid_end\": \"0\",
            \"encoding\": {\"kind\": \"single\"}
        }
    }";
    let ty_err = |lbl: &str, ty: &str, ndl: &str| expect_err_with(lbl, render_one_param(ty), ndl);
    ty_err("no kind", r#"{}"#, "type has no kind");
    ty_err("bad kind", r#"{"kind": "wat"}"#, "unknown type kind `wat`");
    ty_err("bad width", r#"{"kind": "int", "width": "u32", "signed": false}"#, "integer width");
    ty_err("no signed", r#"{"kind": "int", "width": "i32"}"#, "no boolean `signed`");
    ty_err(
        "bad mut",
        r#"{"kind": "ref", "mutability": "const", "pointee": {"kind": "unit"}}"#,
        "unknown mutability",
    );
    ty_err("no boxed", r#"{"kind": "option"}"#, "type has no `elem`");
    ty_err("tuple", r#"{"kind": "tuple"}"#, "tuple has no fields");
    ty_err("no layout", r#"{"kind": "struct"}"#, "struct has no layout");
    ty_err(
        "no size",
        r#"{"kind": "struct", "layout": {"id": 1, "field_offsets": []}, "fields": []}"#,
        "struct layout has no size",
    );
    ty_err("no offs", r#"{"kind": "struct", "layout": {"id": 1, "size": 0}}"#, "field_offsets");
    ty_err(
        "bad off",
        r#"{"kind": "struct", "layout": {"field_offsets": ["x"]}, "fields": []}"#,
        "struct field offset",
    );
    ty_err("no fields", r#"{"kind": "struct", "layout": {"field_offsets": []}}"#, "no fields");
    ty_err("no len", r#"{"kind": "array", "elem": {"kind": "bool"}}"#, "array has no len");
    ty_err("enum id", r#"{"kind": "enum"}"#, "enum has no id");
    ty_err("enum tag", r#"{"kind": "enum", "id": 1}"#, "enum has no tag_repr");
    ty_err(
        "bad tag",
        r#"{"kind": "enum", "id": 1, "tag_repr": {"kind": "niche"}}"#,
        "unknown enum tag_repr",
    );
    ty_err(
        "no discrs",
        r#"{"kind": "enum", "id": 1, "tag_repr": {"kind": "zero_sized"}}"#,
        "discriminants",
    );
    ty_err(
        "bad discr",
        r#"{"kind": "enum", "id": 1, "tag_repr": {"kind": "zero_sized"}, "discriminants": ["1a"]}"#,
        "not a decimal string",
    );
    ty_err("rec_adt", r#"{"kind": "rec_adt", "defn": {"kind": "unit"}}"#, "rec_adt has no id");
    ty_err("rec_self", r#"{"kind": "rec_self"}"#, "rec_self has no id");
    ty_err("adt lay", r#"{"kind": "adt_enum"}"#, "adt_enum has no layout");
    ty_err("adt enc", &adt_json(r#"{"kind": "bogus"}"#, "0", r#""0""#, "[]"), "unknown adt_enum");
    ty_err(
        "adt niche",
        &adt_json(r#"{"kind": "niche", "untagged": 0}"#, "0", r#""0""#, "[]"),
        "niche has no first",
    );
    ty_err("adt start", &adt_json(r#"{"kind": "single"}"#, "", r#""0""#, "[]"), "tag_valid_start");
    ty_err(
        "adt discr",
        &adt_json(r#"{"kind": "single"}"#, "0", r#""""#, "[]"),
        "adt_enum discriminant",
    );
    ty_err("adt vars", no_var, "adt_enum has no variants");
}

#[test]
fn capture_framing_profiles_and_acyclic_fuel_edges() {
    let bare = |s: &str| render(s, "AutoScaffold").map_err(|e| e.0);
    let ok_b = body_json("rust-path-v1::p::g", 0, r#"[{"kind": "unit"}]"#, ret_block());
    let ok_v1 = wrap_program(1, &format!("[{ok_b}]"));

    let expected_schema = format!("expected {SCHEMA_VERSION}");
    for (label, raw, needle) in [
        ("empty", "   ", "no JSON value"),
        ("two vals", &format!("{ok_v1} {ok_v1}"), "more than one JSON value"),
        ("missing schema", r#"{"program": {}}"#, "schema_version (missing)"),
        ("bad schema", r#"{"schema_version": 99, "program": {}}"#, expected_schema.as_str()),
        ("bad profile", &wrap_program(3, "[]"), "unsupported mir_profile_version"),
        ("bodies non-arr", &wrap_program(1, "{}"), "program.bodies is not an array"),
        ("bodies empty", &wrap_program(1, "[]"), "program.bodies is empty"),
    ] {
        expect_err_with(label, bare(raw), needle);
    }
    let trailing_err = bare(&format!("{ok_v1} nope")).expect_err("trailing bad must fail");
    assert!(
        trailing_err.contains("malformed capture: expected")
            && !trailing_err.contains("more than one JSON value"),
        "trailing bad: unexpected `{trailing_err}`"
    );

    let v1_out = bare(&ok_v1).unwrap();
    assert!(
        v1_out.contains("BodyStaticAdmitted")
            && v1_out.contains("Specs")
            && v1_out.contains("BodyVerified")
            && !v1_out.contains("V2")
    );

    // Boundary: `local_tys.len() == arg_count` fails (`<=`), `arg_count + 1`
    // succeeds.
    let too_few = body_json("rust-path-v1::p::few", 1, r#"[{"kind": "unit"}]"#, ret_block());
    expect_err_with(
        "few locals",
        bare(&wrap_program(1, &format!("[{too_few}]"))),
        "fewer locals than arguments",
    );

    // Diamond DAG: 0 -> {1, 2} -> 3; call with null target diverges with fuel.
    let diamond = r#"[
        {"statements": [], "terminator":
            {"kind": "switch_int", "otherwise": 1, "targets": [[0, 2]]}},
        {"statements": [1], "terminator": {"kind": "goto", "block": 3}},
        {"statements": [], "terminator": {"kind": "call", "target": 3}},
        {"statements": [], "terminator": {"kind": "ret"}}
    ]"#;
    assert!(render_blocks(diamond).unwrap().contains("abbrev fuel : Nat := 5"));

    let diverging = r#"[{"statements": [], "terminator": {"kind": "call", "target": null}}]"#;
    assert!(render_blocks(diverging).unwrap().contains("abbrev fuel : Nat := 1"));

    let cyclic = r#"[
        {"statements": [], "terminator": {"kind": "goto", "block": 1}},
        {"statements": [], "terminator": {"kind": "goto", "block": 0}}
    ]"#;
    assert!(!render_blocks(cyclic).unwrap().contains("abbrev fuel"));

    let bad_switch = r#"[{"statements": [],
        "terminator": {"kind": "switch_int", "otherwise": 0, "targets": [[0]]}}]"#;
    for (label, blocks, needle) in [
        ("no stmts", r#"[{"terminator": {"kind": "ret"}}]"#, "no statements array"),
        ("no term", r#"[{"statements": []}]"#, "no terminator"),
        (
            "bad kind",
            r#"[{"statements": [], "terminator": {"kind": "weird"}}]"#,
            "unknown terminator kind",
        ),
        (
            "no target",
            r#"[{"statements": [], "terminator": {"kind": "call"}}]"#,
            "malformed `target`",
        ),
        (
            "oob block",
            r#"[{"statements": [], "terminator": {"kind": "goto", "block": 1}}]"#,
            "missing block 1",
        ),
        ("bad switch", bad_switch, "malformed `targets`"),
    ] {
        expect_err_with(label, render_blocks(blocks), needle);
    }
}
