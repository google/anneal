// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for rendered Lean types (`adt_enum`, `rec_adt`,
//! `rec_self`, `overflow_pair`, `struct`, `raw_ptr`, `never`, `enum`) and
//! `doc_text` comment escaping via `anneal_scaffold::render`.

#![forbid(unsafe_code)]

use anneal_scaffold::{render, SCHEMA_VERSION};
use serde_json::{json, Value};

fn capture_with(identity: &str, params: &[Value]) -> String {
    let mut local_tys = vec![json!({ "kind": "unit" })];
    local_tys.extend(params.iter().cloned());
    json!({
        "schema_version": SCHEMA_VERSION,
        "program": {
            "mir_profile_version": 1,
            "bodies": [{
                "identity": identity,
                "arg_count": params.len(),
                "is_unsafe": false,
                "local_tys": local_tys,
                "blocks": [{ "statements": [], "terminator": { "kind": "ret" } }],
            }],
        },
    })
    .to_string()
}

fn render_param(ty: Value) -> Result<String, String> {
    let lean =
        render(&capture_with("rust-path-v1::probe", &[ty]), "TestScaffold").map_err(|e| e.0)?;
    let rest = lean.split("argumentCount =\n      ").nth(1).expect("rendered params theorem");
    Ok(rest[..rest.find(" :=\n").expect("params terminator")].to_owned())
}

fn assert_param_err(ty: Value, needle: &str) {
    let err = render_param(ty).unwrap_err();
    assert!(err.contains(needle), "expected `{needle}` in `{err}`");
}

fn adt_enum_ty(encoding: Value) -> Value {
    json!({
        "kind": "adt_enum",
        "layout": {
            "id": 42,
            "size": 16,
            "align_log2": 3,
            "discr": { "width": "isize", "signed": false },
            "discriminants": ["0", "2"],
            "tag_offset": 8,
            "tag": { "width": "i32", "signed": true },
            "tag_valid_start": "0",
            "tag_valid_end": "2",
            "encoding": encoding,
        },
        "variants": [{ "kind": "unit" }, { "kind": "bool" }],
    })
}

fn mut_obj(base: &Value, mutate: impl FnOnce(&mut serde_json::Map<String, Value>)) -> Value {
    let mut out = base.clone();
    mutate(out.as_object_mut().expect("json object"));
    out
}

#[test]
fn adt_enum_single_direct_and_niche_render_exact_fields() {
    for (enc, rendered_enc) in [
        (json!({ "kind": "single" }), "AdtTagEncoding.single"),
        (json!({ "kind": "direct" }), "AdtTagEncoding.direct"),
        (
            json!({ "kind": "niche", "untagged": 0, "first": 1, "last": 1, "start": "5" }),
            "(AdtTagEncoding.niche 0 1 1 5)",
        ),
    ] {
        let rendered = render_param(adt_enum_ty(enc)).unwrap();
        assert_eq!(
            rendered,
            format!(
                "[(MirTy.adtEnum {{ id := 42, size := 16, alignLog2 := 3, \
                 discrWidth := IntWidth.isize, discrSigned := false, discriminants := [0, 2], \
                 tagOffset := 8, tagWidth := IntWidth.i32, tagSigned := true, \
                 tagValidStart := 0, tagValidEnd := 2, encoding := {rendered_enc} }} \
                 [MirTy.unit, MirTy.bool])]"
            )
        );
    }
}

#[test]
fn adt_enum_rejects_missing_keys_and_non_decimal_bounds() {
    let valid = adt_enum_ty(json!({ "kind": "single" }));
    assert_param_err(
        mut_obj(&valid, |m| {
            m.remove("layout");
        }),
        "adt_enum has no layout",
    );
    assert_param_err(
        mut_obj(&valid, |m| {
            m.remove("variants");
        }),
        "adt_enum has no variants",
    );

    for (key, expected) in [
        ("discr", "adt_enum layout has no discr"),
        ("tag", "adt_enum layout has no tag"),
        ("encoding", "adt_enum layout has no encoding"),
        ("discriminants", "adt_enum discriminants"),
        ("id", "adt_enum layout has no id"),
        ("size", "adt_enum layout has no size"),
        ("align_log2", "adt_enum layout has no align_log2"),
        ("tag_offset", "adt_enum layout has no tag_offset"),
    ] {
        let bad = mut_obj(&valid, |m| {
            m["layout"].as_object_mut().unwrap().remove(key);
        });
        assert_param_err(bad, expected);
    }

    for bad_dec in ["", "-1", "0x1", "1a"] {
        for key in ["tag_valid_start", "tag_valid_end"] {
            let bad = mut_obj(&valid, |m| {
                m["layout"][key] = json!(bad_dec);
            });
            assert_param_err(bad, &format!("adt_enum {key} is not a decimal string"));
        }
        let bad_discr = mut_obj(&valid, |m| {
            m["layout"]["discriminants"] = json!(["0", bad_dec]);
        });
        assert_param_err(bad_discr, "adt_enum discriminant is not a decimal string");
    }

    for bad_enc in [json!({}), json!({ "kind": "packed" })] {
        assert_param_err(adt_enum_ty(bad_enc), "unknown adt_enum encoding");
    }

    let niche = json!({ "kind": "niche", "untagged": 0, "first": 1, "last": 1, "start": "0" });
    for (key, expected) in [
        ("untagged", "adt_enum niche has no untagged"),
        ("first", "adt_enum niche has no first"),
        ("last", "adt_enum niche has no last"),
        ("start", "adt_enum start is not a decimal string"),
    ] {
        let bad_niche = mut_obj(&niche, |m| {
            m.remove(key);
        });
        assert_param_err(adt_enum_ty(bad_niche), expected);
    }
    for bad_start in ["", "-1", "0x1"] {
        let bad_niche = mut_obj(&niche, |m| {
            m["start"] = json!(bad_start);
        });
        assert_param_err(adt_enum_ty(bad_niche), "adt_enum start is not a decimal string");
    }
}

#[test]
fn rec_adt_and_rec_self_render_nested_ids_and_fail_closed() {
    let single = json!({
        "kind": "rec_adt",
        "id": 12,
        "defn": { "kind": "option", "elem": { "kind": "rec_self", "id": 12 } },
    });
    assert_eq!(
        render_param(single).unwrap(),
        "[(MirTy.recAdt 12 (MirTy.option (MirTy.recSelf 12)))]"
    );

    let nested = json!({
        "kind": "rec_adt",
        "id": 12,
        "defn": {
            "kind": "option",
            "elem": {
                "kind": "rec_adt",
                "id": 13,
                "defn": {
                    "kind": "tuple",
                    "fields": [
                        { "kind": "rec_self", "id": 13 },
                        { "kind": "rec_self", "id": 12 },
                    ],
                },
            },
        },
    });
    assert_eq!(
        render_param(nested).unwrap(),
        "[(MirTy.recAdt 12 (MirTy.option (MirTy.recAdt 13 \
         (MirTy.tuple [(MirTy.recSelf 13), (MirTy.recSelf 12)]))))]"
    );

    assert_param_err(json!({ "kind": "rec_adt", "defn": { "kind": "unit" } }), "rec_adt has no id");
    assert_param_err(
        json!({ "kind": "rec_adt", "id": "12", "defn": { "kind": "unit" } }),
        "rec_adt has no id",
    );
    assert_param_err(json!({ "kind": "rec_adt", "id": 12 }), "type has no `defn`");
    assert_param_err(json!({ "kind": "rec_self" }), "rec_self has no id");
    assert_param_err(json!({ "kind": "rec_self", "id": -1 }), "rec_self has no id");
}

#[test]
fn overflow_pair_and_struct_render_and_reject_invalid_fields() {
    assert_eq!(
        render_param(json!({ "kind": "overflow_pair", "width": "isize", "signed": false }))
            .unwrap(),
        "[(MirTy.tuple [(MirTy.int IntWidth.isize false), MirTy.bool])]"
    );
    assert_eq!(
        render_param(json!({ "kind": "overflow_pair", "width": "i16", "signed": true })).unwrap(),
        "[(MirTy.tuple [(MirTy.int IntWidth.i16 true), MirTy.bool])]"
    );
    assert_param_err(
        json!({ "kind": "overflow_pair", "width": "u8", "signed": false }),
        "unknown integer width",
    );
    assert_param_err(json!({ "kind": "overflow_pair", "signed": false }), "unknown integer width");
    assert_param_err(
        json!({ "kind": "overflow_pair", "width": "isize", "signed": 1 }),
        "type has no boolean `signed`",
    );
    assert_param_err(
        json!({ "kind": "overflow_pair", "width": "isize" }),
        "type has no boolean `signed`",
    );

    let struct_ty = json!({
        "kind": "struct",
        "layout": {
            "id": 5,
            "size": 16,
            "align_log2": 3,
            "field_offsets": [0, 8],
        },
        "fields": [
            { "kind": "int", "width": "i64", "signed": false },
            { "kind": "bool" },
        ],
    });
    assert_eq!(
        render_param(struct_ty.clone()).unwrap(),
        "[(MirTy.struct_ (StructLayout.mk 5 16 3 [0, 8]) \
         [(MirTy.int IntWidth.i64 false), MirTy.bool])]"
    );

    assert_param_err(
        mut_obj(&struct_ty, |m| {
            m.remove("layout");
        }),
        "struct has no layout",
    );
    assert_param_err(
        mut_obj(&struct_ty, |m| {
            m.remove("fields");
        }),
        "struct has no fields",
    );
    for (key, expected) in [
        ("id", "struct layout has no id"),
        ("size", "struct layout has no size"),
        ("align_log2", "struct layout has no align_log2"),
        ("field_offsets", "struct layout has no field_offsets"),
    ] {
        let bad = mut_obj(&struct_ty, |m| {
            m["layout"].as_object_mut().unwrap().remove(key);
        });
        assert_param_err(bad, expected);
    }
    let bad_offset = mut_obj(&struct_ty, |m| {
        m["layout"]["field_offsets"] = json!([0, "8"]);
    });
    assert_param_err(bad_offset, "struct field offset");
}

#[test]
fn raw_ptr_never_and_enum_render_and_reject_malformed_inputs() {
    for (mutability, lean_mut) in [("shared", "Mutability.shared"), ("mut", "Mutability.mut")] {
        let rendered = render_param(json!({
            "kind": "raw_ptr",
            "mutability": mutability,
            "pointee": { "kind": "never" },
        }))
        .unwrap();
        assert_eq!(rendered, format!("[(MirTy.rawPtr {lean_mut} MirTy.never)]"));
    }

    for kind in ["raw_ptr", "ref"] {
        assert_param_err(
            json!({ "kind": kind, "mutability": "const", "pointee": { "kind": "never" } }),
            "unknown mutability",
        );
        assert_param_err(
            json!({ "kind": kind, "pointee": { "kind": "never" } }),
            "unknown mutability",
        );
    }

    let enum_ty = json!({
        "kind": "enum",
        "id": 9,
        "discr_width": "i16",
        "discr_signed": false,
        "tag_repr": { "kind": "zero_sized" },
        "discriminants": ["0", "3"],
    });
    assert_eq!(
        render_param(enum_ty.clone()).unwrap(),
        "[(MirTy.enum { id := 9, discrWidth := IntWidth.i16, discrSigned := false, \
         tagRepr := EnumTagRepr.zeroSized, discriminants := [0, 3] })]"
    );

    assert_param_err(
        mut_obj(&enum_ty, |m| {
            m.remove("id");
        }),
        "enum has no id",
    );
    assert_param_err(
        mut_obj(&enum_ty, |m| {
            m.remove("tag_repr");
        }),
        "enum has no tag_repr",
    );
    assert_param_err(
        mut_obj(&enum_ty, |m| {
            m["tag_repr"] = json!({ "kind": "niche" });
        }),
        "unknown enum tag_repr",
    );
    assert_param_err(
        mut_obj(&enum_ty, |m| {
            m.remove("discriminants");
        }),
        "enum discriminants",
    );
    for bad_discr in ["", "-1", "0x1"] {
        let bad = mut_obj(&enum_ty, |m| {
            m["discriminants"] = json!([bad_discr]);
        });
        assert_param_err(bad, "enum discriminant is not a decimal string");
    }
}

#[test]
fn doc_text_escapes_unicode_controls_delimiters_and_backticks() {
    let identity = "rust-path-v1::caf\u{00e9}\n\t`fn` -/ /-";
    let lean = render(&capture_with(identity, &[]), "DocEscapeScaffold").unwrap();

    let escaped = "rust-path-v1::caf\\u{e9}\\u{a}\\u{9}'fn' - / / -";
    let section = format!("/-! ### `{escaped}` -/");
    let doc =
        format!("/-- This body's identity, `{escaped}`, in the form the capture emits it. -/");
    assert!(section.is_ascii() && doc.is_ascii());
    assert!(lean.contains(&section), "missing escaped section header in:\n{lean}");
    assert!(lean.contains(&doc), "missing escaped docstring in:\n{lean}");
    for line in lean.lines().filter(|l| l.starts_with("/-! ") || l.starts_with("/-- This body's")) {
        assert!(line.is_ascii(), "non-ASCII doc comment line: {line}");
    }
}
