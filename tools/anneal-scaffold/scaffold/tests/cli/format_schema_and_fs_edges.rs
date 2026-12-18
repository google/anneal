// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use serde_json::{json, Value};

use super::*;

fn cap_body(id: &str, args: Vec<Value>, blocks: Value, is_unsafe: bool) -> Value {
    let mut local_tys = vec![json!({ "kind": "unit" })];
    local_tys.extend(args);
    json!({
        "identity": id,
        "arg_count": local_tys.len() - 1,
        "is_unsafe": is_unsafe,
        "local_tys": local_tys,
        "blocks": blocks,
    })
}

fn cap_doc(prof: u64, bodies: Vec<Value>) -> String {
    json!({
        "schema_version": 5,
        "program": { "mir_profile_version": prof, "bodies": bodies },
    })
    .to_string()
}

fn ret_block() -> Value {
    json!({ "statements": [{}], "terminator": { "kind": "ret" } })
}

fn run_raw(dir: &Dir, name: &str, text: &str, extra: &[&str]) -> Output {
    let cap = dir.write(name, text);
    let out = dir.path("Out.lean");
    let mut cmd = scaffold();
    cmd.arg("--capture").arg(&cap).arg("--out").arg(&out).args(extra);
    cmd.output().unwrap()
}

#[test]
fn schema_json_depth_and_body_field_validation_edges() {
    let dir = Dir::new("schema_edges");
    let out = dir.path("Out.lean");

    // Empty file, multi-value JSON, trailing garbage, and excessive nesting.
    let deep = format!("{}{}", "[".repeat(4097), "]".repeat(4097));
    for (idx, (text, pat)) in [
        ("", "no JSON value"),
        ("{} {}", "more than one JSON value"),
        ("{} @", "malformed capture"),
        (deep.as_str(), "nest more than 4096 deep"),
        (r#"{"schema_version":"5","program":{}}"#, "(missing)"),
        (r#"{"schema_version":5}"#, "capture has no `program` field"),
        (r#"{"schema_version":5,"program":{}}"#, "program has no `mir_profile_version`"),
        (r#"{"schema_version":5,"program":{"mir_profile_version":1,"bodies":{}}}"#, "not an array"),
    ]
    .iter()
    .enumerate()
    {
        let res = run_raw(&dir, &format!("top_{idx}.json"), text, &[]);
        assert_eq!(code(&res), Some(1), "{idx}: {}", stderr(&res));
        assert!(stderr(&res).contains(pat), "{idx}: {}", stderr(&res));
        assert!(!out.exists());
    }

    // String brackets do not count toward JSON depth limit.
    let s_br = format!("rust-path-v1::{}", "[".repeat(5000));
    let ok_br = cap_doc(1, vec![cap_body(&s_br, vec![], json!([ret_block()]), false)]);
    assert_eq!(code(&run_raw(&dir, "ok_br.json", &ok_br, &[])), Some(0));
    fs::remove_file(&out).unwrap();

    // Missing or wrong-typed body fields fail with exit 1 and no output.
    for (idx, body) in [
        json!({}),
        json!({"identity": 7}),
        json!({"identity": "a"}),
        json!({"identity": "a", "is_unsafe": "no"}),
        json!({"identity": "a", "is_unsafe": false, "arg_count": -1}),
        json!({"identity": "a", "is_unsafe": false, "arg_count": 1}),
        json!({"identity": "a", "is_unsafe": false, "arg_count": 1, "local_tys": []}),
        json!({"identity": "a", "is_unsafe": false, "arg_count": 1, "local_tys": [{}]}),
        json!({"identity": "a", "is_unsafe": false, "arg_count": 0, "local_tys": [{}]}),
        json!({
            "identity": "a", "is_unsafe": false, "arg_count": 0,
            "local_tys": [{}], "blocks": {}
        }),
    ]
    .into_iter()
    .enumerate()
    {
        let res = run_raw(&dir, &format!("bad_b_{idx}.json"), &cap_doc(1, vec![body]), &[]);
        assert_eq!(code(&res), Some(1), "{idx}: {}", stderr(&res));
        assert!(!out.exists(), "{idx}");
    }

    // Invalid types and invalid CFG terminators/blocks exit 1 without writing.
    for (idx, bad_ty) in [
        json!({}),
        json!({"kind": "bogus"}),
        json!({"kind": "int", "width": "u32", "signed": false}),
        json!({"kind": "int", "width": "i8", "signed": "yes"}),
        json!({"kind": "tuple"}),
        json!({"kind": "struct", "fields": []}),
        json!({"kind": "struct", "layout": {"id": 1, "size": 0, "align_log2": 0}}),
        json!({"kind": "ref", "mutability": "const", "pointee": {"kind": "unit"}}),
        json!({"kind": "array", "elem": {"kind": "unit"}}),
        json!({"kind": "enum", "id": 1, "tag_repr": {"kind": "bad"}}),
        json!({
            "kind": "enum", "id": 1, "discr_width": "i8", "discr_signed": false,
            "tag_repr": {"kind": "zero_sized"}, "discriminants": ["abc"]
        }),
        json!({"kind": "rec_adt"}),
        json!({"kind": "rec_self"}),
    ]
    .into_iter()
    .enumerate()
    {
        let b = cap_body("rust-path-v1::t", vec![bad_ty], json!([ret_block()]), false);
        let res = run_raw(&dir, &format!("bad_ty_{idx}.json"), &cap_doc(1, vec![b]), &[]);
        assert_eq!(code(&res), Some(1), "{idx}: {}", stderr(&res));
        assert!(!out.exists(), "{idx}");
    }

    for (idx, bad_blk) in [
        json!([{}]),
        json!([{"statements": []}]),
        json!([{"statements": [], "terminator": {}}]),
        json!([{"statements": [], "terminator": {"kind": "mystery"}}]),
        json!([{"statements": [], "terminator": {"kind": "goto", "block": 5}}]),
        json!([{"statements": [], "terminator": {"kind": "call"}}]),
        json!([{"statements": [], "terminator": {
            "kind": "switch_int", "otherwise": 0, "targets": [[1, "x"]]
        }}]),
    ]
    .into_iter()
    .enumerate()
    {
        let doc = cap_doc(1, vec![cap_body("rust-path-v1::c", vec![], bad_blk, false)]);
        let res = run_raw(&dir, &format!("bad_blk_{idx}.json"), &doc, &[]);
        assert_eq!(code(&res), Some(1), "{idx}: {}", stderr(&res));
        assert!(!out.exists(), "{idx}");
    }
}

#[test]
fn profile_v2_all_types_cfg_fuel_and_list_chunk_rendering() {
    let dir = Dir::new("types_v2");
    let tys = vec![
        json!({"kind": "bool"}),
        json!({"kind": "char"}),
        json!({"kind": "ordering"}),
        json!({"kind": "unit"}),
        json!({"kind": "never"}),
        json!({"kind": "str"}),
        json!({"kind": "int", "width": "i8", "signed": true}),
        json!({"kind": "int", "width": "i16", "signed": false}),
        json!({"kind": "int", "width": "i32", "signed": true}),
        json!({"kind": "int", "width": "i64", "signed": false}),
        json!({"kind": "int", "width": "i128", "signed": true}),
        json!({"kind": "overflow_pair", "width": "isize", "signed": false}),
        json!({"kind": "slice", "elem": {"kind": "bool"}}),
        json!({"kind": "vec", "elem": {"kind": "char"}}),
        json!({"kind": "box", "pointee": {"kind": "str"}}),
        json!({"kind": "range_to", "elem": {"kind": "int", "width": "i32", "signed": false}}),
        json!({"kind": "range_from", "elem": {"kind": "int", "width": "i32", "signed": false}}),
        json!({"kind": "range", "elem": {"kind": "int", "width": "i32", "signed": false}}),
        json!({"kind": "option", "elem": {"kind": "unit"}}),
        json!({"kind": "tuple", "fields": [{"kind": "bool"}, {"kind": "unit"}]}),
        json!({
            "kind": "struct",
            "layout": {"id": 9, "size": 4, "align_log2": 2, "field_offsets": [0]},
            "fields": [{"kind": "int", "width": "i32", "signed": true}]
        }),
        json!({"kind": "ref", "mutability": "shared", "pointee": {"kind": "bool"}}),
        json!({"kind": "raw_ptr", "mutability": "mut", "pointee": {"kind": "unit"}}),
        json!({"kind": "array", "elem": {"kind": "bool"}, "len": 3}),
        json!({
            "kind": "enum", "id": 4, "discr_width": "i8", "discr_signed": false,
            "tag_repr": {"kind": "zero_sized"}, "discriminants": ["0", "1"]
        }),
        json!({
            "kind": "enum", "id": 5, "discr_width": "i8", "discr_signed": true,
            "tag_repr": {"kind": "scalar", "width": "i8", "signed": true},
            "discriminants": ["0"]
        }),
        json!({"kind": "rec_adt", "id": 7, "defn": {"kind": "rec_self", "id": 7}}),
    ];

    // Acyclic 4-block CFG covering terminators (`4` stmts + `4` terms = `8`).
    let acyclic_blks = json!([
        {"statements": [{}], "terminator": {"kind": "goto", "block": 1}},
        {"statements": [], "terminator": {
            "kind": "switch_int", "otherwise": 2, "targets": [[0, 3]]
        }},
        {"statements": [{}], "terminator": {"kind": "core_call", "target": 3}},
        {"statements": [{}, {}], "terminator": {"kind": "call", "target": null}},
    ]);
    // Cyclic 2-block CFG omits `abbrev fuel`.
    let cyclic_blks = json!([
        {"statements": [{}], "terminator": {"kind": "assert", "target": 1}},
        {"statements": [{}], "terminator": {"kind": "drop", "target": 0}},
    ]);
    let div_blk = json!([{"statements": [], "terminator": {"kind": "unreachable"}}]);

    let doc = cap_doc(
        2,
        vec![
            cap_body("rust-path-v1::cyc", vec![], cyclic_blks, true),
            cap_body("rust-path-v1::all_tys_very_long_identity", tys, acyclic_blks, false),
            cap_body("rust-path-v1::div", vec![], div_blk, false),
        ],
    );
    let cap_p = dir.write("v2.json", &doc);
    let out_p = dir.path("V2.lean");
    let res = run(&[&PathBuf::from("--capture"), &cap_p, &PathBuf::from("--out"), &out_p]);
    assert_eq!(code(&res), Some(0), "{}", stderr(&res));

    let lean = fs::read_to_string(&out_p).unwrap();
    for needle in [
        "BodyStaticAdmittedV2",
        "SpecsV2",
        "BodyVerifiedV2",
        "body.isUnsafe = true",
        "body.isUnsafe = false",
        "MirTy.ordering",
        "MirTy.never",
        "(MirTy.tuple [(MirTy.int IntWidth.isize false), MirTy.bool])",
        "(MirTy.slice MirTy.bool)",
        "(MirTy.vec MirTy.char)",
        "(MirTy.box MirTy.str)",
        "(MirTy.rangeTo (MirTy.int IntWidth.i32 false))",
        "(MirTy.rangeFrom (MirTy.int IntWidth.i32 false))",
        "(MirTy.range (MirTy.int IntWidth.i32 false))",
        "(MirTy.option MirTy.unit)",
        "(MirTy.tuple [MirTy.bool, MirTy.unit])",
        "(MirTy.ref Mutability.shared MirTy.bool)",
        "(MirTy.array MirTy.bool 3)",
        "StructLayout.mk 9 4 2 [0]",
        "(MirTy.rawPtr Mutability.mut MirTy.unit)",
        "EnumTagRepr.zeroSized",
        "(EnumTagRepr.scalar IntWidth.i8 true)",
        "MirTy.recAdt 7 (MirTy.recSelf 7)",
        "_root_.List.append",
        "Trusted.MirAst.stringAppend",
        "abbrev fuel : Nat := 8",
    ] {
        assert!(lean.contains(needle), "missing `{needle}` in:\n{lean}");
    }
    let cyc_sec = lean.split("namespace b_cyc").nth(1).unwrap().split("end b_cyc").next().unwrap();
    assert!(!cyc_sec.contains("abbrev fuel"), "{cyc_sec}");

    // `--check` passes byte-identical output and flags subtle hand edits.
    assert_eq!(
        code(&run(&[&PathBuf::from("--capture"), &cap_p, &PathBuf::from("--check"), &out_p])),
        Some(0)
    );
    fs::write(&out_p, lean.replace("abbrev fuel : Nat := 8", "abbrev fuel : Nat := 9")).unwrap();
    assert_eq!(
        code(&run(&[&PathBuf::from("--capture"), &cap_p, &PathBuf::from("--check"), &out_p])),
        Some(1)
    );
}

#[test]
fn slug_collisions_doc_escaping_and_reserved_modules() {
    let dir = Dir::new("slug_mod");
    let out = dir.path("Out.lean");

    // Collisions, non-alnum fallback (`b_body`), and doc delimiter escaping.
    let doc = cap_doc(
        1,
        vec![
            cap_body("rust-path-v1::---", vec![], json!([ret_block()]), false),
            cap_body("rust-path-v1::a_b_1", vec![], json!([ret_block()]), false),
            cap_body("rust-path-v1::a::b", vec![], json!([ret_block()]), false),
            cap_body("rust-path-v1::a_b", vec![], json!([ret_block()]), false),
            cap_body("raw/`x`/-*/-/\u{00e9}", vec![], json!([ret_block()]), false),
        ],
    );
    let cap_p = dir.write("slugs.json", &doc);
    let res = run(&[&PathBuf::from("--capture"), &cap_p, &PathBuf::from("--out"), &out]);
    assert_eq!(code(&res), Some(0), "{}", stderr(&res));
    let lean = fs::read_to_string(&out).unwrap();
    for needle in [
        "namespace b_body",
        "namespace b_a_b_2",
        "namespace b_a_b_3",
        "namespace b_a_b_1",
        "h_a_b_2",
        "h_a_b_3",
        "raw/'x'/ -*/ - /\\u{e9}",
        "h_body,\n    h_a_b_1,\n    h_a_b_2,\n    h_a_b_3,\n    h_raw_x",
    ] {
        assert!(lean.contains(needle), "missing `{needle}` in:\n{lean}");
    }

    // All 10 reserved module roots (bare and dotted) fail with exit 2.
    let bad_out = dir.path("Blocked.lean");
    for root in [
        "Captured",
        "Expected",
        "Trusted",
        "Anneal",
        "Init",
        "Std",
        "Lean",
        "Lake",
        "TrustedBoundary",
        "SpecPreflight",
    ] {
        for name in [root.to_owned(), format!("{root}.Sub")] {
            let r = run(&[
                &PathBuf::from("--capture"),
                &cap_p,
                &PathBuf::from("--out"),
                &bad_out,
                &PathBuf::from("--module"),
                &PathBuf::from(&name),
            ]);
            assert_eq!(code(&r), Some(2), "{name}: {}", stderr(&r));
            assert!(stderr(&r).contains("reserved Lean module name"), "{name}");
            assert!(!bad_out.exists());
        }
    }
}

#[test]
fn cli_flag_usage_aliases_and_fs_safety_edges() {
    let dir = Dir::new("fs_edges");
    let good = dir.write("good.json", &capture(&["rust-path-v1::a"]));
    let out = dir.path("Out.lean");

    // Empty args and unknown flags exit 2 without writing.
    let empty = scaffold().output().unwrap();
    assert_eq!(code(&empty), Some(2));
    assert!(stderr(&empty).contains("--capture is required"));

    for bad_arg in ["--version", "unexpected"] {
        let r = run(&[&PathBuf::from(bad_arg)]);
        assert_eq!(code(&r), Some(2), "{bad_arg}");
        assert!(stderr(&r).contains("unknown argument"), "{bad_arg}: {}", stderr(&r));
    }

    // Subdirectory `./hl.json` hard-link spelling still aliases `--capture`.
    let sub = dir.path("sub");
    fs::create_dir(&sub).unwrap();
    let sub_link = sub.join("hl.json");
    fs::hard_link(&good, &sub_link).unwrap();
    let dot_hl = sub.join(".").join("hl.json");
    let alias = run(&[&PathBuf::from("--capture"), &good, &PathBuf::from("--out"), &dot_hl]);
    assert_eq!(code(&alias), Some(2));
    assert!(stderr(&alias).contains("names the --capture file"), "{}", stderr(&alias));

    // Non-regular `--out` and `--check` directory targets fail with exit 2.
    for flag in ["--out", "--check"] {
        let r_dir = run(&[&PathBuf::from("--capture"), &good, &PathBuf::from(flag), &sub]);
        assert_eq!(code(&r_dir), Some(2), "{flag}");
        assert!(stderr(&r_dir).contains("is not a regular file"), "{flag}: {}", stderr(&r_dir));
    }

    // Missing capture input exits 2 with `does not exist`, leaving no output.
    let missing_in = dir.path("missing_in.json");
    let r_miss = run(&[&PathBuf::from("--capture"), &missing_in, &PathBuf::from("--out"), &out]);
    assert_eq!(code(&r_miss), Some(2));
    assert!(stderr(&r_miss).contains("does not exist"), "{}", stderr(&r_miss));
    assert!(!out.exists());

    // Output inside a symlinked parent dir works atomically without temps.
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let real_d = dir.path("real_out_dir");
        fs::create_dir(&real_d).unwrap();
        let sym_d = dir.path("sym_out_dir");
        symlink(&real_d, &sym_d).unwrap();
        let sym_out = sym_d.join("Out.lean");
        let r_sym = run(&[&PathBuf::from("--capture"), &good, &PathBuf::from("--out"), &sym_out]);
        assert_eq!(code(&r_sym), Some(0), "{}", stderr(&r_sym));
        assert!(real_d.join("Out.lean").is_file());
        assert!(!fs::read_dir(&real_d).unwrap().any(|e| e
            .unwrap()
            .file_name()
            .to_string_lossy()
            .contains(".tmp-")));
    }
}
