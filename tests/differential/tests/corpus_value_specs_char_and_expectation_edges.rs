// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust edge tests for differential corpus `char` parsing,
//! `RawValueSpec` variants, manifest header/expectation cross-checks, and
//! path confinement in `anneal_differential_tests::corpus`.

#![forbid(unsafe_code)]

use std::{fs, path::Path};

use anneal_differential_tests::{
    corpus::{load_manifest, parse_char_spec, parse_manifest_str},
    verdict::{Expectation, ExpectedMiriOutcome, IntKind, MirValue, OrderingKind},
};

fn setup_corpus_dir() -> (tempfile::TempDir, std::path::PathBuf, std::path::PathBuf) {
    let dir = tempfile::tempdir().expect("create corpus tempdir");
    let base = fs::canonicalize(dir.path()).expect("canonicalize tempdir");
    let src_dir = base.join("src");
    fs::create_dir_all(&src_dir).expect("create src dir");
    fs::write(src_dir.join("a.rs"), "pub fn f() -> u32 { 1 }\n").expect("write fixture");
    let manifest_path = base.join("manifest.toml");
    (dir, base, manifest_path)
}

fn parse_single_case_err(body: &str, manifest_path: &Path, root: &Path) -> String {
    let doc = format!(
        "schema_version = 1\nmir_dialect = \"profile_v1\"\n[[case]]\nid = \"c1\"\n\
         source = \"src/a.rs\"\nfunction = \"f\"\ncategory = \"cat\"\n{body}\n"
    );
    parse_manifest_str(&doc, manifest_path, root).expect_err("expected manifest rejection")
}

#[test]
fn parse_char_spec_accepts_scalars_and_rejects_surrogates_and_multi_char() {
    assert_eq!(parse_char_spec("a"), Ok('a'));
    assert_eq!(parse_char_spec("\u{03BB}"), Ok('\u{03BB}'));
    assert_eq!(parse_char_spec("U+1F980"), Ok('\u{1F980}'));
    assert_eq!(parse_char_spec("0x0041"), Ok('A'));
    assert_eq!(parse_char_spec("U+10FFFF"), Ok('\u{10FFFF}'));

    for empty_or_multi in ["", "ab", "\u{03BB}x"] {
        let err = parse_char_spec(empty_or_multi).expect_err("must reject non-single char");
        assert!(err.contains("expected single char or U+XXXX"), "{empty_or_multi:?}: {err}");
    }

    for non_scalar in ["U+D800", "0xDFFF", "U+110000"] {
        let err = parse_char_spec(non_scalar).expect_err("must reject non-scalar codepoint");
        assert!(err.contains("is not a Unicode scalar value"), "{non_scalar:?}: {err}");
    }

    for bad_hex in ["U+ZZZZ", "0x", "U+-1"] {
        let err = parse_char_spec(bad_hex).expect_err("must reject malformed hex");
        assert!(err.contains("invalid Unicode scalar"), "{bad_hex:?}: {err}");
    }
}

fn assert_bad_arg(args: &str, needle: &str, mf: &Path, root: &Path) {
    let snippet = format!(
        "expected = \"pass\"\nargs = [{{ {args} }}]\nexpected_return = {{ kind = \"unit\" }}"
    );
    let err = parse_single_case_err(&snippet, mf, root);
    assert!(err.contains(needle), "expected {needle:?}, got: {err}");
}

#[test]
fn manifest_value_specs_cover_bool_char_ordering_overflow_enum_and_unknown() {
    let (_dir, base, mf) = setup_corpus_dir();

    let ok_doc = r#"
schema_version = 1
mir_dialect = "profile_v1"

[[case]]
id = "all_args"
source = "src/a.rs"
function = "f"
category = "values"
expected = "pass"
args = [
  { kind = "bool", value = " true " },
  { kind = "bool", value = "false" },
  { kind = "char", value = "U+1F980" },
  { kind = "char", value = "\u03BB" },
  { kind = "ordering", value = "less" },
  { kind = "ordering", value = " Equal " },
  { kind = "ordering", value = "GREATER" },
  { kind = "overflow_pair", int_kind = "i8", int_value = "-128", overflow = true },
  { kind = "enum", enum_type = "My_Enum", variant = "Var_1", variant_index = 2 },
  { kind = "unit" },
]
expected_return = { kind = "i8", value = "-1" }
"#;
    let parsed = parse_manifest_str(ok_doc, &mf, &base).expect("valid value specs must parse");
    assert_eq!(parsed.cases.len(), 1);
    let case = &parsed.cases[0];
    assert_eq!(case.fuel, 500);
    assert_eq!(
        case.args,
        vec![
            MirValue::Bool { value: true },
            MirValue::Bool { value: false },
            MirValue::Char { scalar: 0x1F980 },
            MirValue::Char { scalar: 0x03BB },
            MirValue::Ordering { value: OrderingKind::Less },
            MirValue::Ordering { value: OrderingKind::Equal },
            MirValue::Ordering { value: OrderingKind::Greater },
            MirValue::OverflowPair { int_kind: IntKind::I8, bits: 128, overflow: true },
            MirValue::Enum {
                enum_type: "My_Enum".to_owned(),
                variant: "Var_1".to_owned(),
                variant_index: 2,
            },
            MirValue::Unit,
        ]
    );
    assert_eq!(case.expected_return, Some(MirValue::Int { int_kind: IntKind::I8, bits: 255 }));

    let bad_specs = [
        ("kind = \"bool\"", "bool value missing `value` field"),
        ("kind = \"bool\", value = \"yes\"", "invalid bool value"),
        ("kind = \"char\"", "char value missing `value` field"),
        ("kind = \"char\", value = \"U+D800\"", "is not a Unicode scalar value"),
        ("kind = \"ordering\"", "ordering value missing `value` field"),
        ("kind = \"ordering\", value = \"lt\"", "invalid Ordering value"),
        (
            "kind = \"overflow_pair\", int_value = \"1\", overflow = false",
            "overflow_pair missing `int_kind`",
        ),
        (
            "kind = \"overflow_pair\", int_kind = \"u8\", overflow = false",
            "overflow_pair missing `int_value`",
        ),
        (
            "kind = \"overflow_pair\", int_kind = \"u8\", int_value = \"1\"",
            "overflow_pair missing `overflow`",
        ),
        (
            "kind = \"overflow_pair\", int_kind = \"u8\", int_value = \"256\", overflow = true",
            "exceeds u8 max",
        ),
        ("kind = \"enum\", variant = \"A\", variant_index = 0", "enum missing `enum_type`"),
        ("kind = \"enum\", enum_type = \"E\", variant_index = 0", "enum missing `variant`"),
        ("kind = \"enum\", enum_type = \"E\", variant = \"A\"", "enum missing `variant_index`"),
        (
            "kind = \"enum\", enum_type = \"E\", variant = \"  \", variant_index = 0",
            "enum `variant` must not be empty",
        ),
        (
            "kind = \"enum\", enum_type = \"Bad-Enum\", variant = \"A\", variant_index = 0",
            "invalid identifier",
        ),
        (
            "kind = \"enum\", enum_type = \"E\", variant = \"Bad:Var\", variant_index = 0",
            "invalid identifier",
        ),
        ("kind = \"f32\", value = \"1\"", "unknown integer kind"),
        ("kind = \"u32\"", "u32 value missing `value` field"),
    ];

    for (args, needle) in bad_specs {
        assert_bad_arg(args, needle, &mf, &base);
    }
}

#[test]
fn manifest_header_fuel_and_expectation_cross_checks_fail_closed() {
    let (_dir, base, mf) = setup_corpus_dir();

    let valid_doc = r#"
schema_version = 1
mir_dialect = "profile_v1"

[[case]]
id = "c_pass"
source = "src/a.rs"
function = "f"
category = "arith"
expected = "pass"
expected_return = { kind = "unit" }

[[case]]
id = "c_ub"
source = "src/a.rs"
function = "f"
category = "ub"
expected = "ub"
miri_ub_contains = "shift overflow"
fuel = 250

[[case]]
id = "c_unsup"
source = "src/a.rs"
function = "f"
category = "ctrl"
expected = "unsupported_control"
expected_miri = "panic"
"#;
    let parsed = parse_manifest_str(valid_doc, &mf, &base).expect("valid multi-case manifest");
    assert_eq!(parsed.cases.len(), 3);
    assert_eq!(parsed.cases[0].expected, Expectation::Pass);
    assert_eq!(parsed.cases[0].fuel, 500);
    assert_eq!(parsed.cases[1].expected, Expectation::Ub);
    assert_eq!(parsed.cases[1].fuel, 250);
    assert_eq!(parsed.cases[2].expected, Expectation::UnsupportedControl);
    assert_eq!(parsed.cases[2].expected_miri, Some(ExpectedMiriOutcome::Panic));

    let bad_headers = [
        (
            "schema_version = 2\nmir_dialect = \"profile_v1\"\n[[case]]\nid = \"c\"\n\
             source = \"src/a.rs\"\nfunction = \"f\"\ncategory = \"a\"\n\
             expected = \"pass\"\nexpected_return = { kind = \"unit\" }\n",
            "unsupported manifest schema_version 2",
        ),
        (
            "schema_version = 1\nmir_dialect = \"profile_v2\"\n[[case]]\nid = \"c\"\n\
             source = \"src/a.rs\"\nfunction = \"f\"\ncategory = \"a\"\n\
             expected = \"pass\"\nexpected_return = { kind = \"unit\" }\n",
            "unsupported mir_dialect",
        ),
        (
            "schema_version = 1\nmir_dialect = \"profile_v1\"\n",
            "must declare at least one [[case]]",
        ),
    ];
    for (doc, needle) in bad_headers {
        let err = parse_manifest_str(doc, &mf, &base).expect_err("header must fail closed");
        assert!(err.contains(needle), "expected {needle:?}, got: {err}");
    }

    let bad_cross = [
        (
            "expected = \"pass\"\nfuel = 0\nexpected_return = { kind = \"unit\" }",
            "fuel must be > 0",
        ),
        ("expected = \"pass\"", "expected = \"pass\" requires `expected_return`"),
        (
            "expected = \"pass\"\nmiri_ub_contains = \"ub\"\n\
             expected_return = { kind = \"unit\" }",
            "non-UB case must not set `miri_ub_contains`",
        ),
        (
            "expected = \"pass\"\nexpected_miri = \"returned\"\n\
             expected_return = { kind = \"unit\" }",
            "only supported on `unsupported_control`",
        ),
        (
            "expected = \"ub\"\nmiri_ub_contains = \"ub\"\n\
             expected_return = { kind = \"unit\" }",
            "expected = \"ub\" forbids `expected_return`",
        ),
        (
            "expected = \"ub\"\nmiri_ub_contains = \"ub\"\nexpected_miri = \"ub\"",
            "only supported on `unsupported_control`",
        ),
        (
            "expected = \"unsupported_control\"\nexpected_miri = \"returned\"\n\
             expected_return = { kind = \"unit\" }",
            "forbids `expected_return`",
        ),
        (
            "expected = \"unsupported_control\"\nexpected_miri = \"returned\"\n\
             miri_ub_contains = \"ub\"",
            "forbids `miri_ub_contains`",
        ),
    ];
    for (snippet, needle) in bad_cross {
        let err = parse_single_case_err(snippet, &mf, &base);
        assert!(err.contains(needle), "expected {needle:?}, got: {err}");
    }
}

#[test]
fn source_path_confinement_and_manifest_symlink_rejections() {
    let (_dir, base, mf) = setup_corpus_dir();

    for bad_src in ["", "/etc/passwd"] {
        let doc = format!(
            "schema_version = 1\nmir_dialect = \"profile_v1\"\n[[case]]\nid = \"c1\"\n\
             source = {bad_src:?}\nfunction = \"f\"\ncategory = \"cat\"\n\
             expected = \"pass\"\nexpected_return = {{ kind = \"unit\" }}\n"
        );
        let err = parse_manifest_str(&doc, &mf, &base).expect_err("must reject non-rel source");
        assert!(err.contains("must be non-empty relative path"), "{bad_src:?}: {err}");
    }

    let curdir_doc = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "c1"
source = "./src/a.rs"
function = "f"
category = "cat"
expected = "pass"
expected_return = { kind = "unit" }
"#;
    let cur_err = parse_manifest_str(curdir_doc, &mf, &base).expect_err("must reject ./");
    assert!(cur_err.contains("disallowed path component"), "{cur_err}");

    let valid_doc = r#"
schema_version = 1
mir_dialect = "profile_v1"
[[case]]
id = "c1"
source = "src/a.rs"
function = "f"
category = "cat"
expected = "pass"
expected_return = { kind = "unit" }
"#;
    fs::write(&mf, valid_doc).expect("write manifest");
    let loaded = load_manifest(&mf).expect("load clean manifest");
    assert_eq!(loaded.root_dir, base);

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let outside = tempfile::tempdir().expect("create outside tempdir");
        let outside_canon = fs::canonicalize(outside.path()).expect("canonicalize outside");
        let outside_rs = outside_canon.join("ext.rs");
        fs::write(&outside_rs, "pub fn f() -> u32 { 2 }\n").expect("write outside rs");

        let sym_file = base.join("sym_file.rs");
        symlink(&outside_rs, &sym_file).expect("symlink file");
        let sym_file_doc = valid_doc.replace("src/a.rs", "sym_file.rs");
        let sf_err = parse_manifest_str(&sym_file_doc, &mf, &base).expect_err("reject sym file");
        assert!(sf_err.contains("symlink forbidden in corpus source path"), "{sf_err}");

        let sym_dir = base.join("sym_dir");
        symlink(&outside_canon, &sym_dir).expect("symlink dir");
        let sym_dir_doc = valid_doc.replace("src/a.rs", "sym_dir/ext.rs");
        let sd_err = parse_manifest_str(&sym_dir_doc, &mf, &base).expect_err("reject sym dir");
        assert!(sd_err.contains("symlink forbidden in corpus source path"), "{sd_err}");

        let sym_mf = base.join("sym_manifest.toml");
        symlink(&mf, &sym_mf).expect("symlink manifest");
        let mf_err = load_manifest(&sym_mf).expect_err("reject symlink manifest");
        assert!(mf_err.contains("manifest path must not be a symlink"), "{mf_err}");
    }
}
