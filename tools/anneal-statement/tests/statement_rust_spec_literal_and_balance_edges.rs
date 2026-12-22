// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `anneal_statement::rust_spec` literal scanning and
//! balanced delimiter helpers.

#![forbid(unsafe_code)]

use anneal_statement::{ProvenanceLabel, rust_spec::extract_rust_surface_specs};

fn extract(src: &str) -> Vec<(String, usize, usize)> {
    extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound)
        .into_iter()
        .map(|s| (s.item_name, s.spec_lines, s.rust_code_lines))
        .collect()
}

#[test]
fn eof_and_truncated_literals_and_delimiters_do_not_panic() {
    let cases = [
        "",
        "r",
        "r#",
        "r#\"unclosed",
        "r#\"x\"",
        "r#\"x\"#",
        "r##\"x\"#",
        "b",
        "c",
        "br",
        "cr",
        "br#",
        "cr#\"unclosed",
        "b\"",
        "c\"",
        "bx",
        "cx",
        "'",
        "'a",
        "'\\",
        "'\\x",
        "b'",
        "b'a",
        "b'\\",
        "\"unclosed",
        "\"\\",
        "#[anneal::pure",
        "#![anneal::pure",
        "#[anneal::pure] pub (",
        "#[anneal::pure] fn f(",
        "#[anneal::pure] fn f() {",
    ];
    for src in cases {
        assert!(extract(src).is_empty(), "expected no specs for {src:?}");
    }
}

#[test]
fn raw_byte_and_c_strings_mask_fake_attrs_and_match_exact_hash_counts() {
    let src = concat_safe_test_strings();
    let got = extract(&src);
    let names: Vec<&str> = got.iter().map(|(n, _, _)| n.as_str()).collect();
    assert_eq!(
        names,
        vec![
            "after_strings",
            "after_idents",
            "after_extra_hash",
            "after_r1",
            "after_r2",
            "after_bc",
            "after_offset_b",
            "after_raw_bs",
            "after_br_bs",
            "after_raw_q",
        ]
    );
}

fn concat_safe_test_strings() -> String {
    [
        r###"const R0: &str = r"#[anneal::pure] fn fake0() {}";"###,
        r###"const R1: &str = r#"#[anneal::pure] fn fake1() {}"#;"###,
        r###"const R2: &str = r##"r#"inner"# #[anneal::pure] fn fake2() {}"##;"###,
        r###"const BR1: &[u8] = br#"#[anneal::pure] fn fake3() {}"#;"###,
        r###"const CR1: &core::ffi::CStr = cr#"#[anneal::pure] fn fake4() {}"#;"###,
        r###"const B0: &[u8] = b"#[anneal::pure] fn fake5() {}";"###,
        r###"const C0: &core::ffi::CStr = c"#[anneal::pure] fn fake6() {}";"###,
        "#[anneal::pure]\nfn after_strings() {}",
        "let b = 1; let c = 1; let r = 1; let br = 1; let cr = 1;",
        "#[anneal::pure]\nfn after_idents() {}",
        r###"fn m_extra() { m!(r#"x"##); }"###,
        "#[anneal::pure]\nfn after_extra_hash() {}",
        r###"const ADJ1: &str = r#"x"#[anneal::pure] fn fake_adj1() {}"###,
        r###"const ADJ2: &str = r##"x"##[anneal::pure] fn fake_adj2() {}"###,
        r###"const S1: &str = r#"x"#; #[anneal::pure] fn after_r1() {}"###,
        r###"const S2: &str = r##"x"##; #[anneal::pure] fn after_r2() {}"###,
        r#"const B1: &[u8] = b"x"; const C1: &core::ffi::CStr = c"x";"#,
        "#[anneal::pure] fn after_bc() {}",
        "const OB: &[u8] = b\"#[anneal::pure] fn fake_ob() {}\";",
        "#[anneal::pure] fn after_offset_b() {}",
        r###"const RAW_BS: &str = r#"\"#; #[anneal::pure] fn after_raw_bs() {}"###,
        r###"const BR_BS: &[u8] = br#"\"#; #[anneal::pure] fn after_br_bs() {}"###,
        r###"const RQ: &str = r#"prefix " #[anneal::pure] fn fake_q() {} "#;"###,
        "#[anneal::pure]\nfn after_raw_q() {}",
    ]
    .join("\n")
}

#[test]
fn char_literals_byte_chars_and_lifetimes_do_not_desync_scanner() {
    // Exercise index-0 and offset char literals for boundary arithmetic edges.
    assert!(extract("'\"'").is_empty());
    assert!(extract("''").is_empty());
    assert!(extract("  '\"'").is_empty());

    let src = [
        "const Q: char = '\"'; #[anneal::pure] fn after_quote_char() {}",
        "const E1: char = '\\''; #[anneal::pure] fn after_esc_sq() {}",
        "const E2: char = '\\\"'; #[anneal::pure] fn after_esc_dq() {}",
        "const E3: char = '\\\\'; #[anneal::pure] fn after_esc_bs() {}",
        "const BSQ: u8 = b'\\''; #[anneal::pure] fn after_byte_sq() {}",
        "const BDQ: u8 = b'\"'; #[anneal::pure] fn after_byte_dq() {}",
        "fn lt1<'a>(x: &'a u8) -> &'a u8 { x }",
        "#[anneal::pure] fn after_lt1() {}",
        "fn lt2<'b>(x: &'b u8) -> &'b u8 { x }",
    ]
    .join("\n");
    let got = extract(&src);
    let names: Vec<&str> = got.iter().map(|(n, _, _)| n.as_str()).collect();
    assert_eq!(
        names,
        vec![
            "after_quote_char",
            "after_esc_sq",
            "after_esc_dq",
            "after_esc_bs",
            "after_byte_sq",
            "after_byte_dq",
            "after_lt1",
        ]
    );
}

#[test]
fn scan_balanced_handles_nesting_strings_comments_and_unclosed_delims() {
    let src = [
        "#![allow(dead_code)]",
        r#"#[anneal::spec(ensures(arr[0] == 1 && s == "]#[anneal::pure]"))]"#,
        "fn nested_bracket_and_str(arr: &[u8; 1], s: &str) {}",
        "#[anneal::spec(ensures(c == ']' /* ] */))]",
        "fn bracket_in_char_and_comment(c: char) {}",
        r#"#[cfg_attr(anneal, anneal::spec(ensures(m(")"))))]"#,
        "pub(crate) fn cfg_paren_str() {}",
        "#[anneal::pure]",
        "pub(in crate::inner) fn vis_paren() {",
        "    {",
        "        let _ = \"}\";",
        "        /* } */",
        "    }",
        "}",
        "// Trailing unclosed attribute must not panic or extract.",
        "#[anneal::pure",
        "fn unclosed_attr_ignored() {}",
    ]
    .join("\n");

    let got = extract(&src);
    assert_eq!(
        got,
        vec![
            ("nested_bracket_and_str".into(), 1, 1),
            ("bracket_in_char_and_comment".into(), 1, 1),
            ("cfg_paren_str".into(), 1, 1),
            ("vis_paren".into(), 1, 6),
        ]
    );
}
