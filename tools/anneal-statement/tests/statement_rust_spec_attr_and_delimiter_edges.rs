// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use anneal_statement::{
    ProvenanceLabel, rust_spec::extract_rust_surface_specs, schema::RustSurfaceSpec,
};

fn scan(src: &str) -> Vec<RustSurfaceSpec> {
    extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound)
}

#[test]
fn truncated_eof_inputs_do_not_panic() {
    let cases = [
        "#!",
        "pub",
        "#[anneal::pure] pub",
        "#[anneal::pure] pub ",
        "impl Foo",
        "impl ",
        "impl -",
        "#[anneal::pure] fn ",
        "#[anneal::pure] fn f()",
        "/",
        "// eof",
        "/*",
        "/* a",
        "/* /",
        "/* *",
        "\"unclosed",
    ];
    for input in cases {
        let specs = scan(input);
        assert!(specs.is_empty(), "expected no specs for truncated input: {input:?}");
    }
}

#[test]
fn non_hash_bracket_prefix_is_not_treated_as_attribute() {
    let src = "\
x[anneal::pure] fn fake() {}
#[anneal::pure] x[0] fn dropped_after_non_attr() {}
#[anneal::pure] fn real() {}
";
    let specs = scan(src);
    assert_eq!(specs.len(), 1);
    assert_eq!(specs[0].item_name, "real");
    assert_eq!(specs[0].attributes, vec!["#[anneal::pure]"]);
}

#[test]
fn nested_fn_inside_mod_preserves_enclosing_module_context() {
    let src = "\
mod m {
    fn helper() {}
    #[anneal::pure]
    fn target() {}
}
pub (crate) mod scoped {
    #[anneal::pure]
    fn inside() {}
}
";
    let specs = scan(src);
    assert_eq!(specs.len(), 2);
    assert_eq!(specs[0].item_name, "target");
    assert_eq!(specs[0].context.as_deref(), Some("mod m"));
    assert_eq!(specs[0].ordinal, 0);
    assert_eq!(specs[1].item_name, "inside");
    assert_eq!(specs[1].context.as_deref(), Some("mod scoped"));
    assert_eq!(specs[1].ordinal, 0);
}

#[test]
fn duplicate_fn_names_across_sibling_modules_increment_ordinal() {
    let src = "\
mod a {
    #[anneal::pure]
    fn dup() {}
}
mod b {
    #[anneal::pure]
    fn dup() {}
}
mod c {
    #[anneal::pure]
    fn dup() {}
}
";
    let specs = scan(src);
    assert_eq!(specs.len(), 3);
    assert_eq!(specs[0].context.as_deref(), Some("mod a"));
    assert_eq!(specs[0].ordinal, 0);
    assert_eq!(specs[1].context.as_deref(), Some("mod b"));
    assert_eq!(specs[1].ordinal, 1);
    assert_eq!(specs[2].context.as_deref(), Some("mod c"));
    assert_eq!(specs[2].ordinal, 2);
}

#[test]
fn cfg_attr_extra_top_level_arg_after_brackets_or_braces_is_rejected() {
    let bracket_src = "#[cfg_attr(anneal, anneal::spec([1]), ())] fn bad_bracket() {}\n";
    assert!(scan(bracket_src).is_empty());

    let brace_src = "#[cfg_attr(anneal, anneal::spec({1}), ())] fn bad_brace() {}\n";
    assert!(scan(brace_src).is_empty());

    let double_comma_src = "#[cfg_attr(anneal, anneal::pure,,)] fn bad_double_comma() {}\n";
    assert!(scan(double_comma_src).is_empty());
}

#[test]
fn cfg_attr_trailing_comma_and_comment_whitespace_are_accepted() {
    let src = "\
#[cfg_attr(anneal, anneal::pure,)]
fn trailing_comma_ok() {}

#[cfg_attr(/* c */ anneal, anneal::pure)]
fn comment_ws_ok() {}
";
    let specs = scan(src);
    assert_eq!(specs.len(), 2);
    assert_eq!(specs[0].item_name, "trailing_comma_ok");
    assert_eq!(specs[0].attributes, vec!["#[cfg_attr(anneal, anneal::pure,)]"]);
    assert_eq!(specs[1].item_name, "comment_ws_ok");
    assert_eq!(specs[1].attributes, vec!["#[cfg_attr(/* c */ anneal, anneal::pure)]"]);
}

#[test]
fn pub_and_pub_crate_with_intervening_whitespace_extract_cleanly() {
    let src = "\
#[anneal::pure]
pub (crate)
fn spaced_vis() {}

#[anneal::pure]
pub
fn plain_pub() {}

#[anneal::pure]
pub /* vis */ (crate) fn comment_vis() {}
";
    let specs = scan(src);
    assert_eq!(specs.len(), 3);
    assert_eq!(specs[0].item_name, "spaced_vis");
    assert_eq!(specs[0].attributes, vec!["#[anneal::pure]"]);
    assert_eq!(specs[0].rust_code_lines, 2);
    assert_eq!(specs[1].item_name, "plain_pub");
    assert_eq!(specs[1].attributes, vec!["#[anneal::pure]"]);
    assert_eq!(specs[1].rust_code_lines, 2);
    assert_eq!(specs[2].item_name, "comment_vis");
    assert_eq!(specs[2].attributes, vec!["#[anneal::pure]"]);
}

#[test]
fn multiline_semicolon_fn_declaration_counts_all_lines_through_semicolon() {
    let src = "\
#[anneal::pure]
fn decl(
)
;
#[anneal::pure]
fn after_decl() {}
";
    let specs = scan(src);
    assert_eq!(specs.len(), 2);
    assert_eq!(specs[0].item_name, "decl");
    assert_eq!(specs[0].rust_code_lines, 3);
    assert_eq!(specs[1].item_name, "after_decl");
    assert_eq!(specs[1].rust_code_lines, 1);
}

#[test]
fn nested_block_comments_keep_inner_attributed_items_hidden() {
    let src = "\
/*  /* */ */
#[anneal::pure]
fn after_nested_comment() {}
/* /* */ #[anneal::pure] fn hidden_in_comment() {} */
// line comment before item
#[anneal::pure]
fn outside_comment() {}
";
    let specs = scan(src);
    assert_eq!(specs.len(), 2);
    assert_eq!(specs[0].item_name, "after_nested_comment");
    assert_eq!(specs[1].item_name, "outside_comment");
}

#[test]
fn escaped_quotes_and_escapes_in_strings_do_not_corrupt_following_items() {
    let src = "\
const A: &str = \"\\a\";
#[anneal::pure]
fn after_escaped_char() {}

const B: &str = \"\\\"\";
#[anneal::pure]
fn after_escaped_quote() {}
";
    let specs = scan(src);
    assert_eq!(specs.len(), 2);
    assert_eq!(specs[0].item_name, "after_escaped_char");
    assert_eq!(specs[1].item_name, "after_escaped_quote");
}
