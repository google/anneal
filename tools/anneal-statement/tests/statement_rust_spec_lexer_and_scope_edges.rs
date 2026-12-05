// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_statement::rust_spec`
//! (`extract_rust_surface_specs`): inner/outer attributes, visibility
//! qualifiers, `impl`/`mod` scope headers, `cfg_attr` comma splitting and
//! validation, function signature scanning, and nested block-comment, string,
//! raw-string, and char literal skipping.

#![forbid(unsafe_code)]

use anneal_statement::{
    ProvenanceLabel, rust_spec::extract_rust_surface_specs, schema::RustSurfaceSpec,
};

fn scan(src: &str) -> Vec<RustSurfaceSpec> {
    extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::Receipt)
}

fn names(specs: &[RustSurfaceSpec]) -> Vec<&str> {
    specs.iter().map(|s| s.item_name.as_str()).collect()
}

#[test]
fn inner_outer_attrs_visibility_and_scope_headers() {
    // Inner `#![...]` preserves `at_item_start` for `pub(crate) mod`.
    let src_inner = "\
#![allow(unused)]
pub(crate) mod m_inner {
    #[anneal::pure]
    fn f_inner() {}
}
#![cfg_attr(anneal, ignore)]
#[anneal::pure]
fn after_cfg_inner() {}
";
    let sp_inner = scan(src_inner);
    assert_eq!(names(&sp_inner), ["f_inner", "after_cfg_inner"]);
    assert_eq!(sp_inner[0].context.as_deref(), Some("mod m_inner"));
    assert_eq!(sp_inner[1].context, None);

    // Visibility qualifiers after `#[anneal::...]` attach to `mod` and `fn`.
    let src_vis = "\
#[anneal::pure]
pub(crate) mod m_vis {
    #[anneal::pure]
    pub fn f_pub() {}
    #[anneal::pure]
    pub(crate) unsafe fn f_pub_unsafe() {}
    #[anneal::spec(requires(true))]
    pub(in super) fn f_pub_in() {}
}
";
    let sp_vis = scan(src_vis);
    assert_eq!(names(&sp_vis), ["f_pub", "f_pub_unsafe", "f_pub_in"]);
    for s in &sp_vis {
        assert_eq!(s.context.as_deref(), Some("mod m_vis"), "{}", s.item_name);
    }
    assert_eq!(sp_vis[2].attributes, ["#[anneal::spec(requires(true))]"]);

    // Scope header termination on `;`, stray `}` at depth 0, and `(...)`.
    let src_scope = "\
mod broken;
#[anneal::pure]
fn after_mod_semi() {}
fn wrap() {
    { impl Incomplete }
    mod real_mod {
        #[anneal::pure]
        fn inside_real_mod() {}
    }
}
impl Foo where T: Fn(mac!(a; b)) -> Bar {
    #[anneal::pure]
    fn in_paren_impl() {}
}
";
    let sp_scope = scan(src_scope);
    assert_eq!(names(&sp_scope), ["after_mod_semi", "inside_real_mod", "in_paren_impl"]);
    assert_eq!(sp_scope[0].context, None);
    assert_eq!(sp_scope[1].context.as_deref(), Some("mod real_mod"));
    assert_eq!(sp_scope[2].context.as_deref(), Some("impl Foo where T: Fn(mac!(a; b)) -> Bar"));

    // Bare `#`, `pub`, and `extern` at EOF must not panic or emit items.
    let sp_eof = scan("#[anneal::pure] fn before_eof() {}\n#");
    assert_eq!(names(&sp_eof), ["before_eof"]);
    assert!(scan("#[anneal::pure] pub").is_empty());
    assert!(scan("#[anneal::pure] extern").is_empty());
}

#[test]
fn cfg_attr_comma_splitting_and_meta_validation() {
    let valid_src = "\
#[cfg_attr(anneal, anneal::pure)]
fn f_no_trail() {}
#[cfg_attr(anneal, anneal::pure,)]
fn f_trail() {}
#[cfg_attr(anneal, anneal::spec(x),)]
fn f_paren_trail() {}
";
    let sp_ok = scan(valid_src);
    assert_eq!(names(&sp_ok), ["f_no_trail", "f_trail", "f_paren_trail"]);
    assert_eq!(sp_ok[0].attributes, ["#[cfg_attr(anneal, anneal::pure)]"]);
    assert_eq!(sp_ok[1].attributes, ["#[cfg_attr(anneal, anneal::pure,)]"]);
    assert_eq!(sp_ok[2].attributes, ["#[cfg_attr(anneal, anneal::spec(x),)]"]);

    let invalid_src = "\
#[anneal::spec]
fn bare_spec() {}
#[anneal::spec(x) trailing]
fn spec_tail_junk() {}
#[anneal::spec trailing)]
fn spec_head_junk() {}
#[cfg_attr(anneal, anneal::pure) junk]
fn cfg_junk() {}
#[cfg_attr(anneal, anneal::spec(x)) (y))]
fn cfg_unbalanced_paren() {}
";
    let sp_bad = scan(invalid_src);
    assert!(sp_bad.is_empty(), "invalid attrs extracted: {sp_bad:?}");
}

#[test]
fn fn_item_qualifiers_and_signature_delimiters() {
    let src = "\
extern \"C\" {
    #[anneal::pure]
    fn ext_decl(x: u8);
}
#[anneal::pure]
extern \"C\" fn ext_c_fn() {
    let _ = 1;
}
#[anneal::pure]
extern fn ext_default_abi() {}
#[anneal::pure]
fn paren_semi(x: mac!(a; b)) {
    let _ = x;
}
#[anneal::pure]
fn arr_ret() -> [u8; 4] {
    [0; 4]
}
#[anneal::pure]
fn macro_brace(x: mac!({ a })) {
    let _ = x;
}
";
    let sp = scan(src);
    assert_eq!(
        names(&sp),
        ["ext_decl", "ext_c_fn", "ext_default_abi", "paren_semi", "arr_ret", "macro_brace"]
    );
    assert_eq!(sp[0].rust_code_lines, 1);
    assert_eq!(sp[1].rust_code_lines, 3);
    assert_eq!(sp[2].rust_code_lines, 1);
    assert_eq!(sp[3].rust_code_lines, 3);
    assert_eq!(sp[4].rust_code_lines, 3);
    assert_eq!(sp[5].rust_code_lines, 3);
}

#[test]
fn comment_string_raw_string_and_char_skipping() {
    let src = "\
/* outer /* inner */ #[anneal::pure] fn fake_nested() {} */
/* star * without slash #[anneal::pure] fn fake_star() {} */
const S: &str = \"#[anneal::pure] fn fake_str() {}\";
const B_EMPTY: &[u8] = b\"\";
#[anneal::pure]
fn real_after_b_empty() {}
const BR: &[u8] = br#\"#[anneal::pure] fn fake_br() {}\"#;
#[anneal::pure]
fn real_after_br() {}
const R2: &str = r##\" \"ab#[anneal::pure] fn fake_r2() {} \"##;
const CH: char = '\"';
const S2: &str = \"#[anneal::pure] fn fake_after_char() {}\";
fn after_tick_ctx() {
    let _ = mac!(x');
}
#[anneal::pure]
fn real_after_tick() {}
// '
";
    let sp = scan(src);
    assert_eq!(names(&sp), ["real_after_b_empty", "real_after_br", "real_after_tick"]);
    assert_eq!(sp[0].context, None);
    assert_eq!(sp[1].context, None);
    assert_eq!(sp[2].context, None);
}
