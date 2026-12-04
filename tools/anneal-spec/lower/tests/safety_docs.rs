// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{fs, process::Command};

use anneal_spec_lower::{
    lower, lower_with, safety_docs::render_safety_doc_comment, Options, SafetyDocsPolicy, Source,
};
use serde_json::Value;

fn src(text: &str) -> [Source; 1] {
    [Source { label: "lib.rs".into(), text: text.into(), module: Vec::new() }]
}

fn lower_policy(
    text: &str,
    policy: SafetyDocsPolicy,
) -> Result<anneal_spec_lower::Lowered, Vec<(String, String)>> {
    let sources = src(text);
    let opts = Options { safety_docs: policy, ..Options::default() };
    lower_with(&sources, &opts).map_err(|errs| {
        errs.iter().map(|e| (e.diag.code.to_string(), e.render(&sources))).collect()
    })
}

fn expect_err(text: &str, code: &str) -> String {
    match lower_policy(text, SafetyDocsPolicy::Error) {
        Ok(l) => panic!("expected {code}, but lowering succeeded:\n{}", l.spec_lean),
        Err(errs) => errs
            .iter()
            .find(|(c, _)| c == code)
            .unwrap_or_else(|| panic!("expected {code}, got {errs:?}"))
            .1
            .clone(),
    }
}

#[test]
fn default_policy_is_strictly_error() {
    assert_eq!(SafetyDocsPolicy::default(), SafetyDocsPolicy::Error);
    assert_eq!(Options::default().safety_docs, SafetyDocsPolicy::Error);
}

#[test]
fn canonical_safety_docs_pass_inline_and_impl_with_surrounding_sections() {
    let text = r#"
/// Divides `a` by `b`. See <https://example.com/spec>.
///
/// ```
/// # Safety
/// // Heading inside a closed fenced code block is ignored.
/// ```
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `b != 0u8`
/// - `a >= b`
///
/// # Examples (advanced)
///
/// Rich closing heading with parentheses, `Option<T>` in backticks,
/// underscores, and non-ASCII text works cleanly.
#[cfg_attr(anneal, anneal::spec(
    safety_requires(  b  !=  0u8  ),
    safety_requires(a >= b),
    ensures(|ret| ret <= a)
))]
pub unsafe fn div_checked(a: u8, b: u8) -> u8 {
    a / b
}

pub trait Ops {
    unsafe fn step(self, n: u8) -> u8;
}

impl Ops for u8 {
    #[doc = "Summary without leading space"]
    ///
    /// # Safety
    ///
    /// The caller must guarantee:
    ///
    /// - `n > 0u8`
    ///
    /// # `Option<u8>` notes
    ///
    /// Non-empty closing section.
    #[cfg_attr(anneal, anneal::spec(safety_requires(n > 0u8)))]
    unsafe fn step(self, n: u8) -> u8 {
        self.wrapping_add(n)
    }
}
"#;
    let sources = src(text);
    let lowered = lower(&sources)
        .unwrap_or_else(|errs| panic!("expected pass:\n{}", errs[0].render(&sources)));
    assert!(lowered.warnings.is_empty());

    let golden: Value = serde_json::from_str(&lowered.spec_closure).unwrap();
    let contracts = golden["non_normative_context"]["expanded_contracts"].as_array().unwrap();
    let div_entry = contracts
        .iter()
        .find(|c| c["identity"] == "rust-path-v1::div_checked")
        .expect("div_checked entry");
    assert_eq!(div_entry["safety_clauses"], serde_json::json!(["b != 0u8", "a >= b"]));
    assert_eq!(
        div_entry["safety_doc"],
        render_safety_doc_comment(&["b != 0u8".into(), "a >= b".into()]).unwrap()
    );
}

#[test]
fn external_spec_declarations_skip_safety_doc_checks() {
    let text = r#"
anneal::external_spec! {
    #[anneal::spec(safety_requires(x != 0u32))]
    unsafe fn ext_nonzero(x: u32) -> u32;
}
"#;
    let sources = src(text);
    let lowered = lower(&sources).unwrap_or_else(|errs| {
        panic!("external_spec! should skip safety docs:\n{}", errs[0].render(&sources))
    });
    assert!(lowered.warnings.is_empty());
}

#[test]
fn unsafe_fn_requires_clauses_participate_in_canonical_safety_doc() {
    let ok_text = r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `b != 0u8`
/// - `a >= b`
#[cfg_attr(anneal, anneal::spec(
    requires(a >= b),
    safety_requires(b != 0u8)
))]
pub unsafe fn div_mixed(a: u8, b: u8) -> u8 {
    a / b
}
"#;
    let sources = src(ok_text);
    let lowered = lower(&sources)
        .unwrap_or_else(|errs| panic!("expected pass:\n{}", errs[0].render(&sources)));
    assert!(lowered.warnings.is_empty());

    let missing_requires = r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `b != 0u8`
#[cfg_attr(anneal, anneal::spec(
    requires(a >= b),
    safety_requires(b != 0u8)
))]
pub unsafe fn div_mixed(a: u8, b: u8) -> u8 {
    a / b
}
"#;
    expect_err(missing_requires, "E_ANNEAL_SAFETY_DOC_MISMATCH");
}

#[test]
fn missing_safety_docs_fails_under_error_warns_under_warn_and_passes_under_allow() {
    let text = r#"
/// Missing safety section.
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn nonzero(x: u8) -> u8 {
    x
}
"#;
    let rendered = expect_err(text, "E_ANNEAL_SAFETY_DOC_MISSING");
    assert!(rendered.contains("/// # Safety"), "{rendered}");
    assert!(rendered.contains("/// - `x != 0u8`"), "{rendered}");

    let warned = lower_policy(text, SafetyDocsPolicy::Warn).expect("warn should succeed");
    assert_eq!(warned.warnings.len(), 1);
    assert_eq!(warned.warnings[0].diag.code, "W_ANNEAL_SAFETY_DOC_MISSING");

    let allowed = lower_policy(text, SafetyDocsPolicy::Allow).expect("allow should succeed");
    assert!(allowed.warnings.is_empty());
    let golden: Value = serde_json::from_str(&allowed.spec_closure).unwrap();
    let contracts = golden["non_normative_context"]["expanded_contracts"].as_array().unwrap();
    let entry =
        contracts.iter().find(|c| c["identity"] == "rust-path-v1::nonzero").expect("nonzero entry");
    assert!(entry.get("safety_clauses").is_none(), "allow mode must omit golden metadata");
    assert!(entry.get("safety_doc").is_none(), "allow mode must omit golden metadata");
}

#[test]
fn byte_level_drifts_in_safety_section_fail_closed() {
    let cases: &[(&str, &str)] = &[
        (
            "extra_space_in_heading",
            r#"
///  # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "wrong_wording",
            r#"
/// # Safety
///
/// Caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "trailing_blank_line_at_eof",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "reordered_clauses",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `b != 0u8`
/// - `a >= b`
#[cfg_attr(anneal, anneal::spec(safety_requires(a >= b), safety_requires(b != 0u8)))]
pub unsafe fn f(a: u8, b: u8) -> u8 { a / b }
"#,
        ),
        (
            "split_by_non_doc_attr",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
#[inline]
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "doc_attr_inside_safety_section",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
#[doc = " - `x != 0u8`"]
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
    ];
    for (name, text) in cases {
        let rendered = expect_err(text, "E_ANNEAL_SAFETY_DOC_MISMATCH");
        assert!(rendered.contains("E_ANNEAL_SAFETY_DOC_MISMATCH"), "case {name}: {rendered}");
    }
}

#[test]
fn opaque_and_conditional_doc_attributes_fail_closed() {
    let cases = [
        r#"
#[doc = include_str!("safety.md")]
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        r##"
#[cfg_attr(doc, doc = "# Safety")]
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"##,
    ];
    for text in cases {
        expect_err(text, "E_ANNEAL_SAFETY_DOC_MISMATCH");
    }
}

#[test]
fn pre_safety_open_fence_and_raw_html_fail_closed() {
    let cases: &[(&str, &str)] = &[
        (
            "unclosed_fence_swallowing_safety",
            r#"
/// ```
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "fence_in_doc_attr_before_safety",
            r#"
#[doc = "```\nexample\n```"]
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "html_comment_before_safety",
            r#"
/// <!-- hidden
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "raw_html_tag_before_safety",
            r#"
/// <div style="display:none">
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "unclosed_backtick_then_raw_html_before_safety",
            r#"
/// literal ` tick then <script>
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "tab_indented_fence_before_safety",
            "///\t```text\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "four_space_indented_fence_before_safety",
            "///    ```text\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "indented_fence_closer_inside_open_fence_before_safety",
            "/// ```text\n///    ```\n/// # Safety\n/// Anything goes.\n/// ```\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "indented_fence_closer_hiding_duplicate_safety_after_section",
            "/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n///\n/// # Examples\n/// ```text\n///    ```\n/// # Safety\n/// Extra unverified claim.\n/// ```\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "tab_indented_fake_closing_atx_h1",
            "/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n///\n///\t# Notes\n/// Fake extra prose still inside Safety.\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "html_comment_disguised_as_uri_autolink_before_safety",
            "/// <!--https://example.com>\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "html_comment_disguised_as_email_autolink_before_safety",
            "/// <!--a@b.c>\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "html_tag_with_scheme_before_safety",
            "/// <script/x=a://b>\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "two_space_list_indented_fence_before_safety",
            "/// - note\n///   ```text\n/// # Safety\n/// Fake prose.\n/// ```\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "raw_html_comment_desyncing_post_safety_fence",
            "/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n///\n/// # Examples\n/// <!--\n/// ```\n/// -->\n/// # Safety\n/// Extra claim.\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "single_dash_setext_h2_duplicate_safety",
            "/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n///\n/// # Notes\n/// Safety\n/// -\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "blockquote_single_dash_setext_h2_duplicate_safety",
            "/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n///\n/// # Notes\n/// > Safety\n/// > -\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
    ];
    for (name, text) in cases {
        let rendered = expect_err(text, "E_ANNEAL_SAFETY_DOC_MISMATCH");
        assert!(rendered.contains("E_ANNEAL_SAFETY_DOC_MISMATCH"), "case {name}: {rendered}");
    }
}

#[test]
fn duplicate_and_non_canonical_safety_headings_fail_closed() {
    let cases: &[(&str, &str)] = &[
        (
            "atx_h2_safety",
            r#"
/// ## Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "setext_safety",
            r#"
/// Safety
/// ======
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "blockquote_safety",
            r#"
/// > # Safety
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "block_doc_comment_safety",
            r#"
/**
 * # Safety
 *
 * The caller must guarantee:
 *
 * - `x != 0u8`
 */
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "html_h1_safety_and_entity_obfuscation",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # Notes
///
/// <h1>Other</h1><h2>&#83;afety</h2>
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "invisible_unicode_safety_duplicate",
            "/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n///\n/// # Panics\n///\n/// # S\u{200B}afety\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "duplicate_safety_after_panics",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # Panics
///
/// # Safety
///
/// Extra contradictory safety notes.
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "named_entity_shy_closing_safety_heading",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # S&shy;afety
///
/// Extra unverified claim.
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "named_entity_zwsp_duplicate_safety_heading",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # Notes
///
/// # S&ZeroWidthSpace;afety
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "multiline_setext_zwsp_duplicate_safety_heading",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # Notes
///
/// Safety
/// &ZeroWidthSpace;
/// ======
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "markdown_inline_link_closing_safety_heading",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # [Safety](#)
///
/// Extra unverified claim.
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "markdown_ref_link_closing_safety_heading",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # [Safety]
///
/// [Safety]: #
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "markdown_footnote_closing_safety_heading",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # Safety[^1]
///
/// [^1]: footnote
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "markdown_link_post_notes_duplicate_safety_heading",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # Notes
///
/// ## [Safety](https://example.com)
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "markdown_link_setext_duplicate_safety_heading",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # Notes
///
/// [Safety](#)
/// ===========
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "parenthesized_closing_safety_heading",
            r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # (Safety)
///
/// Extra unverified claim.
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
    ];
    for (name, text) in cases {
        let rendered = expect_err(text, "E_ANNEAL_SAFETY_DOC_MISMATCH");
        assert!(rendered.contains("E_ANNEAL_SAFETY_DOC_MISMATCH"), "case {name}: {rendered}");
    }
}

#[test]
fn safe_fn_and_unsafe_fn_without_safety_clauses_are_unaffected() {
    let text = r#"
/// Safe function with `requires`, no `# Safety` needed.
#[cfg_attr(anneal, anneal::spec(requires(x > 0u8), ensures(|r| r == x)))]
pub fn safe_id(x: u8) -> u8 {
    x
}

/// Unsafe function without `safety_requires` or `requires`.
#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]
pub unsafe fn unsafe_no_pre(x: u8) -> u8 {
    x
}
"#;
    let sources = src(text);
    let lowered = lower(&sources)
        .unwrap_or_else(|errs| panic!("expected pass:\n{}", errs[0].render(&sources)));
    assert!(lowered.warnings.is_empty());
}

#[test]
fn selection_does_not_hide_safety_docs_errors_on_unselected_items() {
    let text = r#"
#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]
pub fn selected(x: u8) -> u8 { x }

#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn unselected_missing(x: u8) -> u8 { x }
"#;
    let sources = src(text);
    let opts = Options { targets: vec!["selected".into()], ..Options::default() };
    let errs = match lower_with(&sources, &opts) {
        Err(errs) => errs,
        Ok(_) => panic!("unselected item must still be checked"),
    };
    assert!(errs.iter().any(|e| e.diag.code == "E_ANNEAL_SAFETY_DOC_MISSING"));
}

#[test]
fn canonical_formatter_covers_complex_ir_expressions_deterministically() {
    let text = r#"
#[cfg_attr(anneal, anneal::pure)]
fn ok(v: u8) -> bool {
    v <= u8::MAX
}

/// # Safety
///
/// The caller must guarantee:
///
/// - `{ let m: u8 = x.min(y); (m as u16) <= (u8::MAX as u16) && ok(m) && if m == 0u8 { let z: u8 = 0u8; z > 0u8 } else if m == 1u8 { true } else { match m { n @ (2u8 | 3u8) if n > 1u8 => true, 4u8..=u8::MAX => matches!(m, 4u8..=255u8), _ => false } } }`
#[cfg_attr(anneal, anneal::spec(safety_requires({
    let m: u8 = x.min(y);
    (m as u16) <= (u8::MAX as u16)
        && ok(m)
        && if m == 0u8 {
            let z: u8 = 0u8;
            z > 0u8
        } else if m == 1u8 {
            true
        } else {
            match m {
                n @ (2u8 | 3u8) if n > 1u8 => true,
                4u8..=u8::MAX => matches!(m, 4u8..=255u8),
                _ => false,
            }
        }
})))]
pub unsafe fn complex(x: u8, y: u8) -> u8 {
    x
}
"#;
    let sources = src(text);
    let lowered = lower(&sources)
        .unwrap_or_else(|errs| panic!("complex expression failed:\n{}", errs[0].render(&sources)));
    assert!(lowered.warnings.is_empty());
}

#[test]
fn cli_safety_docs_flag_taxonomy_and_defaults() {
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let tmp = std::env::temp_dir().join(format!("anneal-safety-docs-cli-{}", std::process::id()));
    let _ = fs::remove_dir_all(&tmp);
    let out = tmp.join("out");
    fs::create_dir_all(&tmp).unwrap();

    let drifted = "\
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 1u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
";
    let file = tmp.join("lib.rs");
    fs::write(&file, drifted).unwrap();

    // Default (no flag) -> exit 1 with error[E_ANNEAL_SAFETY_DOC_MISMATCH].
    let default_run = Command::new(bin)
        .args(["--out-dir", out.to_str().unwrap(), file.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(default_run.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&default_run.stderr);
    assert!(stderr.contains("error[E_ANNEAL_SAFETY_DOC_MISMATCH]"), "{stderr}");
    assert!(stderr.contains("/// - `x != 0u8`"), "{stderr}");
    assert!(stderr.contains("/// - `x != 1u8`"), "{stderr}");

    // Explicit `--safety-docs=error` -> exit 1.
    let err_run = Command::new(bin)
        .args(["--safety-docs=error", "--out-dir", out.to_str().unwrap(), file.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(err_run.status.code(), Some(1));

    // `--safety-docs=warn` -> exit 0 + warning on stderr.
    let warn_run = Command::new(bin)
        .args(["--safety-docs=warn", "--out-dir", out.to_str().unwrap(), file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(warn_run.status.success(), "{}", String::from_utf8_lossy(&warn_run.stderr));
    let warn_stderr = String::from_utf8_lossy(&warn_run.stderr);
    assert!(warn_stderr.contains("warning[W_ANNEAL_SAFETY_DOC_MISMATCH]"), "{warn_stderr}");

    // `--safety-docs allow` (space-separated) -> exit 0 + silent stderr.
    let allow_run = Command::new(bin)
        .args([
            "--safety-docs",
            "allow",
            "--out-dir",
            out.to_str().unwrap(),
            file.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(allow_run.status.success(), "{}", String::from_utf8_lossy(&allow_run.stderr));
    assert!(allow_run.stderr.is_empty(), "{}", String::from_utf8_lossy(&allow_run.stderr));

    // `--allow-safety-docs` opt-out alias -> exit 0 + silent stderr.
    let alias_run = Command::new(bin)
        .args(["--allow-safety-docs", "--out-dir", out.to_str().unwrap(), file.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(alias_run.status.success(), "{}", String::from_utf8_lossy(&alias_run.stderr));
    assert!(alias_run.stderr.is_empty(), "{}", String::from_utf8_lossy(&alias_run.stderr));

    // Unknown level -> exit 2.
    let bogus = Command::new(bin)
        .args(["--safety-docs=bogus", "--out-dir", out.to_str().unwrap(), file.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(bogus.status.code(), Some(2));

    // `--safety-docs` rejected with `--list-targets` -> exit 2.
    let bad_list = Command::new(bin)
        .args(["--safety-docs=allow", "--list-targets", file.to_str().unwrap()])
        .output()
        .unwrap();
    assert_eq!(bad_list.status.code(), Some(2));

    fs::remove_dir_all(&tmp).unwrap();
}

#[test]
fn multiline_code_span_cannot_smuggle_raw_html_before_or_after_safety() {
    // CommonMark §6.1: line 0's backtick closes at line 1's first backtick,
    // leaving `<div style="display:none">` outside any code span.
    let smuggle_before = r#"
/// `x
/// ` <div style="display:none"> `
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#;
    expect_err(smuggle_before, "E_ANNEAL_SAFETY_DOC_MISMATCH");

    let smuggle_after = r#"
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
///
/// # Notes
///
/// `x
/// ` <div style="display:none"> `
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#;
    expect_err(smuggle_after, "E_ANNEAL_SAFETY_DOC_MISMATCH");

    // Benign single-line generic code spans (`Result<u8, u8>`) and benign
    // multi-line code spans without angle-bracket tags pass cleanly.
    let benign_multiline = r#"
/// Returns `Result<u8, u8>` after calling `helper(
/// x)` on success.
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#;
    let sources = src(benign_multiline);
    lower(&sources)
        .unwrap_or_else(|e| panic!("benign 2-line code span failed:\n{}", e[0].render(&sources)));

    // Single-line ATX headings, ordered list items, thematic breaks, and
    // Setext underlines cannot carry an unclosed backtick across block
    // boundaries to mask raw HTML on a following line.
    for (name, block_smuggle) in [
        (
            "atx_heading_backtick",
            r#"
/// # `x
/// <div style="display:none"> `
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "ordered_list_interrupt",
            r#"
/// `x
/// 1. <div style="display:none"> `
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "thematic_break_interrupt",
            r#"
/// `x
/// ***
/// <div style="display:none"> `
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "setext_underline_interrupt",
            r#"
/// `x
/// ===
/// <div style="display:none"> `
///
/// # Safety
///
/// The caller must guarantee:
///
/// - `x != 0u8`
#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]
pub unsafe fn f(x: u8) -> u8 { x }
"#,
        ),
        (
            "pre_safety_four_space_html_comment_block",
            "/// `x\n///    <!--\n/// `\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "post_safety_four_space_html_comment_fence_desync",
            "/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n///\n/// # Examples\n/// `x\n///    <!-- `\n/// ```\n/// -->\n/// # Safety\n/// Extra claim.\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "indented_code_block_backtick_smuggle",
            "///     `\n/// a <div style=\"display:none\"> `\n///\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "tab_indented_code_block_backtick_smuggle",
            "///\t`\n/// a <div style=\"display:none\"> `\n///\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "link_ref_def_backtick_smuggle",
            "/// [r]: /u \"`\"\n/// a <div style=\"display:none\"> `\n///\n/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
        (
            "unclosed_post_safety_fence",
            "/// # Safety\n///\n/// The caller must guarantee:\n///\n/// - `x != 0u8`\n///\n/// # Examples\n/// ```\n/// # Safety\n/// Extra claim.\n#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u8)))]\npub unsafe fn f(x: u8) -> u8 { x }\n",
        ),
    ] {
        let rendered = expect_err(block_smuggle, "E_ANNEAL_SAFETY_DOC_MISMATCH");
        assert!(rendered.contains("E_ANNEAL_SAFETY_DOC_MISMATCH"), "case {name}: {rendered}");
    }
}
