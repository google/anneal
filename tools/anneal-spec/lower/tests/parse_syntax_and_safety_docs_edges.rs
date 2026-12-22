// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for `anneal_spec_lower::parse` (`if`/`else`, `as` casts,
//! match arms, integer patterns) and `anneal_spec_lower::safety_docs` (policy
//! formatting, CRLF/block splitting, common-indent fences, autolinks, and
//! obfuscated safety titles).

#![forbid(unsafe_code)]

use anneal_spec_lower::{
    lower,
    parse::parse_expr,
    safety_docs::{format_expr, render_safety_doc_comment, SafetyDocsPolicy},
    Source, SourceMap,
};
use proc_macro2::{Span, TokenStream};

fn wrap_safety_fn(docs: &str) -> String {
    format!(
        "{docs}\n#[cfg_attr(anneal, anneal::spec(safety_requires(x > 0u8)))]\n\
         pub unsafe fn f(x: u8) -> u8 {{ x }}"
    )
}

fn assert_doc_ok(docs: &str) {
    let text = wrap_safety_fn(docs);
    let sources = [Source { label: "lib.rs".into(), text, module: Vec::new() }];
    if let Err(errs) = lower(&sources) {
        let rendered: Vec<_> = errs.iter().map(|e| e.render(&sources)).collect();
        panic!("expected pass for docs:\n{docs}\ngot:\n{}", rendered.join("\n"));
    }
}

fn assert_doc_mismatch(docs: &str, reason_needle: &str) {
    let text = wrap_safety_fn(docs);
    let sources = [Source { label: "lib.rs".into(), text, module: Vec::new() }];
    let Err(errs) = lower(&sources) else {
        panic!("expected E_ANNEAL_SAFETY_DOC_MISMATCH for docs:\n{docs}");
    };
    let err =
        errs.iter().find(|e| e.diag.code == "E_ANNEAL_SAFETY_DOC_MISMATCH").unwrap_or_else(|| {
            let codes: Vec<_> = errs.iter().map(|e| e.diag.code).collect();
            panic!("expected E_ANNEAL_SAFETY_DOC_MISMATCH, got {codes:?} for:\n{docs}");
        });
    let rendered = err.render(&sources);
    assert!(
        rendered.contains(reason_needle),
        "expected `{reason_needle}` in:\n{rendered}\nfor docs:\n{docs}"
    );
}

fn assert_spec_err(expr: &str, expected_code: &str, expected_substr: &str) {
    let text = format!("external_spec! {{ #[spec(requires({expr}))] fn f(x: u8, cond: bool); }}");
    let sources = [Source { label: "spec.rs".into(), text, module: Vec::new() }];
    let Err(errs) = lower(&sources) else {
        panic!("expected {expected_code}, but lowering succeeded for:\n{expr}");
    };
    let matched = errs.iter().find(|e| e.diag.code == expected_code).unwrap_or_else(|| {
        let codes: Vec<_> = errs.iter().map(|e| e.diag.code).collect();
        panic!("expected {expected_code}, got {codes:?} for:\n{expr}");
    });
    let rendered = matched.render(&sources);
    assert!(
        rendered.contains(expected_substr),
        "missing `{expected_substr}` in {expected_code}:\n{rendered}",
    );
}

const CANONICAL_SAFETY: &str = "\
/// # Safety
///
/// The caller must guarantee:
///
/// - `x > 0u8`";

#[test]
fn parse_if_cast_and_int_pattern_edges() {
    let cases = [
        ("if cond { true } foo { false }", "E_ANNEAL_SPEC_SYNTAX", "`if` without `else`"),
        (
            "if cond { true } else foo cond { true } else { false }",
            "E_ANNEAL_SPEC_SYNTAX",
            "expected `{` after `else`",
        ),
        ("x as (u8) == 0u8", "E_ANNEAL_SPEC_SYNTAX", "expected an integer type after `as`"),
        ("x as + u8 == 0u8", "E_ANNEAL_SPEC_SYNTAX", "expected an integer type after `as`"),
        ("match x { + 1 => true, _ => false }", "E_ANNEAL_SPEC_UNSUPPORTED_EXPR", "unsupported"),
        (
            "match x { u8 + MAX => true, _ => false }",
            "E_ANNEAL_SPEC_UNSUPPORTED_EXPR",
            "unsupported pattern",
        ),
    ];
    for (expr, code, needle) in cases {
        assert_spec_err(expr, code, needle);
    }

    // Arm 2 omits `=>` before `,`; diagnostic span must point at `,` (line 4).
    let arm_src = "\
external_spec! { #[spec(requires(match x {
    0 => true,
    2
    ,
    _ => false
}))] fn f(x: u8); }";
    let sources = [Source { label: "spec.rs".into(), text: arm_src.into(), module: Vec::new() }];
    let Err(errs) = lower(&sources) else {
        panic!("missing `=>` in arm 2 must fail");
    };
    assert_eq!(errs[0].diag.code, "E_ANNEAL_SPEC_SYNTAX");
    assert!(errs[0].diag.message.contains("expected `=>`"), "{}", errs[0].diag.message);
    let span = SourceMap::new(arm_src).span(errs[0].diag.span);
    assert_eq!((span.lo_line, span.lo_col), (4, 5));
}

#[test]
fn safety_policy_strings_and_expr_formatting_edges() {
    assert_eq!(SafetyDocsPolicy::Error.as_str(), "error");
    assert_eq!(SafetyDocsPolicy::Warn.as_str(), "warn");
    assert_eq!(SafetyDocsPolicy::Allow.as_str(), "allow");
    for policy in [SafetyDocsPolicy::Error, SafetyDocsPolicy::Warn, SafetyDocsPolicy::Allow] {
        assert_eq!(SafetyDocsPolicy::parse(policy.as_str()), Some(policy));
    }

    let parse = |src: &str| {
        let stream: TokenStream = src.parse().unwrap();
        parse_expr(stream, Span::call_site()).unwrap()
    };
    assert_eq!(
        format_expr(&parse("match x { a @ 1 => 0, _ => 1 }")),
        "match x { a @ 1 => 0, _ => 1 }"
    );
    assert_eq!(
        format_expr(&parse("match x { a @ (1 | 2) => 0, _ => 1 }")),
        "match x { a @ (1 | 2) => 0, _ => 1 }"
    );
    assert_eq!(
        format_expr(&parse("if c { 1u8 } else if d { 2u8 } else { 3u8 }")),
        "if c { 1u8 } else if d { 2u8 } else { 3u8 }"
    );
    assert_eq!(format_expr(&parse("!c && -1i8 == -1i8")), "!c && -1i8 == -1i8");
    assert_eq!(format_expr(&parse("old(x)")), "old(x)");

    let rendered = render_safety_doc_comment(&["`a`".into(), "x`y".into()]).unwrap();
    assert!(rendered.contains("/// - `` `a` ``"), "{rendered}");
    assert!(rendered.contains("/// - ``x`y``"), "{rendered}");
}

#[test]
fn crlf_block_comment_and_attr_split_edges() {
    // CRLF Setext heading breaks if `\r\n` splits into an extra blank line.
    assert_doc_mismatch(
        &format!("#[doc = \"Safety\\r\\n====\"]\n{CANONICAL_SAFETY}"),
        "must use a canonical `/// # Safety` heading",
    );
    // Bare CR before `# Safety` breaks if `!= '\n'` skips the `#`.
    assert_doc_mismatch(
        &format!("#[doc = \"intro\\r# Safety\"]\n{CANONICAL_SAFETY}"),
        "must use a canonical `/// # Safety` heading",
    );
    assert_doc_ok(&format!("#[doc = \"intro\\r\\n\\r\\nbody\"]\n{CANONICAL_SAFETY}"));

    // Block `/** ... */` must strip leading `* ` so fenced blocks register.
    assert_doc_mismatch(
        &format!("/**\n * ```\n * x\n * ```\n */\n{CANONICAL_SAFETY}"),
        "non-`///` doc attribute",
    );

    // Inside `# Safety`, an attribute-preceded doc attr reports the split,
    // while an unpreceded one reports the non-`///` doc attribute.
    assert_doc_mismatch(
        "/// # Safety\n#[inline]\n#[doc = \"line0\\nline1\"]",
        "is split by a non-doc attribute",
    );
    assert_doc_mismatch(
        "/// # Safety\n#[doc = \"line0\\nline1\"]",
        "contains a non-`///` doc attribute inside the `# Safety` section",
    );
}

#[test]
fn common_indent_and_fence_boundary_edges() {
    // 4-space raw fence + `/// # Safety` (1-space) => 3-space md_content opens
    // fence even with a blank `///` line present.
    assert_doc_mismatch(
        &format!("///    ```rust\n///\n{CANONICAL_SAFETY}"),
        "appears inside an open code fence",
    );
    // 5-space raw fence => 4-space md_content is not a CommonMark fence open,
    // so only the ambiguous indented-fence check triggers.
    assert_doc_mismatch(
        &format!("///     ```rust\n///\n{CANONICAL_SAFETY}"),
        "is preceded by a tab- or 2+-space-indented code fence",
    );

    // Unclosed 0-space tilde fence (including backtick in info string) swallows
    // `# Safety`; backtick fence with backtick in info string does not open.
    assert_doc_mismatch(
        &format!("/// ~~~\n{CANONICAL_SAFETY}"),
        "appears inside an open code fence",
    );
    assert_doc_mismatch(
        &format!("/// ~~~foo`bar\n{CANONICAL_SAFETY}"),
        "appears inside an open code fence",
    );
    assert_doc_ok(&format!("/// ```foo`bar\n///\n{CANONICAL_SAFETY}"));

    // 4-space raw closing fence (3-space effective) closes the open fence;
    // 5-space raw closing fence (4-space effective) does not.
    assert_doc_mismatch(
        &format!("/// ```text\n///    ```\n{CANONICAL_SAFETY}"),
        "is preceded by a tab- or 2+-space-indented code fence",
    );
    assert_doc_mismatch(
        &format!("/// ```text\n///     ```\n{CANONICAL_SAFETY}"),
        "appears inside an open code fence",
    );

    // Ambiguous 2-space indented fences: tilde fails, 2-tilde non-fence passes,
    // backtick-in-info backtick non-fence passes, tilde-with-backtick fails.
    assert_doc_mismatch(
        &format!("///  ~~~\n///  body\n///  ~~~\n{CANONICAL_SAFETY}"),
        "is preceded by a tab- or 2+-space-indented code fence",
    );
    assert_doc_mismatch(
        &format!("///  ~~~foo`bar\n/// ~~~\n{CANONICAL_SAFETY}"),
        "is preceded by a tab- or 2+-space-indented code fence",
    );
    assert_doc_ok(&format!("///  ~~\n///\n{CANONICAL_SAFETY}"));
    assert_doc_ok(&format!("///  ```foo`bar\n///\n{CANONICAL_SAFETY}"));
}

#[test]
fn autolink_and_obfuscated_safety_title_edges() {
    assert_doc_ok(&format!(
        "/// See <a+b.c-1://host/path> and <a_b+c.1-d@sub-1.example.com>.\n{CANONICAL_SAFETY}"
    ));

    let bad_autolinks = [
        "/// <a://host>",
        "/// <aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa://host>",
        "/// <ab://>",
        "/// <ab://x y>",
        "/// <ab://x\"y>",
        "/// <ab:c://host>",
        "/// <a@b>",
        "/// <a@b@c.com>",
        "/// <a!@b.com>",
        "/// <a@b..c>",
        "/// <a@-b.c>",
        "/// <a@b-.c>",
    ];
    for line in bad_autolinks {
        assert_doc_mismatch(
            &format!("{line}\n{CANONICAL_SAFETY}"),
            "is preceded by raw HTML that could obscure or swallow",
        );
    }

    // Backticked closing H1 headings reach `is_safety_title` with raw HTML,
    // numeric/named entities, inline formatting, and trailing punctuation.
    let obfuscated_titles = [
        "/// # `<span >Safety</span>`",
        "/// # `&#83;afety`",
        "/// # `&#x53;afety`",
        "/// # `&#X53;afety`",
        "/// # `&shy;Safety`",
        "/// # `<b>*Safety*:</b>`",
        "/// # `<b>_Safety_?</b>`",
        "/// # `<b>~Safety~!</b>`",
        "/// # `<b>\\Safety-</b>`",
        "/// # `<b>Safety;.</b>`",
    ];
    for heading in obfuscated_titles {
        assert_doc_mismatch(
            &format!("{CANONICAL_SAFETY}\n/// # Notes\n///\n{heading}"),
            "has a duplicate, non-canonical, or non-plain heading",
        );
    }

    let benign_titles = [
        "/// # `>Safety<b/>`",
        "/// # `&#0;Safety`",
        "/// # `&shy Safety`",
        "/// # `<span>Notes</span>`",
    ];
    for heading in benign_titles {
        assert_doc_ok(&format!("{CANONICAL_SAFETY}\n{heading}\n///\n/// Valid note."));
    }
}
