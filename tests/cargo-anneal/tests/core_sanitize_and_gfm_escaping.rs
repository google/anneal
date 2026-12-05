// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure unit-style integration checks for `cargo_anneal::core::sanitize`:
//! Unicode control/bidi classification, inline and block sanitizers, and GFM
//! table-cell, code-span, and fenced-block escaping.

#![forbid(unsafe_code)]

use cargo_anneal::core::sanitize::{
    SanitizedBlock, SanitizedInline, escape_gfm_cell, format_fenced_code_block,
    format_gfm_code_cell, format_gfm_code_span, is_dangerous_unicode, sanitize_inline_string,
};

#[test]
fn dangerous_unicode_boundaries_cover_all_ranges_and_safe_neighbors() {
    let dangerous_points: &[u32] = &[
        0x0000, 0x0009, 0x000A, 0x000D, 0x001B, 0x001F, 0x007F, 0x0080, 0x0085, 0x009F, 0x00AD,
        0x034F, 0x0600, 0x0605, 0x061C, 0x06DD, 0x070F, 0x0890, 0x0891, 0x08E2, 0x115F, 0x1160,
        0x180E, 0x200B, 0x200F, 0x2028, 0x202E, 0x2060, 0x206F, 0x3164, 0xFE00, 0xFE0F, 0xFEFF,
        0xFFA0, 0xFFF9, 0xFFFB, 0x110BD, 0x110CD, 0x13430, 0x1343F, 0x1BCA0, 0x1BCA3, 0x1D173,
        0x1D17A, 0xE0000, 0xE0001, 0xE007F, 0xE0100, 0xE01EF,
    ];
    for &cp in dangerous_points {
        let ch = char::from_u32(cp).unwrap();
        assert!(is_dangerous_unicode(ch), "expected U+{cp:04X} dangerous");
    }

    // Check immediate neighbors and representative safe multilingual scalars.
    let safe_points: &[u32] = &[
        0x0020, 0x0041, 0x007E, 0x00A0, 0x00AC, 0x00AE, 0x00E9, 0x034E, 0x0350, 0x03B1, 0x05FF,
        0x0606, 0x061B, 0x061D, 0x06DC, 0x06DE, 0x070E, 0x0710, 0x088F, 0x0892, 0x08E1, 0x08E3,
        0x115E, 0x1161, 0x180D, 0x180F, 0x200A, 0x2010, 0x2027, 0x202F, 0x205F, 0x2070, 0x3163,
        0x3165, 0x65E5, 0xFDFF, 0xFE10, 0xFEFE, 0xFF00, 0xFF9F, 0xFFA1, 0xFFF8, 0xFFFC, 0x110BC,
        0x110BE, 0x110CC, 0x110CE, 0x1342F, 0x13440, 0x1BCA4, 0x1BC9F, 0x1D172, 0x1D17B, 0x1F980,
        0xDFFFF, 0xE0080, 0xE00FF, 0xE01F0,
    ];
    for &cp in safe_points {
        let ch = char::from_u32(cp).unwrap();
        assert!(!is_dangerous_unicode(ch), "expected U+{cp:04X} safe");
    }
}

#[test]
fn inline_sanitizer_escapes_controls_ansi_osc_and_preserves_safe_text() {
    assert_eq!(sanitize_inline_string(""), "");
    let safe = "ok \u{00E9}\u{03B1}\u{65E5}\u{1F980}";
    assert_eq!(sanitize_inline_string(safe), safe);
    assert_eq!(format!("{}", SanitizedInline(safe)), safe);

    let hostile = "a\nb\rc\td\x00\x1b[31mred\x1b]8;;https://ex\x07lk\u{0085}\u{202E}\u{E0001}";
    let expected = [
        "a\\nb\\rc\\td\\u{0000}\\u{001B}[31mred",
        "\\u{001B}]8;;https://ex\\u{0007}lk\\u{0085}\\u{202E}\\u{E0001}",
    ]
    .join("");
    let actual = sanitize_inline_string(hostile);
    assert_eq!(actual, expected);
    assert_eq!(format!("{}", SanitizedInline(hostile)), expected);
}

#[test]
fn sanitized_block_normalizes_line_breaks_and_enforces_gutter() {
    assert_eq!(SanitizedBlock("").to_string(), "  | ");
    assert_eq!(SanitizedBlock("tail\n").to_string(), "  | tail\n  | ");

    let input = "first\x1b[2J\tcol\r\nsecond\rthird\nStatus: verified\u{2028}\u{202E}!";
    let rendered = SanitizedBlock(input).to_string();
    let expected = [
        "  | first\\u{001B}[2J\\tcol\n",
        "  | second\n",
        "  | third\n",
        "  | Status: verified\\u{2028}\\u{202E}!",
    ]
    .join("");
    assert_eq!(rendered, expected);
    let lines: Vec<&str> = rendered.split('\n').collect();
    assert_eq!(lines.len(), 4);
    assert!(lines.iter().all(|line| line.starts_with("  | ")));
}

#[test]
fn escape_gfm_cell_escapes_markdown_delimiters_and_controls() {
    let delimiters = "\\|`*_~<>[]&";
    assert_eq!(escape_gfm_cell(delimiters), "\\\\\\|\\`\\*\\_\\~\\<\\>\\[\\]\\&");

    let benign = "fn(x: u32) : i32; +1 = 2, 100%";
    assert_eq!(escape_gfm_cell(benign), benign);

    let combined = "a|b\n\r\t\x00\u{2066}~~strike~~\u{E007F}";
    assert_eq!(
        escape_gfm_cell(combined),
        "a\\|b\\n\\r\\t\\u{0000}\\u{2066}\\~\\~strike\\~\\~\\u{E007F}"
    );
}

#[test]
fn gfm_code_span_and_code_cell_fence_padding_and_pipe_parity() {
    // Empty input emits HTML <code></code> in both helpers.
    assert_eq!(format_gfm_code_span(""), "<code></code>");
    assert_eq!(format_gfm_code_cell(""), "<code></code>");

    // Outer spaces and backtick runs follow CommonMark padding rules.
    assert_eq!(format_gfm_code_span("   "), "`   `");
    assert_eq!(format_gfm_code_cell("   "), "`   `");
    assert_eq!(format_gfm_code_span(" x "), "`  x  `");
    assert_eq!(format_gfm_code_cell(" x "), "`  x  `");
    assert_eq!(format_gfm_code_span("`a`"), "`` `a` ``");
    assert_eq!(format_gfm_code_span(" `a` "), "``  `a`  ``");
    assert_eq!(format_gfm_code_span("a``b"), "```a``b```");
    assert_eq!(format_gfm_code_span("a```b````c"), "`````a```b````c`````");

    // Inline code spans keep pipes unescaped; table cells escape unescaped
    // pipes and fall back to HTML when an odd backslash run precedes '|'.
    assert_eq!(format_gfm_code_span("a|b"), "`a|b`");
    assert_eq!(format_gfm_code_span(r"a\|b"), r"`a\|b`");
    assert_eq!(format_gfm_code_cell("a|b"), r"`a\|b`");
    assert_eq!(format_gfm_code_cell("a||b"), r"`a\|\|b`");
    assert_eq!(format_gfm_code_cell(r"a\\|b"), r"`a\\\|b`");
    assert_eq!(format_gfm_code_cell(r"a\\\\|b"), r"`a\\\\\|b`");
    assert_eq!(format_gfm_code_cell(r"a|b\"), r"`a\|b\`");
    assert_eq!(format_gfm_code_cell(r"\\"), r"`\\`");

    assert_eq!(format_gfm_code_cell(r"a\|b"), "<code>a&#92;&#124;b</code>");
    assert_eq!(format_gfm_code_cell(r"a\\\|b"), "<code>a&#92;&#92;&#92;&#124;b</code>");
    assert_eq!(
        format_gfm_code_cell(r"\|&<>`*+_[]~"),
        "<code>&#92;&#124;&amp;&lt;&gt;&#96;&#42;+&#95;&#91;&#93;&#126;</code>",
    );

    // Dangerous code points are neutralized before wrapping.
    assert_eq!(format_gfm_code_cell("x\x1b|\u{202E}y\nz"), r"`x\u{001B}\|\u{202E}y\nz`");
}

#[test]
fn fenced_code_block_scales_fence_sanitizes_lang_and_normalizes_eol() {
    assert_eq!(format_fenced_code_block("rust", ""), "```rust\n```");
    assert_eq!(format_fenced_code_block("txt", "x"), "```txt\nx\n```");
    assert_eq!(format_fenced_code_block("txt", "x\n"), "```txt\nx\n```");
    assert_eq!(format_fenced_code_block("txt", "a``b"), "```txt\na``b\n```");
    assert_eq!(format_fenced_code_block("txt", "a```b"), "````txt\na```b\n````");
    assert_eq!(
        format_fenced_code_block("txt", "```\n``````\nend"),
        "```````txt\n```\n``````\nend\n```````"
    );

    // Info string strips backticks and escapes control/bidi characters.
    let nasty_lang = "rs`toml`\n\x1b[0m\u{202E}";
    assert_eq!(
        format_fenced_code_block(nasty_lang, "let x = 1;"),
        "```rstoml\\n\\u{001B}[0m\\u{202E}\nlet x = 1;\n```"
    );

    // Body normalizes CRLF -> LF, preserves tabs, and escapes bare CR / bidi.
    let body = "a\tb\r\nc\rd\x1b[31m\u{202E}\u{E0001}";
    assert_eq!(
        format_fenced_code_block("txt", body),
        "```txt\na\tb\nc\\u{000D}d\\u{001B}[31m\\u{202E}\\u{E0001}\n```"
    );
}
