// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Zero-dependency scanner extracting literal `#[cfg_attr(anneal, ...)]` and
//! `#[anneal::...]` specification attributes and covered function line counts
//! from receipt-bound Rust sources.

use std::collections::BTreeMap;

use crate::schema::{ProvenanceLabel, RustSurfaceSpec};

/// Extract all Anneal specification attributes (`#[cfg_attr(anneal, ...)]` and
/// `#[anneal::X]` for `X` in `spec`, `pure`, `model`, `invariant`,
/// `assume_stub`) attached to `fn` items in `src`, recording enclosing
/// `impl`/`mod` context, per-name ordinal, and non-blank line counts for the
/// spec and the Rust function it covers.
pub fn extract_rust_surface_specs(
    source_path: &str,
    src: &str,
    provenance: ProvenanceLabel,
) -> Vec<RustSurfaceSpec> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut pending_attrs: Vec<String> = Vec::new();
    let mut specs = Vec::new();
    let mut name_ordinals: BTreeMap<String, usize> = BTreeMap::new();
    // Stack of `(brace_depth, context_label)` for enclosing `impl` / `mod`
    // blocks so same-named methods across impls stay distinguishable.
    let mut brace_depth = 0usize;
    let mut scopes: Vec<(usize, String)> = Vec::new();
    let mut pending_scope: Option<String> = None;
    // Track whether the scanner is at an item boundary (start of file or after
    // `{`, `}`, `;`, attributes, visibility, or `unsafe`/`default`) so type-
    // position `impl Trait` (after `->` or `:`) is never misread as an `impl`
    // scope header.
    let mut at_item_start = true;

    while i < len {
        // Skip whitespace and comments.
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if let Some(next) = skip_comment(bytes, i) {
            i = next;
            continue;
        }

        // Skip strings/chars FIRST so raw/byte/c-string prefixes (`r"..."`,
        // `r#"..."#`, `br#"..."#`, `b"..."`, `c"..."`) are never misread as
        // identifiers or unmatched quotes/braces.
        if let Some(next) = skip_string_or_char(bytes, i) {
            pending_attrs.clear();
            at_item_start = false;
            i = next;
            continue;
        }

        // Skip inner attribute `#![...]` without clearing `at_item_start`.
        if bytes[i] == b'#' && i + 2 < len && bytes[i + 1] == b'!' && bytes[i + 2] == b'[' {
            if let Some(end) = scan_balanced_bracket(bytes, i + 2) {
                i = end;
                continue;
            } else {
                break;
            }
        }

        // Check for outer attribute `#[...]` (preserves `at_item_start`).
        if bytes[i] == b'#' && i + 1 < len && bytes[i + 1] == b'[' {
            let start = i;
            if let Some(end) = scan_balanced_bracket(bytes, i + 1) {
                let raw = &src[start..end];
                if is_anneal_spec_attr(raw) {
                    pending_attrs.push(raw.trim().to_owned());
                }
                i = end;
                continue;
            } else {
                break;
            }
        }

        // Track enclosing `impl ... {` and `mod <name> {` scope headers at
        // item position and whole-identifier boundaries so suffixes like
        // `unsafe_impl!`, `foo_mod`, or type-position `-> impl Trait` are
        // never misread as scope headers.
        if pending_attrs.is_empty()
            && let Some((kw, next)) = read_ident(bytes, i)
        {
            if at_item_start {
                if kw == "pub" {
                    let mut j = skip_ws_and_comments(bytes, next);
                    if j < len
                        && bytes[j] == b'('
                        && let Some(end) = scan_balanced_paren(bytes, j)
                    {
                        j = end;
                    }
                    i = j;
                    continue;
                }
                if kw == "unsafe" || kw == "default" {
                    i = next;
                    continue;
                }
                if (kw == "impl" || kw == "mod")
                    && let Some((header, brace_pos)) = scan_scope_header(src, i)
                {
                    pending_scope = Some(header);
                    at_item_start = false;
                    i = brace_pos;
                    continue;
                }
            }
            at_item_start = false;
            i = next;
            continue;
        }

        if bytes[i] == b'{' {
            brace_depth += 1;
            if let Some(label) = pending_scope.take() {
                scopes.push((brace_depth, label));
            }
            at_item_start = true;
            i += 1;
            continue;
        }
        if bytes[i] == b'}' {
            while scopes.last().is_some_and(|(d, _)| *d == brace_depth) {
                scopes.pop();
            }
            brace_depth = brace_depth.saturating_sub(1);
            pending_scope = None;
            at_item_start = true;
            i += 1;
            continue;
        }
        if bytes[i] == b';' {
            pending_attrs.clear();
            at_item_start = true;
            i += 1;
            continue;
        }

        // If we have pending Anneal spec attributes, check whether we are at
        // an item header (`pub`, `const`, `async`, `unsafe`, `extern`, `fn`).
        if !pending_attrs.is_empty() {
            if let Some((fn_name, fn_end)) = try_scan_fn_item(src, i) {
                let fn_slice = &src[i..fn_end];
                let spec_lines: usize =
                    pending_attrs.iter().map(|a| count_non_blank_lines(a)).sum();
                let rust_code_lines = count_non_blank_lines(fn_slice);
                let ordinal = *name_ordinals.entry(fn_name.clone()).or_insert(0);
                *name_ordinals.get_mut(&fn_name).unwrap() += 1;
                let context = if scopes.is_empty() {
                    None
                } else {
                    Some(scopes.iter().map(|(_, s)| s.as_str()).collect::<Vec<_>>().join(" :: "))
                };
                specs.push(RustSurfaceSpec {
                    source_path: source_path.to_owned(),
                    item_name: fn_name,
                    context,
                    ordinal,
                    attributes: std::mem::take(&mut pending_attrs),
                    spec_lines,
                    rust_code_lines,
                    spec_longer_than_code: spec_lines > rust_code_lines,
                    provenance,
                });
                at_item_start = true;
                i = fn_end;
                continue;
            }
            // Non-fn item (for example `struct`, `impl`, `mod`, `const`) clears
            // any pending attributes only when a non-modifier token is hit.
            if let Some((ident, next)) = read_ident(bytes, i) {
                if !is_fn_qualifier(ident) {
                    pending_attrs.clear();
                    if at_item_start
                        && (ident == "impl" || ident == "mod")
                        && let Some((header, brace_pos)) = scan_scope_header(src, i)
                    {
                        pending_scope = Some(header);
                        at_item_start = false;
                        i = brace_pos;
                        continue;
                    }
                    at_item_start = false;
                } else if ident == "pub" {
                    let mut j = skip_ws_and_comments(bytes, next);
                    if j < len
                        && bytes[j] == b'('
                        && let Some(end) = scan_balanced_paren(bytes, j)
                    {
                        j = end;
                    }
                    i = j;
                    continue;
                }
                i = next;
                continue;
            }
            pending_attrs.clear();
        }

        at_item_start = false;
        i += 1;
    }

    specs
}

fn scan_scope_header(src: &str, start: usize) -> Option<(String, usize)> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = start;
    let mut cleaned = String::new();
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut angle = 0usize;
    let mut brace = 0usize;
    while i < len {
        if let Some(next) = skip_comment(bytes, i) {
            cleaned.push(' ');
            i = next;
            continue;
        }
        if let Some(next) = skip_string_or_char(bytes, i) {
            cleaned.push_str(&src[i..next]);
            i = next;
            continue;
        }
        // Treat `->` and `=>` atomically so `>` never decrements `angle`.
        if i + 1 < len && (bytes[i] == b'-' || bytes[i] == b'=') && bytes[i + 1] == b'>' {
            cleaned.push(bytes[i] as char);
            cleaned.push('>');
            i += 2;
            continue;
        }
        let at_depth_zero = paren == 0 && bracket == 0 && angle == 0 && brace == 0;
        match bytes[i] {
            b';' if at_depth_zero => return None,
            b'{' if at_depth_zero => {
                let normalized = cleaned.split_whitespace().collect::<Vec<_>>().join(" ");
                return Some((normalized, i));
            }
            b'}' if brace == 0 => return None,
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'<' => angle += 1,
            b'>' => angle = angle.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            _ => {}
        }
        let ch = src[i..].chars().next()?;
        cleaned.push(ch);
        i += ch.len_utf8();
    }
    None
}

/// Split top-level comma-separated segments inside a token slice, respecting
/// nested delimiters (`()`, `[]`, `{}`), string/char literals, and comments.
fn split_top_level_commas(src: &str) -> Vec<&str> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut i = 0usize;
    let mut paren = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    while i < len {
        if let Some(next) = skip_comment(bytes, i) {
            i = next;
            continue;
        }
        if let Some(next) = skip_string_or_char(bytes, i) {
            i = next;
            continue;
        }
        match bytes[i] {
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b'{' => brace += 1,
            b'}' => brace = brace.saturating_sub(1),
            b',' if paren == 0 && bracket == 0 && brace == 0 => {
                parts.push(src[start..i].trim());
                start = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    let tail = src[start..].trim();
    if !tail.is_empty() || !parts.is_empty() {
        parts.push(tail);
    }
    parts
}

/// Strip comments and whitespace from a small predicate expression so
/// `cfg_attr(anneal, ...)` matches `anneal` cleanly while rejecting compound
/// predicates such as `all(anneal)` or `not(anneal)`.
fn compact_no_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut out = String::new();
    let mut i = 0usize;
    while i < len {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if let Some(next) = skip_comment(bytes, i) {
            i = next;
            continue;
        }
        let ch = src[i..].chars().next().unwrap();
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

/// Match `anneal::<name>` (or `::anneal::<name>`) matching
/// `tools/anneal-spec/lower/src/parse.rs`'s `classify_meta`: `pure` as a bare
/// path, `spec` and `model` as bare paths or list forms `anneal::<name>(...)`,
/// and `invariant` / `assume_stub` as list forms `anneal::<name>(...)`.
fn is_anneal_meta(meta: &str) -> bool {
    let mut rest = meta.trim();
    if let Some(after) = rest.strip_prefix("::") {
        rest = after.trim_start();
    }
    let Some(after_anneal) = rest.strip_prefix("anneal") else {
        return false;
    };
    let after_anneal = after_anneal.trim_start();
    let Some(after_colons) = after_anneal.strip_prefix("::") else {
        return false;
    };
    let after_colons = after_colons.trim_start();
    let Some((name, end_idx)) = read_ident(after_colons.as_bytes(), 0) else {
        return false;
    };
    let tail = after_colons[end_idx..].trim_start();
    match name {
        "pure" => tail.is_empty(),
        "spec" | "model" => tail.is_empty() || (tail.starts_with('(') && tail.ends_with(')')),
        "invariant" | "assume_stub" => tail.starts_with('(') && tail.ends_with(')'),
        _ => false,
    }
}

/// Recognize `#[anneal::X(...)]` and `#[cfg_attr(anneal, anneal::X(...))]`
/// (with exact predicate `anneal`, matching `classify_attr` in `anneal-spec`).
fn is_anneal_spec_attr(raw: &str) -> bool {
    let inner =
        raw.strip_prefix("#[").and_then(|s| s.strip_suffix(']')).map(str::trim).unwrap_or("");
    if inner.is_empty() {
        return false;
    }
    if let Some((head, end_idx)) = read_ident(inner.as_bytes(), 0)
        && head == "cfg_attr"
    {
        let after = inner[end_idx..].trim_start();
        if after.starts_with('(') && scan_balanced_paren(after.as_bytes(), 0) == Some(after.len()) {
            let body = &after[1..after.len() - 1];
            let mut parts = split_top_level_commas(body);
            // Allow an optional trailing comma inside `cfg_attr(anneal, ...,)`.
            if parts.last().is_some_and(|p| p.is_empty()) {
                parts.pop();
            }
            if parts.len() == 2 && compact_no_comments(parts[0]) == "anneal" {
                return is_anneal_meta(parts[1]);
            }
        }
        return false;
    }
    is_anneal_meta(inner)
}

fn is_fn_qualifier(ident: &str) -> bool {
    matches!(
        ident,
        "pub"
            | "crate"
            | "super"
            | "self"
            | "in"
            | "default"
            | "const"
            | "async"
            | "unsafe"
            | "extern"
    )
}

fn count_non_blank_lines(text: &str) -> usize {
    text.lines().filter(|l| !l.trim().is_empty()).count()
}

fn read_ident(bytes: &[u8], start: usize) -> Option<(&str, usize)> {
    if start >= bytes.len() || !(bytes[start].is_ascii_alphabetic() || bytes[start] == b'_') {
        return None;
    }
    let mut j = start + 1;
    while j < bytes.len() && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
        j += 1;
    }
    std::str::from_utf8(&bytes[start..j]).ok().map(|s| (s, j))
}

fn try_scan_fn_item(src: &str, start: usize) -> Option<(String, usize)> {
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = start;

    // Scan leading qualifiers (`pub(...)`, `const`, `async`, `unsafe`,
    // `extern "..."`) until `fn`.
    loop {
        while i < len {
            if bytes[i].is_ascii_whitespace() {
                i += 1;
            } else if let Some(next) = skip_comment(bytes, i) {
                i = next;
            } else {
                break;
            }
        }
        let (ident, next) = read_ident(bytes, i)?;
        if ident == "fn" {
            i = next;
            break;
        }
        if ident == "pub" {
            i = next;
            // Optional visibility `pub(...)`.
            let mut k = i;
            while k < len && bytes[k].is_ascii_whitespace() {
                k += 1;
            }
            if k < len && bytes[k] == b'(' {
                i = scan_balanced_paren(bytes, k)?;
            }
            continue;
        }
        if ident == "extern" {
            i = next;
            let mut k = i;
            while k < len && bytes[k].is_ascii_whitespace() {
                k += 1;
            }
            if k < len && bytes[k] == b'"' {
                i = skip_quoted(bytes, k, b'"')?;
            }
            continue;
        }
        if matches!(ident, "default" | "const" | "async" | "unsafe") {
            i = next;
            continue;
        }
        return None;
    }

    // Read function name after `fn`.
    while i < len {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
        } else if let Some(next) = skip_comment(bytes, i) {
            i = next;
        } else {
            break;
        }
    }
    let (fn_name, next) = read_ident(bytes, i)?;
    i = next;

    // Advance through signature to opening `{` or trailing `;` (signature-only
    // declarations such as trait methods or `external_spec!`).
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    while i < len {
        if let Some(next) = skip_comment(bytes, i) {
            i = next;
            continue;
        }
        if let Some(next) = skip_string_or_char(bytes, i) {
            i = next;
            continue;
        }
        match bytes[i] {
            b'(' => {
                paren_depth += 1;
                i += 1;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                i += 1;
            }
            b'[' => {
                bracket_depth += 1;
                i += 1;
            }
            b']' => {
                bracket_depth = bracket_depth.saturating_sub(1);
                i += 1;
            }
            b';' if paren_depth == 0 && bracket_depth == 0 => {
                return Some((fn_name.to_owned(), i + 1));
            }
            b'{' if paren_depth == 0 && bracket_depth == 0 => {
                let body_end = scan_balanced_brace(bytes, i)?;
                return Some((fn_name.to_owned(), body_end));
            }
            _ => i += 1,
        }
    }
    None
}

fn skip_ws_and_comments(bytes: &[u8], mut i: usize) -> usize {
    let len = bytes.len();
    while i < len {
        if bytes[i].is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if let Some(next) = skip_comment(bytes, i) {
            i = next;
            continue;
        }
        break;
    }
    i
}

fn skip_comment(bytes: &[u8], start: usize) -> Option<usize> {
    let len = bytes.len();
    if start + 1 >= len || bytes[start] != b'/' {
        return None;
    }
    if bytes[start + 1] == b'/' {
        let mut i = start + 2;
        while i < len && bytes[i] != b'\n' {
            i += 1;
        }
        return Some(i);
    }
    if bytes[start + 1] == b'*' {
        let mut depth = 1usize;
        let mut i = start + 2;
        while i + 1 < len && depth > 0 {
            if bytes[i] == b'/' && bytes[i + 1] == b'*' {
                depth += 1;
                i += 2;
            } else if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                depth -= 1;
                i += 2;
            } else {
                i += 1;
            }
        }
        return Some(if depth == 0 { i } else { len });
    }
    None
}

fn skip_quoted(bytes: &[u8], start: usize, quote: u8) -> Option<usize> {
    if start >= bytes.len() || bytes[start] != quote {
        return None;
    }
    let mut i = start + 1;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i = (i + 2).min(bytes.len());
            continue;
        }
        if bytes[i] == quote {
            return Some(i + 1);
        }
        i += 1;
    }
    None
}

fn skip_string_or_char(bytes: &[u8], start: usize) -> Option<usize> {
    let len = bytes.len();
    if start >= len {
        return None;
    }
    // Raw string `r#"..."#`, `br#"..."#`, or `cr#"..."#`.
    let raw_pos = if bytes[start] == b'r' {
        Some(start + 1)
    } else if matches!(bytes[start], b'b' | b'c') && start + 1 < len && bytes[start + 1] == b'r' {
        Some(start + 2)
    } else {
        None
    };
    if let Some(mut j) = raw_pos {
        let mut hashes = 0usize;
        while j < len && bytes[j] == b'#' {
            hashes += 1;
            j += 1;
        }
        if j < len && bytes[j] == b'"' {
            j += 1;
            while j < len {
                if bytes[j] == b'"' {
                    let mut matched = 0usize;
                    while matched < hashes
                        && j + 1 + matched < len
                        && bytes[j + 1 + matched] == b'#'
                    {
                        matched += 1;
                    }
                    if matched == hashes {
                        return Some(j + 1 + hashes);
                    }
                }
                j += 1;
            }
            return Some(len);
        }
    }
    // Byte/C string `b"..."`, `c"..."`, or byte char `b'a'`.
    if matches!(bytes[start], b'b' | b'c') && start + 1 < len && bytes[start + 1] == b'"' {
        return skip_quoted(bytes, start + 1, b'"').or(Some(len));
    }
    if bytes[start] == b'b' && start + 1 < len && bytes[start + 1] == b'\'' {
        return skip_quoted(bytes, start + 1, b'\'');
    }
    if bytes[start] == b'"' {
        return skip_quoted(bytes, start, b'"').or(Some(len));
    }
    // Char literal `'a'` or `'\n'` (avoid treating lifetimes `'a` as chars).
    if bytes[start] == b'\'' {
        if start + 2 < len && bytes[start + 1] != b'\\' && bytes[start + 2] == b'\'' {
            return Some(start + 3);
        }
        if start + 1 < len && bytes[start + 1] == b'\\' {
            return skip_quoted(bytes, start, b'\'');
        }
    }
    None
}

fn scan_balanced(bytes: &[u8], start: usize, open: u8, close: u8) -> Option<usize> {
    if start >= bytes.len() || bytes[start] != open {
        return None;
    }
    let mut depth = 0usize;
    let mut i = start;
    while i < bytes.len() {
        if let Some(next) = skip_comment(bytes, i) {
            i = next;
            continue;
        }
        if let Some(next) = skip_string_or_char(bytes, i) {
            i = next;
            continue;
        }
        if bytes[i] == open {
            depth += 1;
        } else if bytes[i] == close {
            depth -= 1;
            if depth == 0 {
                return Some(i + 1);
            }
        }
        i += 1;
    }
    None
}

fn scan_balanced_bracket(bytes: &[u8], start: usize) -> Option<usize> {
    scan_balanced(bytes, start, b'[', b']')
}

fn scan_balanced_paren(bytes: &[u8], start: usize) -> Option<usize> {
    scan_balanced(bytes, start, b'(', b')')
}

fn scan_balanced_brace(bytes: &[u8], start: usize) -> Option<usize> {
    scan_balanced(bytes, start, b'{', b'}')
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_spec_and_flags_spec_longer_than_code() {
        let src = r#"
#[anneal::spec(
    total,
    requires(a <= 100),
    requires(b <= 100),
    ensures(|ret| ret == a + b)
)]
pub fn add_small(a: u32, b: u32) -> u32 {
    a + b
}

#[anneal::spec(total)]
pub fn multi_line(x: u32) -> u32 {
    let y = x.wrapping_add(1);
    let z = y.wrapping_mul(2);
    z
}
"#;
        let specs = extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound);
        assert_eq!(specs.len(), 2);
        assert_eq!(specs[0].item_name, "add_small");
        assert_eq!(specs[0].spec_lines, 6);
        assert_eq!(specs[0].rust_code_lines, 3);
        assert!(specs[0].spec_longer_than_code);

        assert_eq!(specs[1].item_name, "multi_line");
        assert_eq!(specs[1].spec_lines, 1);
        assert_eq!(specs[1].rust_code_lines, 5);
        assert!(!specs[1].spec_longer_than_code);
    }

    #[test]
    fn scope_tracker_respects_ident_boundaries_and_strips_comments() {
        let src = r#"
unsafe_impl!(Foo for Bar { });
fn foo_impl() {}
fn x_mod() {
    #[anneal::spec(total)]
    fn inner() {}
}
impl /* leading comment */ Trait // line comment
    for Type {
    #[anneal::spec(total)]
    fn method(&self) {}
}
"#;
        let specs = extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound);
        assert_eq!(specs.len(), 2);
        assert_eq!(specs[0].item_name, "inner");
        assert_eq!(specs[0].context, None);
        assert_eq!(specs[1].item_name, "method");
        assert_eq!(specs[1].context.as_deref(), Some("impl Trait for Type"));
    }

    #[test]
    fn raw_strings_before_spec_do_not_desync_scanner() {
        let src = r####"
const A: &str = r"\";
const B: &str = r#""{"#;
const C: &[u8] = br#"}"}"#;

impl Foo {
    #[anneal::spec(total)]
    pub fn after_raw_strings() {}
}
"####;
        let specs = extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound);
        assert_eq!(specs.len(), 1);
        assert_eq!(specs[0].item_name, "after_raw_strings");
        assert_eq!(specs[0].context.as_deref(), Some("impl Foo"));
    }

    #[test]
    fn extracts_cfg_attr_anneal_forms_and_rejects_non_matching_predicates() {
        let src = r#"
#[cfg_attr(
    anneal,
    anneal::spec(
        total,
        requires(x < 10),
        ensures(|ret| ret == x + 1)
    )
)]
pub fn inc(x: u32) -> u32 {
    x + 1
}

#[cfg_attr(anneal, anneal::pure)]
#[cfg_attr(anneal, anneal::spec(vacuous_ok = "demo"))]
pub fn helper(x: u32) -> u32 {
    x
}

#[cfg_attr(anneal, anneal::spec)]
pub fn bare_spec() {}

#[cfg_attr(all(anneal), anneal::spec(total))]
pub fn compound_pred_ignored() {}

#[cfg_attr(not(anneal), anneal::spec(total))]
pub fn negated_pred_ignored() {}

#[anneal::requires(x > 0)]
pub fn nonexistent_path_ignored(x: u32) -> u32 {
    x
}
"#;
        let specs = extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound);
        assert_eq!(specs.len(), 3, "got {specs:?}");
        assert_eq!(specs[0].item_name, "inc");
        assert_eq!(specs[0].spec_lines, 8);
        assert_eq!(specs[0].rust_code_lines, 3);
        assert!(specs[0].spec_longer_than_code);

        assert_eq!(specs[1].item_name, "helper");
        assert_eq!(specs[1].attributes.len(), 2);
        assert!(!specs[1].spec_longer_than_code);

        assert_eq!(specs[2].item_name, "bare_spec");
        assert_eq!(specs[2].attributes.len(), 1);
    }

    #[test]
    fn scans_array_impl_headers_and_ignores_type_position_impl_trait() {
        let src = r#"
#![allow(dead_code)]

pub fn make_iter(x: impl Copy) -> impl Iterator<Item = u8> {
    #[anneal::spec(total)]
    fn inner() {}
    inner();
    let _ = x;
    core::iter::empty()
}

impl Tr for [u8; 4] {
    #[anneal::spec(total, ensures(|ret| ret == 4))]
    fn m(&self) -> usize {
        4
    }
}

unsafe impl<const N: usize> Tr for [u8; N] where [u8; N]: Sized {
    #[anneal::spec(total)]
    fn len_const(&self) -> usize {
        N
    }
}
"#;
        let specs = extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound);
        assert_eq!(specs.len(), 3, "got {specs:?}");
        // `-> impl Iterator<Item = u8>` must NOT create a fake scope.
        assert_eq!(specs[0].item_name, "inner");
        assert_eq!(specs[0].context, None);
        // `impl Tr for [u8; 4]` semicolon inside `[u8; 4]` must NOT abort the
        // scope header.
        assert_eq!(specs[1].item_name, "m");
        assert_eq!(specs[1].context.as_deref(), Some("impl Tr for [u8; 4]"));
        assert_eq!(specs[2].item_name, "len_const");
        assert_eq!(
            specs[2].context.as_deref(),
            Some("impl<const N: usize> Tr for [u8; N] where [u8; N]: Sized")
        );
    }
}
