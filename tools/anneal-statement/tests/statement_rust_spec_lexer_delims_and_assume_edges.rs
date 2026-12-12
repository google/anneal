// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_statement::rust_spec` covering `cfg_attr`
//! delimiter splitting, `assume_stub` and `pure` metadata parsing, string and
//! char literal boundary scanning, inner attributes, visibility scopes, and
//! duplicate-name ordinals.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    ProvenanceLabel, RenderInputs, build_statement, rust_spec::extract_rust_surface_specs,
    sha256::sha256_hex,
};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let p = format!("anneal-stmt-rust-spec-{tag}-{}-{id}", std::process::id());
        let dir = std::env::temp_dir().canonicalize().unwrap().join(p);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn fixture_pair() -> (Value, Value) {
    let r = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/receipt.json")).unwrap();
    let i = serde_json::from_str(include_str!("fixtures/zerocopy_split_at/inspect.json")).unwrap();
    (r, i)
}

fn write_pair(dir: &Path, tag: &str, raw: &Value, mut insp: Value) -> (PathBuf, PathBuf) {
    let bytes = serde_json::to_vec_pretty(raw).unwrap();
    insp.as_object_mut().unwrap().insert("receipt_sha256".into(), json!(sha256_hex(&bytes)));
    let (rp, ip) = (dir.join(format!("{tag}_r.json")), dir.join(format!("{tag}_i.json")));
    fs::write(&rp, bytes).unwrap();
    fs::write(&ip, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();
    (rp, ip)
}

fn build_with_source(
    dir: &Path,
    tag: &str,
    rust_src: &str,
) -> anneal_statement::VerificationStatement {
    let (mut raw, mut insp) = fixture_pair();
    let root = dir.join(tag);
    fs::create_dir_all(root.join("src")).unwrap();
    fs::write(root.join("src/lib.rs"), rust_src).unwrap();
    let srcs = json!([{"relative_path": "src/lib.rs", "sha256": sha256_hex(rust_src.as_bytes())}]);
    raw.as_object_mut().unwrap().insert("sources".into(), srcs.clone());
    insp.as_object_mut().unwrap()["receipt"]
        .as_object_mut()
        .unwrap()
        .insert("sources".into(), srcs);
    let (rp, ip) = write_pair(dir, tag, &raw, insp);
    build_statement(&RenderInputs {
        receipt_path: rp,
        inspect_json_path: Some(ip),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: Some(root),
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap()
}

fn extracted_names(src: &str) -> Vec<String> {
    extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound)
        .into_iter()
        .map(|s| s.item_name)
        .collect()
}

#[test]
fn cfg_attr_split_top_level_commas_delimiters_and_trailing_commas() {
    let src = r#"
#[cfg_attr(anneal, anneal::spec(requires(f([[1, 2]], {{ x, y }}))))]
fn nested_brackets_and_braces() {}

// Top-level brackets/braces outside `(...)` must shield inner commas.
#[cfg_attr(anneal, anneal::spec(x)[1, 2]())]
fn top_level_bracket_comma() {}

#[cfg_attr(anneal, anneal::spec(x){1, 2}())]
fn top_level_brace_comma() {}

// Closing delimiters must pop depth so trailing `, (extra)` still splits.
#[cfg_attr(anneal, anneal::spec(x)[0], (extra))]
fn extra_after_bracket_ignored() {}

#[cfg_attr(anneal, anneal::spec(x){0}, (extra))]
fn extra_after_brace_ignored() {}

#[cfg_attr(anneal, anneal::spec(x), (extra))]
fn extra_after_paren_ignored() {}

#[cfg_attr(anneal, anneal::pure,)]
fn single_trailing_comma_ok() {}

#[cfg_attr(anneal, anneal::pure, ,)]
fn double_trailing_comma_ignored() {}

#[cfg_attr(anneal)]
fn missing_meta_ignored() {}

#[cfg_attr()]
fn empty_cfg_attr_ignored() {}

#[cfg_attr(all(a, b), anneal::spec(requires(f([[1, 2]], {{ x, y }}))))]
fn compound_cfg_pred_ignored() {}
"#;
    assert_eq!(
        extracted_names(src),
        vec![
            "nested_brackets_and_braces",
            "top_level_bracket_comma",
            "top_level_brace_comma",
            "single_trailing_comma_ok",
        ]
    );
}

#[test]
fn assume_stub_feature_vacuous_ok_and_pure_meta_forms() {
    let src = r#"
#[anneal::assume_stub(reason = "r")]
fn direct_assume_stub() {}

#[cfg_attr(anneal, anneal::assume_stub(reason = "r"))]
fn cfg_assume_stub() {}

#[::anneal::assume_stub(reason = "r")]
fn rooted_assume_stub() {}

#[anneal::feature(name = "f")]
fn feature_attr() {}

#[anneal::vacuous_ok(reason = "r")]
fn vacuous_attr() {}

#[cfg_attr(anneal, anneal::pure)]
fn cfg_pure_attr() {}

#[anneal::assume_stub]
fn bare_assume_stub_ignored() {}

#[anneal::pure(unexpected)]
fn pure_with_args_ignored() {}

#[anneal::assume_stub(reason = "r") trailing]
fn assume_stub_trailing_ignored() {}

#[anneal::assume_stub leading(reason = "r")]
fn assume_stub_leading_ignored() {}

#[anneal::spec(total) trailing]
fn spec_trailing_ignored() {}

#[anneal::spec leading(total)]
fn spec_leading_ignored() {}
"#;
    assert_eq!(
        extracted_names(src),
        vec![
            "direct_assume_stub",
            "cfg_assume_stub",
            "rooted_assume_stub",
            "feature_attr",
            "vacuous_attr",
            "cfg_pure_attr",
        ]
    );

    let tmp = TempDir::new("build");
    let stmt_src = r#"
#[anneal::assume_stub(reason = "r")]
#[cfg_attr(anneal, anneal::pure)]
pub fn stubbed() {}
"#;
    let stmt = build_with_source(&tmp.0, "assume", stmt_src);
    assert_eq!(stmt.claim.rust_surface_specs.len(), 1);
    let sp = &stmt.claim.rust_surface_specs[0];
    assert_eq!(sp.item_name, "stubbed");
    assert_eq!(sp.attributes.len(), 2);
    assert!(sp.spec_longer_than_code);
    assert_eq!(stmt.claim.spec_bloat_warnings.len(), 1);
    assert_eq!(stmt.claim.spec_bloat_warnings[0].item_name, "stubbed");
}

#[test]
fn char_quote_raw_byte_c_string_and_ident_boundary_edges() {
    // Plain char at byte offset 0 and escaped char at byte offset 0 catch
    // `start - 1` underflows and `==`/`!=` escape-branch flips.
    let at_zero = "'a';\n#[anneal::spec(total)]\nfn after_zero_char() {}\n";
    assert_eq!(extracted_names(at_zero), vec!["after_zero_char"]);
    let esc_zero =
        "'\\n';\n#[anneal::spec(total)]\nfn after_esc_zero() {}\nconst TAIL: char = 'x';\n";
    assert_eq!(extracted_names(esc_zero), vec!["after_esc_zero"]);
    assert_eq!(extracted_names("#[anneal::pure]\nfn eof_q1() {}\n'a"), vec!["eof_q1"]);
    assert_eq!(extracted_names("#[anneal::pure]\nfn eof_q2() {}\n'"), vec!["eof_q2"]);

    // Escaped quote followed immediately by `'"'` catches `start * 1` vs
    // `start + 1` in `skip_string_or_char`, which otherwise swallows `"`.
    let esc_pair = "\
const PAIR: (char, char) = ('\\'','\"');
#[anneal::spec(total)]
fn after_escaped_pair() {}
";
    assert_eq!(extracted_names(esc_pair), vec!["after_escaped_pair"]);

    // Byte-offset-1 quote literal before spec attribute.
    let off_one = " '\"';\n#[anneal::spec(requires(true))]\nfn g() {}\n";
    assert_eq!(extracted_names(off_one), vec!["g"]);

    // Leading-newline ident plus single-char and underscore-digit idents.
    let ident_src = "\n#[anneal::pure]\nfn a() {}\n#[anneal::pure]\nfn _0_x() {}\n";
    assert_eq!(extracted_names(ident_src), vec!["a", "_0_x"]);

    // Prefixed string/char literals with `{`, `}`, `"` must not desync scope,
    // and lifetime `'a` before `)` inside `#[...]` must not be skipped as char.
    let lit_src = r###"
const A: u8 = b'"';
const B: &[u8] = b"{}\"";
const C: &core::ffi::CStr = c"{}\"";
const D: &str = r##""}#""##;
const E: &[u8] = br#"}"#;
const F: &core::ffi::CStr = cr#"}"#;

#[anneal::spec(requires(check('a)))]
pub fn after_prefixed_lits() {}
"###;
    let specs = extract_rust_surface_specs("src/lib.rs", lit_src, ProvenanceLabel::SidecarBound);
    assert_eq!(specs.len(), 1);
    assert_eq!(specs[0].item_name, "after_prefixed_lits");
    assert_eq!(specs[0].context, None);
}

#[test]
fn inner_attributes_and_pub_visibility_scope_edges() {
    let src = r#"
#![doc = "["]
#![anneal::spec(total)]
fn inner_attr_must_not_attach() {}

#[anneal::pure]
fn after_inner_attrs() {}

pub(crate) mod plain_mod {
    #[anneal::spec(total)]
    fn dup() {}
}

#[anneal::pure]
pub(crate) mod attr_mod {
    #[anneal::spec(total)]
    fn dup() {}
}

#[anneal::spec(total)]
pub(in crate::plain_mod) fn dup() {}
"#;
    let specs = extract_rust_surface_specs("src/lib.rs", src, ProvenanceLabel::SidecarBound);
    let summary: Vec<(&str, Option<&str>, usize)> =
        specs.iter().map(|s| (s.item_name.as_str(), s.context.as_deref(), s.ordinal)).collect();
    assert_eq!(
        summary,
        vec![
            ("after_inner_attrs", None, 0),
            ("dup", Some("mod plain_mod"), 0),
            ("dup", Some("mod attr_mod"), 1),
            ("dup", None, 2),
        ]
    );
}
