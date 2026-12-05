// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering Lean comment, string, character-literal, and
//! identifier-prime lexing boundary cases in `inputs::strip_lean_comments` via
//! `build_statement`.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{RenderInputs, build_statement};
use serde_json::{Value, json};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let p = format!("anneal-stmt-lean-lex-{tag}-{}-{id}", std::process::id());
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

fn clean_receipt_pair(dir: &Path, tag: &str) -> (PathBuf, PathBuf) {
    let mut raw: Value =
        serde_json::from_str(include_str!("fixtures/zerocopy_split_at/receipt.json")).unwrap();
    let mut insp: Value =
        serde_json::from_str(include_str!("fixtures/zerocopy_split_at/inspect.json")).unwrap();
    raw["audit"].as_object_mut().unwrap().insert("specificationUserDecls".into(), json!([]));
    insp["receipt"].as_object_mut().unwrap().insert("specification_user_decls".into(), json!([]));
    let bytes = serde_json::to_vec_pretty(&raw).unwrap();
    let sha = anneal_statement::sha256::sha256_hex(&bytes);
    insp.as_object_mut().unwrap().insert("receipt_sha256".into(), json!(sha));
    let (rp, ip) = (dir.join(format!("{tag}_r.json")), dir.join(format!("{tag}_i.json")));
    fs::write(&rp, bytes).unwrap();
    fs::write(&ip, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();
    (rp, ip)
}

fn extract_decls(dir: &Path, tag: &str, lean_src: &str) -> Vec<String> {
    let (rp, ip) = clean_receipt_pair(dir, tag);
    let sl = dir.join(format!("{tag}.lean"));
    fs::write(&sl, lean_src).unwrap();
    let inputs = RenderInputs {
        receipt_path: rp,
        inspect_json_path: Some(ip),
        cargo_anneal_bin: None,
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: Some(sl),
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    };
    build_statement(&inputs).unwrap().claim.lean_names
}

#[test]
fn short_eof_and_unterminated_inputs_never_panic() {
    let tmp = TempDir::new("eof");
    for (tag, src) in [
        ("eof_bs", "\"\\"),
        ("eof_q", "\""),
        ("eof_sq", "'"),
        ("eof_sq_bs", "'\\"),
        ("eof_sq_bs_x", "'\\x"),
        ("eof_sq_a", "'a"),
        ("eof_sq_u", "'\u{00e9}"),
        ("eof_line_cmt", "-- tail"),
        ("str_esc_a", "\"\\a\""),
        ("esc_q_two", "  '\\\"'"),
        ("hex_two", "  '\\x22'"),
    ] {
        let decls = extract_decls(&tmp.0, tag, src);
        assert!(decls.is_empty(), "{tag}: unexpected {decls:?}");
    }
}

#[test]
fn string_escapes_primes_and_char_escapes_guard_block_comments() {
    let tmp = TempDir::new("guard-cmt");
    for (tag, prefix) in [
        ("hex_rel1", "   '\\x\n'\"'"),
        ("hex_three_nl", "   '\\x0\n' "),
        ("minus_block", "-"),
        ("str_esc_gt", "\"\\\"a\""),
        ("str_close_ne", "\"ab\""),
        ("prime_q", "#check q''\"'\""),
        ("alnum_q", "#check a'\"'\""),
        ("esc_q_zero", "'\\\"'"),
        ("esc_q_two_c", "  '\\\"'"),
        ("esc_q_mid", "#check 01234567 '\\\"'"),
        ("hex_three_q", "   '\\x0\"'\"'a\""),
        ("char_zero", "'\"'"),
        ("char_nl_mid", "  '\n'\"'"),
        ("char_nl_prev", "\n'\"'"),
        ("char_utf8_prev", "\u{00e9}'\"'"),
        ("char_utf8_body", "'\u{00e9}'\"'\""),
        ("char_utf8_off", "  '\u{00e9}'\"'\""),
    ] {
        let sep = if tag == "minus_block" || tag == "hex_three_nl" { "" } else { "\n" };
        let src =
            format!("{prefix}{sep}/-\ndef h_{tag} : Nat := 0\n-/\ndef vis_{tag} : Nat := 0\n");
        let decls = extract_decls(&tmp.0, tag, &src);
        assert_eq!(decls, vec![format!("vis_{tag}")], "{tag}: {decls:?}");
    }
}

#[test]
fn utf8_escape_and_hex_zero_preserve_subsequent_declarations() {
    let tmp = TempDir::new("preserve");
    for (tag, src, expected) in [
        ("utf8_esc", "\"\\\u{00e9}\" /- c -/\ndef ok_utf8_esc : Nat := 0\n", "ok_utf8_esc"),
        ("hex_zero", "'\\x2f'\ndef ok_hex0 : Nat := 0\n", "ok_hex0"),
        ("str_qmul", " \"/-\"\ndef ok_qmul : Nat := 0\n", "ok_qmul"),
    ] {
        let decls = extract_decls(&tmp.0, tag, src);
        assert_eq!(decls, vec![expected], "{tag}: {decls:?}");
    }
}
