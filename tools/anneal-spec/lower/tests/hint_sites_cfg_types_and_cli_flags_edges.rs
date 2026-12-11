// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `hint_sites` CFG/type parsing, `diag` UTF-8 spans and
//! warning rendering, `closure::render_spec_closure_golden`, and CLI flags.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_spec_lower::{
    closure::{render_spec_closure_golden, ClosureDecl, ClosureEntry},
    diag::{Diagnostic, SourceMap, SrcSpan},
    hint_sites::{body_cfgs_from_capture_json, CaptureLocalTy, HintSiteError},
};
use proc_macro2::Span;
use serde_json::{json, Value};

static NEXT_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("anneal-hcfg-cli-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-spec-lower"))
        .args(args)
        .output()
        .expect("invoke anneal-spec-lower")
}

#[test]
fn body_cfgs_terminators_and_local_ty_projections() {
    let valid_cap = json!({
        "program": {
            "bodies": [{
                "identity": "rust-path-v1::demo",
                "local_tys": [
                    { "kind": "overflow_pair", "width": "i8", "signed": true },
                    { "kind": "rec_adt", "defn": {
                        "kind": "tuple",
                        "fields": [{ "kind": "int" }, { "kind": "bool" }]
                    }},
                    { "kind": "rec_adt" },
                    { "kind": "raw_ptr", "elem": { "kind": "str" } },
                    { "kind": "box", "elem": { "kind": "slice" } },
                    { "kind": "box", "pointee": { "kind": "vec" } },
                    { "kind": "array" }
                ],
                "blocks": [
                    { "statements": [], "terminator": { "kind": "drop", "target": 1 } },
                    { "statements": [], "terminator": { "kind": "assert", "target": 2 } },
                    { "statements": [], "terminator": { "kind": "sysroot_call", "target": 3 } },
                    { "statements": [], "terminator": { "kind": "call_ne", "target": 4 } },
                    { "statements": [], "terminator": { "kind": "call_via", "target": 5 } },
                    { "statements": [], "terminator": { "kind": "sysroot_call", "target": null } },
                    { "statements": [], "terminator": { "kind": "call_ne", "target": null } },
                    { "statements": [], "terminator": { "kind": "call_via", "target": null } }
                ]
            }]
        }
    })
    .to_string();

    let cfgs = body_cfgs_from_capture_json(&valid_cap).expect("valid capture");
    let cfg = &cfgs["rust-path-v1::demo"];
    assert_eq!(
        cfg.block_succs,
        vec![vec![1], vec![2], vec![3], vec![4], vec![5], vec![], vec![], vec![]]
    );
    assert_eq!(
        cfg.local_tys,
        vec![
            CaptureLocalTy::Tuple(vec![CaptureLocalTy::Int, CaptureLocalTy::Bool]),
            CaptureLocalTy::Tuple(vec![CaptureLocalTy::Int, CaptureLocalTy::Bool]),
            CaptureLocalTy::Other,
            CaptureLocalTy::Ptr(Box::new(CaptureLocalTy::UnsizedSlice)),
            CaptureLocalTy::Ptr(Box::new(CaptureLocalTy::UnsizedSlice)),
            CaptureLocalTy::Ptr(Box::new(CaptureLocalTy::SizedSeq)),
            CaptureLocalTy::SizedSeq,
        ]
    );
    assert_eq!(cfg.local_tys[0].project_fields(&[1]), Some(&CaptureLocalTy::Bool));
    assert_eq!(cfg.local_tys[1].project_fields(&[2]), None);
    assert_eq!(cfg.local_tys[6].project_fields(&[0]), None);
    assert_eq!(cfg.local_tys[3].pointee(), Some(&CaptureLocalTy::UnsizedSlice));
    assert_eq!(cfg.local_tys[4].pointee(), Some(&CaptureLocalTy::UnsizedSlice));
    assert_eq!(cfg.local_tys[5].pointee(), Some(&CaptureLocalTy::SizedSeq));
    assert_eq!(cfg.local_tys[6].pointee(), None);

    for (label, term) in [
        ("sysroot_call missing", r#"{"kind":"sysroot_call"}"#),
        ("sysroot_call oob", r#"{"kind":"sysroot_call","target":1}"#),
        ("call_ne missing", r#"{"kind":"call_ne"}"#),
        ("call_ne oob", r#"{"kind":"call_ne","target":1}"#),
        ("call_via missing", r#"{"kind":"call_via"}"#),
        ("call_via oob", r#"{"kind":"call_via","target":1}"#),
        ("switch_int non-array", r#"{"kind":"switch_int","targets":[7],"otherwise":0}"#),
        ("switch_int bad-len", r#"{"kind":"switch_int","targets":[["0",0,0]],"otherwise":0}"#),
    ] {
        let term_val: Value = serde_json::from_str(term).unwrap();
        let raw = json!({
            "program": { "bodies": [{
                "identity": "rust-path-v1::bad",
                "blocks": [{ "statements": [], "terminator": term_val }]
            }] }
        })
        .to_string();
        assert!(
            matches!(
                body_cfgs_from_capture_json(&raw),
                Err(HintSiteError::InvalidCaptureSchema(_))
            ),
            "{label}: expected InvalidCaptureSchema"
        );
    }
}

#[test]
fn diag_utf8_spans_join_warning_display_and_syn_error() {
    let a = SrcSpan { start_byte: 4, end_byte: 8, lo_line: 1, lo_col: 5, hi_line: 1, hi_col: 9 };
    let b = SrcSpan { start_byte: 12, end_byte: 20, lo_line: 2, lo_col: 1, hi_line: 2, hi_col: 9 };
    let joined = a.join(b);
    assert_eq!(joined, b.join(a));
    assert_eq!(
        joined,
        SrcSpan { start_byte: 4, end_byte: 20, lo_line: 1, lo_col: 5, hi_line: 2, hi_col: 9 }
    );

    // Multi-byte UTF-8 (`\u{00E9}` is 2 bytes, 1 Unicode scalar).
    let src = "fn f() {\n    let s = \"\u{00E9}\"; let after = 1;\n}\n";
    let file: syn::File = syn::parse_str(src).expect("parse utf8 source");
    let syn::Item::Fn(item_fn) = &file.items[0] else { panic!("expected fn") };
    let syn::Stmt::Local(second_let) = &item_fn.block.stmts[1] else { panic!("expected let") };
    let syn::Pat::Ident(ident_pat) = &second_let.pat else { panic!("expected ident") };
    let map = SourceMap::new(src);
    let sp = map.span(ident_pat.ident.span());
    assert_eq!(&src[sp.start_byte..sp.end_byte], "after");
    assert_eq!((sp.start_byte, sp.end_byte), (31, 36));
    assert_eq!((sp.lo_line, sp.lo_col, sp.hi_col), (2, 22, 27));

    let diag = Diagnostic::new("W_TEST_CODE", ident_pat.ident.span(), "sample msg")
        .help("line one\nline two");
    let expected = [
        "warning[W_TEST_CODE]: sample msg",
        " --> lib.rs:2:22",
        "  |",
        "2 |     let s = \"\u{00E9}\"; let after = 1;",
        "  |                      ^^^^^",
        "  = help: line one",
        "          line two",
        "",
    ]
    .join("\n");
    assert_eq!(diag.render_warning("lib.rs", &map), expected);
    assert_eq!(diag.to_string(), "error[W_TEST_CODE]: sample msg (help: line one\nline two)");

    let plain = Diagnostic::new("E_PLAIN", Span::call_site(), "bare msg");
    assert_eq!(plain.to_string(), "error[E_PLAIN]: bare msg");

    let Err(syn_err) = syn::parse_str::<syn::ItemFn>("fn {") else { panic!("expected syn error") };
    let from_syn = Diagnostic::from(syn_err);
    assert_eq!(from_syn.code, "E_ANNEAL_SPEC_SYNTAX");
    assert!(!from_syn.message.is_empty());
}

fn entry(identity: &str, safety_clauses: Vec<String>, safety_doc: Option<String>) -> ClosureEntry {
    ClosureEntry {
        identity: identity.to_owned(),
        signature: "Unit -> Unit".to_owned(),
        is_unsafe: !safety_clauses.is_empty(),
        safety_pre: (!safety_clauses.is_empty()).then(|| "x != 0".to_owned()),
        behavior_pre: None,
        post_return: None,
        max_steps: None,
        terminates: true,
        no_unwind: true,
        no_abort: true,
        require_inhabited: true,
        safety_clauses,
        safety_doc,
    }
}

#[test]
fn render_spec_closure_golden_empty_safety_and_sorted_decls() {
    let decls = vec![
        ClosureDecl { name: "z_helper".to_owned(), kind: "def" },
        ClosureDecl { name: "a_spec".to_owned(), kind: "theorem" },
    ];
    let entries = vec![
        entry(
            "rust-path-v1::with_safety",
            vec!["x != 0".to_owned()],
            Some("/// # Safety\n/// - `x != 0`".to_owned()),
        ),
        entry("rust-path-v1::no_safety", Vec::new(), Some("ignored when clauses empty".to_owned())),
    ];
    let raw = render_spec_closure_golden("Spec", "", &decls, &entries, &[], &["safe"], &[], false);
    let doc: Value = serde_json::from_str(&raw).expect("parse golden JSON");
    assert_eq!(doc["root_spec_module"]["trailing_newline"], false);
    assert_eq!(doc["root_spec_module"]["lines"], json!([]));
    assert_eq!(
        doc["user_declarations"],
        json!([
            { "module": "Spec", "name": "Spec.a_spec", "kind": "theorem" },
            { "module": "Spec", "name": "Spec.z_helper", "kind": "def" },
        ])
    );
    let contracts = doc["non_normative_context"]["expanded_contracts"].as_array().unwrap();
    assert_eq!(contracts[0]["safety_clauses"], json!(["x != 0"]));
    assert_eq!(contracts[0]["safety_doc"], "/// # Safety\n/// - `x != 0`");
    assert!(contracts[1].get("safety_clauses").is_none());
    assert!(contracts[1].get("safety_doc").is_none());
}

#[test]
fn cli_flag_contracts_errors_warnings_allow_and_hints_out() {
    let tmp = TempDir::new("cli");
    let src_path = tmp.path().join("lib.rs");
    let cap_path = tmp.path().join("capture.json");
    let hsm_path = tmp.path().join("mir_span_map.json");
    let exp_path = tmp.path().join("expanded.json");
    let warn_dir = tmp.path().join("warn_out");
    let out_dir = tmp.path().join("out");
    let hints_out = tmp.path().join("custom/Hints.lean");

    let rs = "#[cfg_attr(anneal, anneal::spec(safety_requires(x != 0u64)))]\n\
              pub unsafe fn f(x: u64) -> u64 {\n    anneal::proof_assert!(x != 0u64);\n    x\n}\n";
    let lo = rs.find("anneal::proof_assert!(x != 0u64);").unwrap();
    let hi = lo + "anneal::proof_assert!(x != 0u64);".len();
    fs::write(&src_path, rs).expect("write rs");
    let u64_ty = json!({ "kind": "int", "width": "i64", "signed": false });
    fs::write(
        &cap_path,
        json!({
            "program": {
                "mir_profile_version": 2,
                "scope": "unit",
                "bodies": [{
                    "identity": "rust-path-v1::f",
                    "is_unsafe": true,
                    "is_external": false,
                    "arg_count": 1,
                    "local_tys": [&u64_ty, &u64_ty],
                    "blocks": [{
                        "statements": [{ "kind": "nop" }],
                        "terminator": { "kind": "ret" }
                    }]
                }]
            }
        })
        .to_string(),
    )
    .expect("write capture");
    let (src_s, cap_s, hsm_s, exp_s, warn_s, out_s, hints_s) = (
        src_path.to_str().unwrap(),
        cap_path.to_str().unwrap(),
        hsm_path.to_str().unwrap(),
        exp_path.to_str().unwrap(),
        warn_dir.to_str().unwrap(),
        out_dir.to_str().unwrap(),
        hints_out.to_str().unwrap(),
    );
    let inv_span = json!({ "file": src_s, "lo": lo, "hi": hi, "line": 3, "col": 5 });
    fs::write(
        &hsm_path,
        json!({
            "schema_version": 2,
            "hint_mode": "compact",
            "captured_body_spans": [{
                "body": "rust-path-v1::f", "file": src_s, "lo": 0, "hi": rs.len()
            }],
            "entries": [{
                "body": "rust-path-v1::f",
                "block": 0,
                "stmt": 0,
                "call_site": &inv_span,
                "hint_invocation_span": &inv_span,
                "macro_ordinal": 0,
                "macro_def_site": null,
                "expansion_depth": 1,
                "macro_path": "anneal::proof_assert",
                "in_scope_locals": [{
                    "name": "x", "status": "ok", "local_id": 1, "ty_index": 1, "scope": 0,
                    "is_arg": true, "arg_projection": null, "init_state": "initialized",
                    "uninit_projections": []
                }]
            }]
        })
        .to_string(),
    )
    .expect("write hsm");
    fs::write(&exp_path, r#"{"schema_version":1,"entries":[]}"#).expect("write exp");

    let bad_cli: &[(&[&str], &str)] = &[
        (&["--hints-out", hints_s, "--out-dir", out_s, src_s], "--hints-out requires"),
        (&["--expanded-specs", exp_s, "--out-dir", out_s, src_s], "--expanded-specs requires"),
        (&["--hint-span-map", hsm_s, "--out-dir", out_s, src_s], "--hint-span-map requires"),
        (&["--hint-marker-verb", "p::m", "--out-dir", out_s, src_s], "expects PATH=VERB"),
        (&["--hint-marker-verb", "p::m=bad", "--out-dir", out_s, src_s], "unknown hint verb"),
        (&["--list-targets", "--hints-out", hints_s, src_s], "--list-targets takes no"),
        (&["--list-targets", "--expanded-specs", exp_s, src_s], "--list-targets takes no"),
        (&["--list-targets", "--hint-marker-path", "p::m", src_s], "--list-targets takes no"),
        (
            &["--list-targets", "--hint-marker-verb", "p::m=snapshot", src_s],
            "--list-targets takes no",
        ),
        (&["--list-targets", "--allow-safety-docs", src_s], "--list-targets takes no"),
        (&["--list-targets", "--safety-docs=warn", src_s], "--list-targets takes no"),
    ];
    for &(args, needle) in bad_cli {
        let out = run_cli(args);
        assert_eq!(out.status.code(), Some(2), "args {args:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(needle), "args {args:?}: stderr `{err}`");
    }

    for warn_flags in [&["--safety-docs=warn"][..], &["--safety-docs", "warn"][..]] {
        let mut args = warn_flags.to_vec();
        args.extend(["--capture-json", cap_s, "--hint-span-map", hsm_s]);
        args.extend(["--out-dir", warn_s, src_s]);
        let out = run_cli(&args);
        assert!(out.status.success(), "warn stderr: {}", String::from_utf8_lossy(&out.stderr));
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains("warning[W_ANNEAL_SAFETY_DOC_MISSING]"), "stderr: {err}");
    }

    let hint_base = [
        "--allow-safety-docs",
        "--capture-json",
        cap_s,
        "--hint-span-map",
        hsm_s,
        "--hints-out",
        hints_s,
    ];
    let mut write_args = hint_base.to_vec();
    write_args.extend(["--out-dir", out_s, src_s]);
    let allow_out = run_cli(&write_args);
    assert!(allow_out.status.success(), "stderr: {}", String::from_utf8_lossy(&allow_out.stderr));
    assert!(allow_out.stderr.is_empty(), "allow must emit no warnings");
    let golden: Value = serde_json::from_str(
        &fs::read_to_string(out_dir.join("spec-surface.golden.json")).unwrap(),
    )
    .unwrap();
    let contract = &golden["non_normative_context"]["expanded_contracts"][0];
    assert!(contract.get("safety_clauses").is_none());
    assert!(contract.get("safety_doc").is_none());
    assert!(hints_out.exists(), "--hints-out must write Hints.lean");
    assert!(!out_dir.join("Hints.lean").exists(), "default Hints.lean must not be written");

    let mut check_args = hint_base.to_vec();
    check_args.extend(["--check", out_s, src_s]);
    let check_ok = run_cli(&check_args);
    assert!(
        check_ok.status.success(),
        "check stderr: {}",
        String::from_utf8_lossy(&check_ok.stderr)
    );

    fs::write(&hints_out, "-- stale\n").unwrap();
    let check_stale = run_cli(&check_args);
    assert_eq!(check_stale.status.code(), Some(1));
}
