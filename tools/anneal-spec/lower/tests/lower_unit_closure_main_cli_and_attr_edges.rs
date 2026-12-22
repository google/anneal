// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for unit let-binding and boolean `!=` lowering,
//! `ret_of` unit return checks, `ExprParser` prefix and trailing-token
//! checks, attribute span anchoring, `impl`-block `pure`/`vacuous_ok`
//! validation, profile-v2 closure pointer-metadata checks, and
//! `anneal-spec-lower` CLI edge handling.

#![forbid(unsafe_code)]

use std::{
    fs::{self, DirBuilder},
    os::unix::fs::DirBuilderExt,
    path::PathBuf,
    process::{self, Command},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_spec_lower::{
    closure::parse_capture_json,
    lower,
    parse::{collect_items, parse_expr, Collected},
    Lowered, Source, SourceMap,
};
use proc_macro2::{Span, TokenStream};
use serde_json::{json, Value};

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir() -> TempDir {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("anneal-spec-lower-{}-{n}", process::id()));
    DirBuilder::new().mode(0o700).create(&path).expect("create exclusive tempdir");
    TempDir(path)
}

fn lower_ok(label: &str, text: &str) -> Lowered {
    let sources = [Source { label: label.into(), text: text.into(), module: Vec::new() }];
    lower(&sources).unwrap_or_else(|errs| {
        panic!("unexpected lowering error for {label}:\n{}", errs[0].render(&sources))
    })
}

fn lower_err(label: &str, text: &str) -> (String, String) {
    let sources = [Source { label: label.into(), text: text.into(), module: Vec::new() }];
    match lower(&sources) {
        Ok(_) => panic!("expected lowering error for {label}"),
        Err(errs) => (errs[0].diag.code.to_string(), errs[0].render(&sources)),
    }
}

#[test]
fn unit_bind_bool_ne_pure_default_ret_and_unit_param_edges() {
    // Exercise `Env::compare` on `bool != bool` vs `bool == bool`.
    let spec = "external_spec! {
        #[spec(
            max_steps = 1,
            requires(a != b && (a == b)),
            ensures(true)
        )]
        fn cmp_unit(a: bool, b: bool);
    }";
    let lowered = lower_ok("unit_edge.rs", spec);
    assert!(
        lowered.spec_lean.contains(
            "(\u{00ac} ((specBool (specArg _q__anneal 0) = true) \u{2194} \
             (specBool (specArg _q__anneal 1) = true))) \u{2227} \
             ((specBool (specArg _q__anneal 0) = true) \u{2194} \
             (specBool (specArg _q__anneal 1) = true))"
        ),
        "expected `a != b && (a == b)` to negate only `!=`, got:\n{}",
        lowered.spec_lean
    );

    // Exercise `Env::bind` recognizing `Low::Unit` in `max_steps`: `let u = ()`
    // succeeds with `Ty::Unit`, so `u == ()` reaches undecidable `if` rather
    // than failing `lower_nat` on `()`.
    let unit_in_steps = "external_spec! {
        #[spec(max_steps = { let u = (); if u == () { 1 } else { 2 } }, ensures(true))]
        fn unit_step();
    }";
    let (code, rendered) = lower_err("unit_step.rs", unit_in_steps);
    assert_eq!(code, "E_ANNEAL_UNDECIDABLE_SPEC_IF", "got {rendered}");
    assert!(rendered.contains("`()` values have no decidable equality"), "got {rendered}");

    let bad_unit_int = "external_spec! {
        #[spec(max_steps = { let n: u32 = (); 1 }, requires(true), ensures(true))]
        fn bad();
    }";
    let (code, rendered) = lower_err("bad_unit.rs", bad_unit_int);
    assert_eq!(code, "E_ANNEAL_SPEC_TYPE_MISMATCH", "got {rendered}");
    assert!(rendered.contains("declared `u32`, but its initializer has `()`"), "got {rendered}");

    // `ret_of` rejects omitted `#[pure]` return type via type mismatch.
    let pure_def_ret = "external_spec! { #[pure] fn def_ret() { () } }";
    let (code, rendered) = lower_err("pure_def_ret.rs", pure_def_ret);
    assert_eq!(code, "E_ANNEAL_SPEC_TYPE_MISMATCH", "got {rendered}");

    // `#[pure]` helper parameters of type `()` must be rejected cleanly.
    let unit_param = "external_spec! { #[pure] fn f(u: ()) -> bool { true } }";
    let (code, rendered) = lower_err("unit_param.rs", unit_param);
    assert_eq!(code, "E_ANNEAL_SPEC_TYPE_MISMATCH", "got {rendered}");
    assert!(rendered.contains("`()` parameters are not supported in helpers"), "got {rendered}");
}

#[test]
fn parse_prefix_trailing_tokens_attr_spans_and_impl_vacuous_edges() {
    // Reject invalid prefix tokens (`[1]`) and trailing tokens (`1 2`).
    for (src, needle) in [("[1]", "unexpected group"), ("1 2", "unexpected `2`")] {
        let toks: TokenStream = src.parse().expect("token stream");
        let diag = parse_expr(toks, Span::call_site()).expect_err("expected syntax failure");
        let rendered = diag.render("expr.rs", &SourceMap::new(src));
        assert_eq!(diag.code, "E_ANNEAL_SPEC_SYNTAX", "got {rendered}");
        assert!(rendered.contains(needle), "missing {needle:?} in {rendered}");
    }

    // Anchor unknown `anneal::<other>` attribute errors to the real span.
    let attr_src = "fn ok() {}\n#[anneal::bogus]\nfn bad() {}\n";
    let file = syn::parse_file(attr_src).expect("valid Rust file");
    let mut out = Collected::default();
    let diag = collect_items(&file.items, &[], &mut out).expect_err("unknown attr");
    let rendered = diag.render("attr_span.rs", &SourceMap::new(attr_src));
    assert_eq!(diag.code, "E_ANNEAL_UNKNOWN_ATTRIBUTE", "got {rendered}");
    assert!(rendered.contains("unknown attribute `anneal::bogus`"), "got {rendered}");
    assert!(rendered.contains("--> attr_span.rs:2:1"), "expected line 2 col 1 in:\n{rendered}");

    // Anchor `#[anneal::pure]`-inside-`impl` error to `f.sig.span()`.
    let impl_pure = "struct S;\nimpl S {\n    #[anneal::pure]\n    fn bad() -> bool { true }\n}\n";
    let (code, rendered) = lower_err("impl_pure.rs", impl_pure);
    assert_eq!(code, "E_ANNEAL_SPEC_SYNTAX", "got {rendered}");
    assert!(rendered.contains("helpers must be free functions"), "got {rendered}");
    assert!(rendered.contains("--> impl_pure.rs:4:5"), "expected line 4 col 5 in:\n{rendered}");

    // Reject `vacuous_ok` on an `impl` method lacking `anneal::spec`.
    let impl_vac =
        "struct S;\nimpl S {\n    #[anneal::vacuous_ok(reason = \"ok\")]\n    fn bad() {}\n}\n";
    let (code, rendered) = lower_err("impl_vac.rs", impl_vac);
    assert_eq!(code, "E_ANNEAL_VACUOUS_OK_REASON", "got {rendered}");
    assert!(rendered.contains("without an `anneal::spec` attribute"), "got {rendered}");
}

#[test]
fn closure_v2_overflow_pair_place_operand_and_opt_or_edges() {
    let int_u32 = json!({"kind": "int", "width": "i32", "signed": false});
    let slice_u8 =
        json!({"kind": "slice", "elem": {"kind": "int", "width": "i8", "signed": false}});
    let ovf_tup = json!({"kind": "tuple", "fields": [int_u32, {"kind": "bool"}]});
    let r_slice = json!({"kind": "ref", "mutability": "shared", "pointee": slice_u8});
    let p_slice = json!({"kind": "raw_ptr", "mutability": "shared", "pointee": slice_u8});
    let r_ovf = json!({"kind": "ref", "mutability": "shared", "pointee": ovf_tup});
    let p_ovf = json!({"kind": "raw_ptr", "mutability": "shared", "pointee": ovf_tup});

    let fake_assign = json!({
        "kind": "assign",
        "local": 2,
        "value": {
            "kind": "fake_address_of",
            "place": {"local": 1, "projection": [{"kind": "deref"}]}
        }
    });
    let c_op = json!({"kind": "constant"});
    let use_const =
        json!({"kind": "assign", "local": 0, "value": {"kind": "use", "operand": c_op}});
    let body = |id: &str, ret_ty: Value, ref_ty: Value, ptr_ty: Value, extra: Value| {
        json!({
            "identity": id,
            "is_unsafe": false,
            "arg_count": 1,
            "local_tys": [ret_ty, ref_ty, ptr_ty],
            "blocks": [{"statements": [fake_assign, extra], "terminator": {"kind": "ret"}}]
        })
    };

    let doc = json!({
        "scope": "crate",
        "mir_profile_version": 2,
        "bodies": [
            body(
                "valid_meta",
                json!({"kind": "unit"}),
                r_slice.clone(),
                p_slice.clone(),
                use_const
            ),
            // Overflow tuple `(u32, bool)` is not pointer metadata.
            body(
                "ovf_pair",
                json!({"kind": "unit"}),
                r_ovf,
                p_ovf,
                json!({"kind": "nop"})
            ),
            // `assign_place` touching local 2 disqualifies `fake_ptr_metadata`.
            body(
                "place_mention",
                json!({"kind": "unit"}),
                r_slice.clone(),
                p_slice.clone(),
                json!({
                    "kind": "assign_place",
                    "place": {"local": 2, "projection": [{"kind": "field", "field_idx": 0}]},
                    "value": {"kind": "use", "operand": c_op}
                })
            ),
            // Unknown operand kind yields `None` when checking mentions.
            body(
                "bad_operand",
                json!({"kind": "unit"}),
                r_slice.clone(),
                p_slice.clone(),
                json!({
                    "kind": "assign",
                    "local": 0,
                    "value": {"kind": "use", "operand": {"kind": "bogus_op"}}
                })
            ),
            // `binary` combines left/right local mentions via `||`, not `&&`.
            body(
                "bin_left",
                json!({"kind": "bool"}),
                r_slice.clone(),
                p_slice.clone(),
                json!({
                    "kind": "assign",
                    "local": 0,
                    "value": {"kind": "binary", "left": {"kind": "copy", "local": 2}, "right": c_op}
                })
            ),
            body(
                "bin_right",
                json!({"kind": "bool"}),
                r_slice,
                p_slice,
                json!({
                    "kind": "assign",
                    "local": 0,
                    "value": {"kind": "binary", "left": c_op, "right": {"kind": "copy", "local": 2}}
                })
            )
        ]
    });
    let summary = parse_capture_json(&doc.to_string()).expect("parse v2 capture JSON");
    assert_eq!(summary.bodies.len(), 6);
    assert!(!summary.bodies[0].has_raw_ptr_local, "valid_meta should be exempted");
    for (idx, name) in [
        (1, "ovf_pair"),
        (2, "place_mention"),
        (3, "bad_operand"),
        (4, "bin_left"),
        (5, "bin_right"),
    ] {
        assert!(summary.bodies[idx].has_raw_ptr_local, "{name} should report raw_ptr local");
    }
}

#[test]
fn cli_scope_conflict_missing_files_and_list_targets_edges() {
    let dir = temp_dir();
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let run = |args: &[&str]| Command::new(bin).args(args).output().expect("spawn binary");
    let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();

    let ok_path = dir.0.join("ok.rs");
    let bad_path = dir.0.join("bad.rs");
    let cap_path = dir.0.join("unit_cap.json");
    let out_dir = dir.0.join("out");
    fs::write(&ok_path, "external_spec! { #[spec(requires(true), ensures(true))] fn ok_fn(); }\n")
        .expect("write ok.rs");
    fs::write(&bad_path, "external_spec! { #[spec(requires(true = false))] fn bad_fn(); }\n")
        .expect("write bad.rs");
    fs::write(&cap_path, "{\"scope\":\"unit\",\"bodies\":[]}\n").expect("write unit_cap.json");

    let (ok_s, bad_s, cap_s, out_s) = (
        ok_path.to_str().unwrap(),
        bad_path.to_str().unwrap(),
        cap_path.to_str().unwrap(),
        out_dir.to_str().unwrap(),
    );

    // Reject conflicting `--scope` vs `--capture-json` scope.
    let conflict = run(&["--scope", "crate", "--capture-json", cap_s, "--out-dir", out_s, ok_s]);
    assert_eq!(conflict.status.code(), Some(2), "stderr: {}", text(&conflict.stderr));
    assert!(
        text(&conflict.stderr).contains("conflicts with capture JSON scope"),
        "stderr: {}",
        text(&conflict.stderr)
    );

    // Reject invocation with no input files.
    let no_files = run(&["--out-dir", out_s]);
    assert_eq!(no_files.status.code(), Some(2), "stderr: {}", text(&no_files.stderr));
    assert!(
        text(&no_files.stderr).contains("no input files"),
        "stderr: {}",
        text(&no_files.stderr)
    );

    // Propagate parse diagnostics from `--list-targets` with exit status 1.
    let list_bad = run(&["--list-targets", bad_s]);
    assert_eq!(list_bad.status.code(), Some(1), "stderr: {}", text(&list_bad.stderr));
    assert!(
        text(&list_bad.stderr).contains("anneal-spec-lower: 1 error(s)"),
        "stderr: {}",
        text(&list_bad.stderr)
    );

    let list_ok = run(&["--list-targets", ok_s]);
    assert!(list_ok.status.success(), "stderr: {}", text(&list_ok.stderr));
    let listed: Value = serde_json::from_slice(&list_ok.stdout).expect("valid target JSON");
    assert_eq!(listed.as_array().expect("array").len(), 1);
}
