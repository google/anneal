// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_spec_lower::{
    closure::{
        parse_capture_json, render_spec_closure_golden, sha256_hex, ClosureDecl, ClosureEntry,
    },
    list_targets, lower_with, module_path, Diagnostic, Format, Options, Scope, Source, SourceMap,
    SrcSpan,
};
use proc_macro2::Span;
use serde_json::{json, Value};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir()
            .join(format!("anneal-spec-lower-edges-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn write(&self, rel: &str, text: &str) -> PathBuf {
        let p = self.0.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fs::write(&p, text).unwrap();
        p
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_cli<I, S>(args: I) -> Output
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    Command::new(env!("CARGO_BIN_EXE_anneal-spec-lower")).args(args).output().unwrap()
}

fn s(p: &Path) -> &str {
    p.to_str().unwrap()
}

fn out_str(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

#[test]
fn cli_help_flags_and_usage_error_edges() {
    let dir = Scratch::new("usage");
    let plain = dir.write("src/lib.rs", "pub fn plain(x: u8) -> u8 { x }\n");

    for flag in ["-h", "--help"] {
        let out = run_cli([flag]);
        assert!(out.status.success(), "{flag}: {}", out_str(&out.stderr));
        assert!(out_str(&out.stdout).contains("usage: anneal-spec-lower"));
        assert!(out.stderr.is_empty());
    }

    // Missing value across every value-taking flag exits 2 with a hint.
    let flags = [
        "--src-root",
        "--out-dir",
        "--check",
        "--target",
        "--claim",
        "--crate-slug",
        "--scope",
        "--capture-json",
        "--format",
    ];
    for flag in flags {
        let out = run_cli([flag]);
        assert_eq!(out.status.code(), Some(2), "{flag}");
        assert!(out_str(&out.stderr).contains(&format!("{flag} needs a value")));
    }

    let c_err = "only one of --out-dir, --check, or --list-targets";
    let l_err = "takes no selection or format";
    let bad_usage: &[(&[&str], &str)] = &[
        (&["--out-dir", "a", "--check", "b"], c_err),
        (&["--out-dir", "a", "--list-targets"], c_err),
        (&["--check", "a", "--list-targets"], c_err),
        (&[s(&plain)], "one of --out-dir, --check, or --list-targets is required"),
        (&["--list-targets", "--target", "foo", s(&plain)], l_err),
        (&["--list-targets", "--scope", "unit", s(&plain)], l_err),
        (&["--list-targets", "--capture-json", "c.json", s(&plain)], l_err),
        (&["--scope", "bogus", "--out-dir", "a", s(&plain)], "unknown scope `bogus`"),
        (&["--format", "v99", "--out-dir", "a", s(&plain)], "unknown format `v99`"),
        (&["--bogus-flag", "--list-targets"], "unknown option `--bogus-flag`"),
        (&["--list-targets"], "no input files"),
        (&["--list-targets", "/nonexistent/anneal_missing_input.rs"], "cannot read"),
        (&["--capture-json", "/nonexistent/cap.json", "--out-dir", "a", s(&plain)], "cannot read"),
    ];
    for (args, needle) in bad_usage {
        let out = run_cli(*args);
        assert_eq!(out.status.code(), Some(2), "{args:?}: {}", out_str(&out.stderr));
        assert!(out_str(&out.stderr).contains(needle), "{args:?}: {}", out_str(&out.stderr));
    }
}

#[test]
fn cli_list_targets_capture_json_and_plain_rust_edges() {
    let dir = Scratch::new("cli-run");
    let src_dir = dir.0.join("src");
    dir.write("src/lib.rs", "pub fn id(x: u8) -> u8 { x }\n");
    dir.write("src/sub/mod.rs", "pub fn helper() -> u8 { 1 }\n");

    // Plain Rust with --list-targets emits an empty JSON array and exits 0.
    let list_out = run_cli(["--src-root", s(&src_dir), "--list-targets", "lib.rs", "sub/mod.rs"]);
    assert!(list_out.status.success(), "{}", out_str(&list_out.stderr));
    assert!(list_out.stderr.is_empty());
    let listed: Value = serde_json::from_slice(&list_out.stdout).unwrap();
    assert_eq!(listed, json!([]));

    // Plain Rust with --out-dir or --check exits 1 with E_ANNEAL_EMPTY_UNIT.
    let out_dir = dir.0.join("out");
    let run_plain = |extra: &[&str]| {
        run_cli(extra.iter().copied().chain([
            "--src-root",
            s(&src_dir),
            "--out-dir",
            s(&out_dir),
            "lib.rs",
        ]))
    };
    let empty_err = run_plain(&[]);
    assert_eq!(empty_err.status.code(), Some(1));
    assert!(out_str(&empty_err.stderr).contains("E_ANNEAL_EMPTY_UNIT"));
    assert!(out_str(&empty_err.stderr).contains("1 error(s)"));

    let check_err = run_cli(["--src-root", s(&src_dir), "--check", s(&out_dir), "lib.rs"]);
    assert_eq!(check_err.status.code(), Some(1));
    assert!(out_str(&check_err.stderr).contains("E_ANNEAL_EMPTY_UNIT"));

    // Invalid capture JSON and scope mismatch fail with exit 2.
    let bad_cap = dir.write("bad_cap.json", "{}");
    let bad_cap_out = run_plain(&["--capture-json", s(&bad_cap)]);
    assert_eq!(bad_cap_out.status.code(), Some(2));
    assert!(out_str(&bad_cap_out.stderr).contains("missing `bodies` array"));

    let crate_cap = dir.write(
        "crate_cap.json",
        &json!({"program": {"scope": "crate", "mir_profile_version": 2, "bodies": []}}).to_string(),
    );
    let conflict_u = run_plain(&["--scope", "unit", "--capture-json", s(&crate_cap)]);
    assert_eq!(conflict_u.status.code(), Some(2));
    assert!(out_str(&conflict_u.stderr).contains("conflicts with capture JSON scope"));

    let unit_cap = dir.write(
        "unit_cap.json",
        &json!({"program": {"scope": "unit", "mir_profile_version": 2, "bodies": []}}).to_string(),
    );
    let conflict_c = run_plain(&["--scope", "crate", "--capture-json", s(&unit_cap)]);
    assert_eq!(conflict_c.status.code(), Some(2));
    assert!(out_str(&conflict_c.stderr).contains("conflicts with capture JSON scope"));

    // Omitting --scope adopts capture JSON scope (crate) before lowering.
    let adopted = run_plain(&["--capture-json", s(&crate_cap), "--target", "id", "--format", "v1"]);
    assert_eq!(adopted.status.code(), Some(1));
    assert!(out_str(&adopted.stderr).contains("E_ANNEAL_EMPTY_UNIT"));

    // Unsupported mir_profile_version triggers Options::validate failure.
    let bad_ver = dir.write(
        "bad_ver.json",
        &json!({"program": {"scope": "unit", "mir_profile_version": 3, "bodies": []}}).to_string(),
    );
    let ver_out = run_plain(&["--capture-json", s(&bad_ver)]);
    assert_eq!(ver_out.status.code(), Some(2));
    assert!(out_str(&ver_out.stderr).contains("mir_profile_version"));
}

#[test]
fn capture_json_parsing_schema_types_and_golden_rendering_edges() {
    assert!(parse_capture_json("{not json").unwrap_err().contains("invalid capture JSON"));
    assert!(parse_capture_json("{}").unwrap_err().contains("missing `bodies` array"));
    assert!(parse_capture_json(r#"{"scope":"bad","bodies":[]}"#)
        .unwrap_err()
        .contains("unsupported capture scope"));
    assert!(parse_capture_json(r#"{"scope":{"kind":"bad"},"bodies":[]}"#)
        .unwrap_err()
        .contains("unsupported capture scope kind"));
    assert!(parse_capture_json(r#"{"mir_profile_version":"2","bodies":[]}"#)
        .unwrap_err()
        .contains("invalid mir_profile_version"));

    // Omitted scope defaults to Unit and omitted version defaults to 1.
    let minimal = parse_capture_json(r#"{"bodies":[]}"#).unwrap();
    assert_eq!(minimal.scope, Scope::Unit);
    assert_eq!(minimal.mir_profile_version, 1);

    let obj_scope =
        parse_capture_json(r#"{"program":{"scope":{"kind":"selected_unit"},"bodies":[]}}"#)
            .unwrap();
    assert_eq!(obj_scope.scope, Scope::Unit);
    let crate_scope =
        parse_capture_json(r#"{"program":{"scope":{"kind":"crate"},"bodies":[]}}"#).unwrap();
    assert_eq!(crate_scope.scope, Scope::Crate);

    // Malformed body objects fail closed with descriptive messages.
    let bad_bodies: &[(&str, &str)] = &[
        (r#"{"bodies":[{}]}"#, "missing non-empty `identity`"),
        (r#"{"bodies":[{"identity":"f"}]}"#, "missing boolean `is_unsafe`"),
        (r#"{"bodies":[{"identity":"f","is_unsafe":false,"is_external":1}]}"#, "non-boolean"),
        (r#"{"bodies":[{"identity":"f","is_unsafe":false}]}"#, "missing `arg_count`"),
        (r#"{"bodies":[{"identity":"f","is_unsafe":false,"arg_count":0}]}"#, "missing `local_tys`"),
        (
            "{\"bodies\":[{\"identity\":\"f\",\"is_unsafe\":false,\"arg_count\":1,\
             \"local_tys\":[{\"kind\":\"unit\"}]}]}",
            "has 1 local_tys for arg_count=1",
        ),
    ];
    for (raw, needle) in bad_bodies {
        let err = parse_capture_json(raw).unwrap_err();
        assert!(err.contains(needle), "{raw}: {err}");
    }

    // Valid bodies normalize identity, detect raw pointers vs refs, and retain
    // lazy signature errors for unrecognized types.
    let ptr_bool = json!({"kind": "raw_ptr", "mutability": "mut", "pointee": {"kind": "bool"}});
    let ptr_unit = json!({"kind": "raw_ptr", "mutability": "shared", "pointee": {"kind": "unit"}});
    let u64_pair = json!({"kind": "overflow_pair", "width": "i64", "signed": false});
    let cap_doc = json!({
        "program": {
            "scope": "crate",
            "mir_profile_version": 2,
            "bodies": [
                {
                    "identity": "plain_fn",
                    "is_unsafe": false,
                    "is_external": true,
                    "arg_count": 1,
                    "local_tys": [
                        {"kind": "enum", "id": 7, "discr_width": "i8", "discr_signed": false,
                         "tag_repr": {"kind": "scalar", "width": "i8", "signed": false},
                         "discriminants": ["0", 1]},
                        {"kind": "struct",
                         "layout": {"id": 9, "size": 16, "align_log2": 3, "field_offsets": [0, 8]},
                         "fields": [ptr_unit, u64_pair]}
                    ]
                },
                {
                    "identity": "rust-path-v1::ref_wrapping_ptr",
                    "is_unsafe": false,
                    "arg_count": 0,
                    "local_tys": [{"kind": "ref", "mutability": "mut", "pointee": ptr_bool}]
                },
                {
                    "identity": "bad_ty",
                    "is_unsafe": false,
                    "arg_count": 0,
                    "local_tys": [{"kind": "simd_lane_exotic"}]
                }
            ]
        }
    });
    let summary = parse_capture_json(&cap_doc.to_string()).unwrap();
    assert_eq!(summary.scope, Scope::Crate);
    assert_eq!(summary.bodies[0].identity, "rust-path-v1::plain_fn");
    assert!(summary.bodies[0].is_external);
    assert!(summary.bodies[0].has_raw_ptr_local);
    let sig0 = summary.bodies[0].signature.as_ref().unwrap();
    assert!(sig0.ret_lean.contains(".enum { id := 7"));
    assert!(sig0.params_lean[0].contains(".rawPtr .shared (.unit)"));
    assert!(!summary.bodies[1].has_raw_ptr_local);
    assert!(summary.bodies[2]
        .signature
        .as_ref()
        .unwrap_err()
        .contains("unsupported captured MIR type kind"));

    // render_spec_closure_golden determinism, SHA-256, and sorted decls.
    let spec_lean = "-- line1\n";
    let rendered = render_spec_closure_golden(
        "Spec",
        spec_lean,
        &[
            ClosureDecl { name: "z_fn".into(), kind: "def" },
            ClosureDecl { name: "a_fn".into(), kind: "theorem" },
        ],
        &[ClosureEntry {
            identity: "rust-path-v1::f".into(),
            signature: "Unit".into(),
            is_unsafe: false,
            safety_pre: None,
            behavior_pre: Some("True".into()),
            post_return: None,
            max_steps: Some("10".into()),
            terminates: true,
            no_unwind: true,
            no_abort: true,
            require_inhabited: true,
        }],
        &["rust-path-v1::stub".into()],
        &["total"],
        &["selectedUnitScope".into()],
        true,
    );
    let g: Value = serde_json::from_str(&rendered).unwrap();
    assert_eq!(g["root_spec_module"]["sha256"], sha256_hex(spec_lean.as_bytes()));
    assert_eq!(g["root_spec_module"]["trailing_newline"], true);
    assert_eq!(g["user_declarations"][0]["name"], "Spec.a_fn");
    assert_eq!(g["user_declarations"][1]["name"], "Spec.z_fn");
    assert_eq!(g["envelope_summary"]["has_step_bounds"], true);
    assert_eq!(g["non_normative_context"]["expanded_contracts"][0]["max_steps"], "10");

    let empty = render_spec_closure_golden("Spec", "", &[], &[], &[], &[], &[], false);
    let empty_g: Value = serde_json::from_str(&empty).unwrap();
    assert_eq!(empty_g["root_spec_module"]["trailing_newline"], false);
    assert_eq!(empty_g["root_spec_module"]["lines"], json!([]));
}

#[test]
fn diagnostics_module_path_options_and_list_targets_edges() {
    let a = SrcSpan { start_byte: 10, end_byte: 15, lo_line: 2, lo_col: 3, hi_line: 2, hi_col: 8 };
    let b = SrcSpan { start_byte: 2, end_byte: 6, lo_line: 1, lo_col: 3, hi_line: 1, hi_col: 7 };
    let joined = a.join(b);
    assert_eq!(
        joined,
        SrcSpan { start_byte: 2, end_byte: 15, lo_line: 1, lo_col: 3, hi_line: 2, hi_col: 8 }
    );

    let map = SourceMap::new("alpha\nbeta");
    let syn_err = syn::Error::new(Span::call_site(), "bad syntax");
    let d = Diagnostic::from(syn_err).help("fix it");
    assert_eq!(d.code, "E_ANNEAL_SPEC_SYNTAX");
    assert!(d.to_string().contains("(help: fix it)"));
    let rendered = d.render("src/lib.rs", &map);
    assert!(rendered.contains("--> src/lib.rs:1:1"));
    assert!(rendered.contains("= help: fix it"));
    let plain_diag = Diagnostic::new("E_TEST", Span::call_site(), "msg");
    assert_eq!(plain_diag.to_string(), "error[E_TEST]: msg");
    assert!(!plain_diag.render("f.rs", &map).contains("= help:"));
    assert_eq!(module_path("main.rs"), Vec::<String>::new());
    assert_eq!(module_path("/a//b/mod.rs"), vec!["a", "b"]);
    assert_eq!(module_path("a/lib.rs"), vec!["a", "lib"]);
    assert_eq!(module_path("no_ext"), vec!["no_ext"]);
    assert_eq!(Options::default().validate().unwrap(), "Spec");
    assert!(Options { crate_slug: Some("zc".into()), ..Options::default() }
        .validate()
        .unwrap_err()
        .contains("v2-module"));
    assert!(Options { format: Format::V2Module, ..Options::default() }
        .validate()
        .unwrap_err()
        .contains("--crate-slug"));
    assert!(Options {
        format: Format::V2Module,
        crate_slug: Some("1bad".into()),
        claim: Some("c".into()),
        ..Options::default()
    }
    .validate()
    .unwrap_err()
    .contains("not a valid crate slug"));
    let v2 = Options {
        format: Format::V2Module,
        crate_slug: Some("zc".into()),
        claim: Some("c1".into()),
        ..Options::default()
    };
    let ns_v2 = v2.validate().unwrap();
    assert!(ns_v2.starts_with("Specs.") && ns_v2.contains("zc") && ns_v2.contains("c1"));

    let empty_src = [Source { label: "lib.rs".into(), text: "fn f() {}\n".into(), module: vec![] }];
    assert!(list_targets(&empty_src).unwrap_or_else(|_| panic!()).is_empty());
    let empty_err = lower_with(&empty_src, &Options::default()).err().unwrap();
    assert_eq!(empty_err[0].diag.code, "E_ANNEAL_EMPTY_UNIT");
}
