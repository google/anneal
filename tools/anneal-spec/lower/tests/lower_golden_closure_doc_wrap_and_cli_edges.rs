// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-spec-lower` golden closure fields, doc-comment
//! wrapping invariants, `HintSiteTable::at_stmt`, capture identity/import error
//! diagnostics, and CLI `--list-targets` / `--src-root` validation edges.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_spec_lower::{
    closure::parse_capture_json,
    hint_sites::{parse_mir_span_map, HintSiteTable},
    lower_with, Format, Options, Source,
};
use serde_json::Value;

static NONCE: AtomicU64 = AtomicU64::new(0);

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Self {
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            builder.mode(0o700);
        }
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = NONCE.fetch_add(1, Ordering::Relaxed);
            let dir = env::temp_dir().join(format!("spec-lower-{tag}-{pid}-{ns}-{seq}"));
            if builder.create(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create scoped temp dir for {tag}");
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn src(label: &str, text: &str) -> Source {
    Source { label: label.into(), text: text.into(), module: Vec::new() }
}

fn expect_error(sources: &[Source], opts: &Options, code: &str) -> String {
    match lower_with(sources, opts) {
        Ok(l) => panic!("expected {code}, but lowering succeeded:\n{}", l.spec_lean),
        Err(errs) => {
            let found = errs.iter().find(|e| e.diag.code == code);
            let err = found.unwrap_or_else(|| {
                let codes: Vec<_> = errs.iter().map(|e| e.diag.code).collect();
                panic!("expected {code}, got {codes:?}");
            });
            err.render(sources)
        }
    }
}

fn lower_ok(sources: &[Source], opts: &Options) -> anneal_spec_lower::Lowered {
    lower_with(sources, opts).unwrap_or_else(|errs| {
        let rendered: Vec<String> = errs.iter().map(|e| e.render(sources)).collect();
        panic!("unexpected lowering error:\n{}", rendered.join("\n"));
    })
}

#[test]
fn cli_list_targets_rejects_crate_slug_and_src_root_sets_module_path() {
    let root = ScopedDir::new("cli-edges");
    let src_dir = root.path().join("src");
    let sub_dir = src_dir.join("sub");
    let out_dir = root.path().join("out");
    fs::create_dir_all(&sub_dir).expect("mkdir sub");

    let item_rel = Path::new("sub/mod_item.rs");
    let item_abs = src_dir.join(item_rel);
    fs::write(&item_abs, "#[anneal::spec(total)]\npub fn f() {}\n").expect("write mod_item.rs");

    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");

    // `--list-targets` rejects `--crate-slug`.
    let list_bad = Command::new(bin)
        .args(["--list-targets", "--crate-slug", "demo_crate"])
        .arg(&item_abs)
        .output()
        .expect("run --list-targets --crate-slug");
    assert_eq!(
        list_bad.status.code(),
        Some(2),
        "stderr={}",
        String::from_utf8_lossy(&list_bad.stderr)
    );
    let stderr = String::from_utf8_lossy(&list_bad.stderr);
    assert!(stderr.contains("--list-targets takes no selection or format options"), "{stderr}");

    // `--src-root` derives `sub::mod_item` module path for relative files.
    let out = Command::new(bin)
        .arg("--src-root")
        .arg(&src_dir)
        .arg("--out-dir")
        .arg(&out_dir)
        .arg(item_rel)
        .output()
        .expect("run --src-root");
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let spec_lean = fs::read_to_string(out_dir.join("Spec.lean")).expect("read Spec.lean");
    assert!(spec_lean.contains("\"rust-path-v1::sub::mod_item::f\""), "{spec_lean}");
}

#[test]
fn options_validation_unmatched_help_import_and_attr_edges() {
    // `--format v2-specs` rejects `--crate-slug`.
    let v2_slug_opts = Options {
        format: Format::V2Specs,
        crate_slug: Some("demo".to_owned()),
        ..Options::default()
    };
    let opt_err = v2_slug_opts.validate().unwrap_err();
    assert!(opt_err.contains("--format v2-module"), "got {opt_err}");

    // Unmatched multi-segment captured names still surface `::{leaf}` hints.
    let cap_json = serde_json::json!({
        "program": {
            "scope": "unit",
            "mir_profile_version": 1,
            "bodies": [
                {
                    "identity": "rust-path-v1::other::a::target",
                    "is_unsafe": false,
                    "arg_count": 0,
                    "local_tys": [{"kind": "unit"}]
                },
                {
                    "identity": "rust-path-v1::other::b::target",
                    "is_unsafe": false,
                    "arg_count": 0,
                    "local_tys": [{"kind": "unit"}]
                }
            ]
        }
    })
    .to_string();
    let cap = parse_capture_json(&cap_json).expect("parse capture");
    let unmatched_src =
        [src("spec.rs", "mod missing {\n    #[anneal::spec(total)]\n    pub fn target() {}\n}\n")];
    let unmatched_opts = Options { capture: Some(cap), ..Options::default() };
    let unmatched_err =
        expect_error(&unmatched_src, &unmatched_opts, "E_ANNEAL_UNMATCHED_SPEC_IDENTITY");
    assert!(unmatched_err.contains("captured bodies with matching item name:"), "{unmatched_err}");
    assert!(unmatched_err.contains("`other::a::target`"), "{unmatched_err}");

    // `#[alias::spec(...)]` renders the dedicated unsupported-import text.
    let import_src = [src("spec.rs", "#[alias::spec(total)]\nfn f() {}\n")];
    let import_err = expect_error(&import_src, &Options::default(), "E_ANNEAL_UNSUPPORTED_IMPORT");
    assert!(import_err.contains("importing or renaming `anneal` is not supported"), "{import_err}");

    // Duplicate `#[anneal::pure]` helpers report `E_ANNEAL_DUPLICATE_HELPER`.
    let dup_helper_src = [src(
        "spec.rs",
        "#[anneal::pure]\nfn dup(x: u8) -> u8 { x }\n\
         #[anneal::pure]\nfn dup(x: u8) -> u8 { x }\n\
         #[anneal::spec(total)]\nfn f() {}\n",
    )];
    let dup_err = expect_error(&dup_helper_src, &Options::default(), "E_ANNEAL_DUPLICATE_HELPER");
    assert!(dup_err.contains("defined twice"), "{dup_err}");

    // `#[anneal::pure]` rejects `#[anneal::assume_stub]`.
    let stub_pure_src = [src(
        "spec.rs",
        "#[anneal::pure]\n#[anneal::assume_stub(reason = \"opaque\")]\nfn h() -> u8 { 1u8 }\n\
         #[anneal::spec(total)]\nfn f() {}\n",
    )];
    let stub_pure_err =
        expect_error(&stub_pure_src, &Options::default(), "E_ANNEAL_ASSUME_STUB_REASON");
    assert!(stub_pure_err.contains("on a `#[anneal::pure]` helper"), "{stub_pure_err}");

    // Bare `extern` items reject `#[anneal::vacuous_ok]`.
    let extern_vacuous_src = [src(
        "spec.rs",
        "extern \"C\" {\n    #[anneal::vacuous_ok(reason = \"empty\")]\n    fn ext();\n}\n\
         #[anneal::spec(total)]\nfn f() {}\n",
    )];
    let extern_err =
        expect_error(&extern_vacuous_src, &Options::default(), "E_ANNEAL_VACUOUS_OK_REASON");
    assert!(extern_err.contains("without an `anneal::spec` attribute"), "{extern_err}");
}

#[test]
fn hint_site_table_at_stmt_filters_same_block_statements() {
    let raw = serde_json::json!({
        "schema_version": 1,
        "hint_mode": "compact",
        "entries": [
            {
                "body": "rust-path-v1::f",
                "block": 0,
                "stmt": 0,
                "call_site": {"file": "src/lib.rs", "lo": 10, "hi": 20, "line": 2, "col": 5},
                "macro_path": "demo::marker_zero"
            },
            {
                "body": "rust-path-v1::f",
                "block": 0,
                "stmt": 1,
                "call_site": {"file": "src/lib.rs", "lo": 30, "hi": 40, "line": 3, "col": 5},
                "macro_path": "demo::marker_one"
            },
            {
                "body": "rust-path-v1::f",
                "block": 1,
                "stmt": 0,
                "call_site": {"file": "src/lib.rs", "lo": 50, "hi": 60, "line": 4, "col": 5},
                "macro_path": "demo::marker_bb1"
            }
        ]
    })
    .to_string();
    let table = HintSiteTable::from_span_map(parse_mir_span_map(&raw).expect("parse"))
        .expect("build table");
    let at_1 = table.at_stmt("rust-path-v1::f", 0, 1);
    assert_eq!(at_1.len(), 1, "got {at_1:?}");
    assert_eq!(at_1[0].stmt, 1);
    assert_eq!(at_1[0].macro_path, "demo::marker_one");
}

#[test]
fn doc_comment_keeps_backtick_spans_intact_and_closing_marker_attached() {
    let src_code = "\
mod alpha_module_segment_one {
    pub mod beta_module_segment_two {
        #[anneal::spec(total, requires(first_arg > 0u64))]
        pub fn long_doc_wrap_target(first_arg: u64, second_arg: u64) -> u64 {}
    }
}
";
    let sources = [src("spec.rs", src_code)];
    let lowered = lower_ok(&sources, &Options::default());
    let has_unsplit_sig = lowered.spec_lean.lines().any(|line| {
        line.contains("`fn alpha_module_segment_one::beta_module_segment_two::long_doc_wrap_target")
            && line.contains("-> u64` -/")
    });
    assert!(
        has_unsplit_sig,
        "expected intact backtick span with attached `-/`:\n{}",
        lowered.spec_lean
    );
    let has_lone_close = lowered.spec_lean.lines().any(|line| line.trim() == "-/");
    assert!(!has_lone_close, "unexpected lone `-/` line:\n{}", lowered.spec_lean);
}

#[test]
fn golden_closure_and_capture_callee_entry_fields() {
    let src_code = "\
mod demo {
    #[anneal::spec(
        may_unwind,
        safety_requires(x > 0u8),
        requires(x < 200u8),
        ensures(|ret| ret == x)
    )]
    pub unsafe fn checked_fn(x: u8) -> u8 {}

    #[anneal::spec(total, requires(x > 0u8), ensures(|ret| ret == x))]
    pub fn safe_fn(x: u8) -> u8 {}
}
";
    let u8_ty = serde_json::json!({"kind": "int", "width": "i8", "signed": false});
    let cap_json = serde_json::json!({
        "program": {
            "scope": "unit",
            "mir_profile_version": 1,
            "bodies": [
                {
                    "identity": "rust-path-v1::demo::checked_fn",
                    "is_unsafe": true,
                    "arg_count": 1,
                    "local_tys": [u8_ty, u8_ty]
                },
                {
                    "identity": "rust-path-v1::demo::safe_fn",
                    "is_unsafe": false,
                    "arg_count": 1,
                    "local_tys": [u8_ty, u8_ty]
                },
                {
                    "identity": "rust-path-v1::demo::helper_callee",
                    "is_unsafe": false,
                    "arg_count": 1,
                    "local_tys": [u8_ty, u8_ty]
                }
            ]
        }
    })
    .to_string();
    let cap = parse_capture_json(&cap_json).expect("parse capture");
    let opts = Options { capture: Some(cap), ..Options::default() };
    let sources = [src("spec.rs", src_code)];
    let lowered = lower_ok(&sources, &opts);
    let closure: Value = serde_json::from_str(&lowered.spec_closure).expect("parse golden JSON");

    let entries = closure["envelope_summary"]["entries"].as_array().expect("entries array");
    let find_entry = |id: &str| {
        entries.iter().find(|e| e["identity"].as_str() == Some(id)).expect("missing entry")
    };
    let checked = find_entry("rust-path-v1::demo::checked_fn");
    assert_eq!(checked["is_unsafe"], Value::Bool(true));
    assert_eq!(checked["no_unwind"], Value::Bool(false));
    assert_eq!(checked["no_abort"], Value::Bool(true));

    let safe = find_entry("rust-path-v1::demo::safe_fn");
    assert_eq!(safe["is_unsafe"], Value::Bool(false));
    assert_eq!(safe["no_unwind"], Value::Bool(true));
    assert_eq!(safe["no_abort"], Value::Bool(true));

    let callee = find_entry("rust-path-v1::demo::helper_callee");
    assert_eq!(callee["is_unsafe"], Value::Bool(false));
    assert_eq!(callee["terminates"], Value::Bool(false));
    assert_eq!(callee["no_unwind"], Value::Bool(false));
    assert_eq!(callee["no_abort"], Value::Bool(false));
    assert_eq!(callee["require_inhabited"], Value::Bool(true));

    let expanded = closure["non_normative_context"]["expanded_contracts"]
        .as_array()
        .expect("expanded_contracts array");
    let exp_checked = expanded
        .iter()
        .find(|e| e["identity"].as_str() == Some("rust-path-v1::demo::checked_fn"))
        .expect("missing expanded checked_fn");
    assert!(exp_checked["safety_pre"].is_string(), "got {exp_checked}");
    assert!(exp_checked["post_return"].is_string(), "got {exp_checked}");
}
