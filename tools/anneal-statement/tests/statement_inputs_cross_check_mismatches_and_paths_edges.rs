// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal_statement::inputs` cross-checks, safe relative
//! path reads, inspect/diff guards, and `sha256` / profile-card parsing.

#![forbid(unsafe_code)]

use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_statement::{
    RenderInputs, VerificationStatement, build_statement,
    inputs::parse_profile_card_sha256,
    obtain_inspect_diff_tier_a,
    sha256::{is_sha256_hex, normalize_sha256_hex, sha256_hex},
};
use serde_json::{Value, json};

static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
        let raw = std::env::temp_dir()
            .join(format!("anneal-stmt-inputs-{prefix}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&raw);
        fs::create_dir_all(&raw).unwrap();
        let path = fs::canonicalize(&raw).unwrap();
        Self { path }
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn load_fixture_pair() -> (Value, Value) {
    let fx = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/zerocopy_split_at");
    let raw: Value = serde_json::from_slice(&fs::read(fx.join("receipt.json")).unwrap()).unwrap();
    let insp: Value = serde_json::from_slice(&fs::read(fx.join("inspect.json")).unwrap()).unwrap();
    (raw, insp)
}

fn build_with(
    dir: &Path,
    raw_base: &Value,
    insp_base: &Value,
    source_root: Option<PathBuf>,
    artifacts_dir: Option<PathBuf>,
    mut_raw: impl FnOnce(&mut Value),
    mut_insp: impl FnOnce(&mut Value),
) -> Result<VerificationStatement, String> {
    let mut raw = raw_base.clone();
    let mut insp = insp_base.clone();
    mut_raw(&mut raw);
    mut_insp(&mut insp);
    let raw_bytes = serde_json::to_vec_pretty(&raw).unwrap();
    insp["receipt_sha256"] = json!(sha256_hex(&raw_bytes));
    let raw_path = dir.join("receipt.json");
    let insp_path = dir.join("inspect.json");
    fs::write(&raw_path, raw_bytes).unwrap();
    fs::write(&insp_path, serde_json::to_vec_pretty(&insp).unwrap()).unwrap();
    build_statement(&RenderInputs {
        receipt_path: raw_path,
        inspect_json_path: Some(insp_path),
        cargo_anneal_bin: None,
        artifacts_dir,
        source_root,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
}

#[cfg(unix)]
fn write_mock_sh(path: &Path, script: &str) {
    let st = std::process::Command::new("/bin/sh")
        .args(["-c", "printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"", "--", script])
        .arg(path)
        .status()
        .unwrap();
    assert!(st.success());
}

#[test]
fn cross_check_inspect_against_raw_rejects_every_field_mismatch() {
    let tmp = TempDir::new("xcheck");
    let (raw_base, insp_base) = load_fixture_pair();

    // Baseline and reordered/duplicate `assumed_stubs` sets must pass.
    assert!(build_with(&tmp.path, &raw_base, &insp_base, None, None, |_| {}, |_| {}).is_ok());
    let reordered = build_with(
        &tmp.path,
        &raw_base,
        &insp_base,
        None,
        None,
        |r| {
            r["configuration"]["assumed_stubs"] = json!(["b_stub", "a_stub", "a_stub"]);
        },
        |i| {
            i["receipt"]["assumed_stubs"] = json!(["a_stub", "b_stub"]);
        },
    );
    assert!(reordered.is_ok(), "reordered assumed_stubs failed: {reordered:?}");

    type RawMut = fn(&mut Value);
    let raw_cases: &[(&str, RawMut, &str)] = &[
        ("schema_version", |r| r["schema_version"] = json!(2), "schema_version must be 3"),
        ("status", |r| r["status"] = json!("crate_verified"), "mismatch on `status`"),
        ("crate_name", |r| r["configuration"]["crate_name"] = json!("o"), "crate_name"),
        ("panic", |r| r["configuration"]["panic"] = json!("unwind"), "mismatch on `panic`"),
        (
            "mir_preserve_ub",
            |r| r["configuration"]["mir_preserve_ub"] = json!(false),
            "mir_preserve",
        ),
        ("opt_level", |r| r["configuration"]["opt_level"] = json!(2), "mismatch on `opt_level`"),
        ("debug_assertions", |r| r["configuration"]["debug_assertions"] = json!(true), "debug_"),
        ("overflow_checks", |r| r["configuration"]["overflow_checks"] = json!(true), "overflow_"),
        ("assurance_stage", |r| r["assurance_stage"] = json!("s1"), "assurance_stage"),
        ("horizon", |r| r["horizon"] = json!({"kind": "bounded", "k": 8}), "horizon"),
        ("assumed_stubs", |r| r["configuration"]["assumed_stubs"] = json!(["x"]), "assumed_stubs"),
        ("scope_kind", |r| r["scope"]["kind"] = json!("crate"), "mismatch on `scope_kind`"),
        ("capture_sha256", |r| r["capture_sha256"] = json!("a".repeat(64)), "capture_sha256"),
        ("request_sha256", |r| r["request_sha256"] = json!("a".repeat(64)), "request_sha256"),
        (
            "specification_manifest_sha256",
            |r| r["specification_manifest_sha256"] = json!("a".repeat(64)),
            "specification_manifest_sha256",
        ),
        ("capture_binary_sha256", |r| r["capture_binary_sha256"] = json!("a".repeat(64)), "binary"),
        ("model_manifest_sha256", |r| r["model_manifest_sha256"] = json!("a".repeat(64)), "model_"),
        ("spec_closure_sha256", |r| r["spec_closure_sha256"] = json!("b".repeat(64)), "closure_"),
        ("unhashed", |r| r["toolchain_identity"]["unhashed"] = json!(["M"]), "unhashed"),
        ("assumptions", |r| r["assumptions"] = json!(["altered"]), "mismatch on `assumptions`"),
        ("deferred", |r| r["deferred"] = json!(["item_a"]), "mismatch on `deferred`"),
        ("spec_warnings", |r| r["spec_warnings"] = json!([{"code": "W"}]), "spec_warnings"),
        ("selected", |r| r["selected"] = json!([{"def_id": 2, "path": "x"}]), "selected"),
        ("sources", |r| r["sources"][0]["sha256"] = json!("f".repeat(64)), "mismatch on `sources`"),
        ("theorem", |r| r["audit"]["theorem"] = json!("Proof.other"), "mismatch on `theorem`"),
        ("canonical_root", |r| r["audit"]["canonicalRoot"] = json!("T"), "canonical_root"),
        ("specification", |r| r["audit"]["specification"] = json!("S"), "specification"),
        ("replay", |r| r["audit"]["replay"] = json!(false), "mismatch on `replay`"),
        ("exact_type", |r| r["audit"]["exactType"] = json!(false), "mismatch on `exact_type`"),
        ("replayed_declarations", |r| r["audit"]["replayedDeclarations"] = json!(99), "replayed_"),
    ];

    for (label, mut_raw, needle) in raw_cases {
        let err = build_with(&tmp.path, &raw_base, &insp_base, None, None, mut_raw, |_| {})
            .expect_err(&format!("expected failure for {label}"));
        assert!(err.contains(needle), "case `{label}`: expected `{needle}`, got `{err}`");
    }

    let taint_err = build_with(
        &tmp.path,
        &raw_base,
        &insp_base,
        None,
        None,
        |_| {},
        |i| i["receipt"]["taint_reasons"] = json!(["manual_override"]),
    )
    .unwrap_err();
    assert!(taint_err.contains("mismatch on `taint_reasons`"), "{taint_err}");
}

#[test]
fn relative_source_path_and_inspect_guards_fail_closed() {
    let tmp = TempDir::new("paths");
    let (raw_base, insp_base) = load_fixture_pair();
    let src_root = tmp.path.join("src_root");
    fs::create_dir_all(&src_root).unwrap();
    fs::write(src_root.join("real.rs"), b"pub fn ok() {}\n").unwrap();

    // Reject `--artifacts-dir` combined with `--inspect-json`.
    let art_err = build_with(
        &tmp.path,
        &raw_base,
        &insp_base,
        None,
        Some(tmp.path.join("arts")),
        |_| {},
        |_| {},
    )
    .unwrap_err();
    assert!(art_err.contains("cannot be combined with `--inspect-json`"), "{art_err}");

    let mut bad_paths: Vec<(&str, &str)> = vec![
        ("/etc/passwd.rs", "must not be absolute"),
        ("../escape.rs", "disallowed segment"),
        ("./real.rs", "disallowed segment"),
    ];
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(&src_root, src_root.join("sym_dir")).unwrap();
        std::os::unix::fs::symlink(src_root.join("real.rs"), src_root.join("sym_leaf.rs")).unwrap();
        bad_paths.push(("sym_dir/real.rs", "traverses a symlink"));
        bad_paths.push(("sym_leaf.rs", "traverses a symlink"));
    }

    for (rel, needle) in bad_paths {
        let err = build_with(
            &tmp.path,
            &raw_base,
            &insp_base,
            Some(src_root.clone()),
            None,
            |r| r["sources"][0]["relative_path"] = json!(rel),
            |i| i["receipt"]["sources"][0]["relative_path"] = json!(rel),
        )
        .unwrap_err();
        assert!(err.contains(needle), "rel `{rel}`: expected `{needle}`, got `{err}`");
    }
}

#[cfg(unix)]
#[test]
fn live_inspect_and_diff_tier_a_reject_stub_errors_and_inconsistent_json() {
    let tmp = TempDir::new("diff_tier_a");
    let base_p = tmp.path.join("base.json");
    let head_p = tmp.path.join("head.json");
    fs::write(&base_p, b"{}").unwrap();
    fs::write(&head_p, b"{}").unwrap();
    let exp_base = sha256_hex(b"{}");
    let exp_head = sha256_hex(b"{}");

    // Live `build_statement` rejecting non-zero and non-UTF-8 `cargo-anneal`.
    let fail_bin = tmp.path.join("fail.sh");
    write_mock_sh(&fail_bin, "#!/bin/sh\necho 'boom' >&2\nexit 2\n");
    let live_fail = build_statement(&RenderInputs {
        receipt_path: base_p.clone(),
        inspect_json_path: None,
        cargo_anneal_bin: Some(fail_bin.clone()),
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(live_fail.contains("rejected receipt"), "{live_fail}");

    let non_utf8_bin = tmp.path.join("non_utf8.sh");
    write_mock_sh(&non_utf8_bin, "#!/bin/sh\nprintf '\\377\\376'\n");
    let live_utf8 = build_statement(&RenderInputs {
        receipt_path: base_p.clone(),
        inspect_json_path: None,
        cargo_anneal_bin: Some(non_utf8_bin.clone()),
        artifacts_dir: None,
        source_root: None,
        spec_closure_path: None,
        spec_lean_path: None,
        capture_json_path: None,
        root_manifest_path: None,
        profile_card_path: None,
    })
    .unwrap_err();
    assert!(live_utf8.contains("non-UTF-8 JSON"), "{live_utf8}");

    assert!(
        obtain_inspect_diff_tier_a(&base_p, &head_p, Some(&fail_bin), &exp_base, &exp_head)
            .unwrap_err()
            .contains("rejected receipts")
    );
    assert!(
        obtain_inspect_diff_tier_a(&base_p, &head_p, Some(&non_utf8_bin), &exp_base, &exp_head)
            .unwrap_err()
            .contains("non-UTF-8 JSON")
    );

    let stub = tmp.path.join("diff_stub.sh");
    let run_json = |payload: &Value| {
        let s = serde_json::to_string(payload).unwrap();
        let script = format!("#!/bin/sh\ncat <<'EOF'\n{s}\nEOF\n");
        write_mock_sh(&stub, &script);
        obtain_inspect_diff_tier_a(&base_p, &head_p, Some(&stub), &exp_base, &exp_head).unwrap_err()
    };

    let bad_sha = run_json(&json!({
        "base_receipt_sha256": "a".repeat(64),
        "head_receipt_sha256": exp_head,
        "has_regressions": false,
        "changes": []
    }));
    assert!(bad_sha.contains("SHA-256 mismatch"), "{bad_sha}");

    let bad_inv = run_json(&json!({
        "base_receipt_sha256": exp_base,
        "head_receipt_sha256": exp_head,
        "base_invariant_violations": ["bad envelope"],
        "has_regressions": false,
        "changes": []
    }));
    assert!(bad_inv.contains("`base_invariant_violations`"), "{bad_inv}");

    let bad_unk = run_json(&json!({
        "base_receipt_sha256": exp_base,
        "head_receipt_sha256": exp_head,
        "head_unrecognized_fields": ["/extra"],
        "has_regressions": false,
        "changes": []
    }));
    assert!(bad_unk.contains("`head_unrecognized_fields`"), "{bad_unk}");

    let empty_tier_a = run_json(&json!({
        "base_receipt_sha256": exp_base,
        "head_receipt_sha256": exp_head,
        "has_regressions": true,
        "changes": [{"tier": "tier_c", "field": "timing"}]
    }));
    assert!(empty_tier_a.contains("zero `tier_a`"), "{empty_tier_a}");
}

#[test]
fn sha256_multiblock_vectors_hex_validation_and_profile_card_errors() {
    for (len, expected) in [
        (55, "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
        (56, "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"),
        (64, "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
        (128, "6836cf13bac400e9105071cd6af47084dfacad4e5e302c94bfed24e013afb73e"),
    ] {
        assert_eq!(sha256_hex(&vec![b'a'; len]), expected, "len={len}");
    }

    let upper_64 = "A".repeat(64);
    assert!(!is_sha256_hex(&upper_64));
    assert_eq!(normalize_sha256_hex(&upper_64), Some("a".repeat(64)));
    assert!(!is_sha256_hex(&"a".repeat(63)));
    assert!(normalize_sha256_hex(&"a".repeat(65)).is_none());
    assert!(normalize_sha256_hex(&format!("{}g", "a".repeat(63))).is_none());

    let err_missing = parse_profile_card_sha256("# Profile Card\nno hash here\n").unwrap_err();
    assert!(err_missing.contains("could not extract 64-hex"), "{err_missing}");
    let err_short = parse_profile_card_sha256("| Canonical Content Hash | `abcd` |\n").unwrap_err();
    assert!(err_short.contains("could not extract 64-hex"), "{err_short}");
    let ok_comment = parse_profile_card_sha256(&format!(
        "<!-- Canonical-Content-SHA256:\n     {} -->\n",
        "B".repeat(64)
    ))
    .unwrap();
    assert_eq!(ok_comment, "b".repeat(64));
}
