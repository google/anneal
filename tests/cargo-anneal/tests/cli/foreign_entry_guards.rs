// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture-side fail-closed gates and `--allow-foreign-exports` flag wiring.

use std::{fs, os::unix::fs::PermissionsExt, path::Path};

use anneal_testkit::sha256_hex;
use serde_json::{Value, json};

use super::*;

fn seed_foreign_guard_pkg() -> tempfile::TempDir {
    let p = tempfile::tempdir().unwrap();
    let d = p.path();
    fs::write(d.join("Spec.lean"), "").unwrap();
    fs::write(d.join("Proof.lean"), "").unwrap();
    fs::write(d.join("lib.rs"), "pub fn f() -> u64 { 0 }\n").unwrap();
    fs::create_dir(d.join("sysroot")).unwrap();
    fs::write(d.join("lean"), "#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(d.join("lean"), fs::Permissions::from_mode(0o755)).unwrap();

    // Stub capture copies `staged_capture.json` (plus `staged_ffi_exports.json`
    // or dir `staged_ffi_dir`) and records CLI args to `capture.args`.
    let cap = r#"#!/bin/sh
set -eu
dir=$(dirname "$0")
printf '%s\n' "$@" > "$dir/capture.args"
out=''
while [ "$#" -gt 0 ]; do
  if [ "$1" = '--out-dir' ]; then shift; out="$1"; fi
  shift
done
mkdir -p "$out"
: > "$out/Captured.lean"
cp "$dir/staged_capture.json" "$out/capture.json"
if [ -e "$dir/staged_ffi_dir" ]; then
  mkdir -p "$out/ffi_exports.json"
elif [ -e "$dir/staged_ffi_exports.json" ]; then
  cp "$dir/staged_ffi_exports.json" "$out/ffi_exports.json"
fi
printf '{"status":"captured"}\n'
"#;
    fs::write(d.join("cap"), cap).unwrap();
    fs::set_permissions(d.join("cap"), fs::Permissions::from_mode(0o755)).unwrap();
    p
}

fn base_capture_json(
    crate_name: &str,
    allow_foreign: Option<Value>,
    stdlib_crate: Option<&str>,
    scope: Value,
    bodies: Value,
) -> Value {
    let mut cfg = json!({
        "crate_root": "lib.rs",
        "crate_name": crate_name,
        "crate_type": "lib",
        "panic": "unwind",
        "overflow_checks": false,
        "target": "x86_64-unknown-linux-gnu",
        "edition": "2024",
        "cfg": [],
        "env": {},
    });
    if let Some(flag) = allow_foreign {
        cfg["allow_foreign_exports"] = flag;
    }
    if let Some(sc) = stdlib_crate {
        cfg["stdlib_crate"] = json!(sc);
    }
    json!({
        "schema_version": 5,
        "compiler": {"commit": "f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1"},
        "configuration": cfg,
        "source_files": [],
        "census": [],
        "selected": [],
        "program": {"scope": scope, "bodies": bodies},
    })
}

fn foreign_body(identity: &str, is_external: bool) -> Value {
    json!({
        "arg_count": 1,
        "is_unsafe": false,
        "is_external": is_external,
        "identity": identity,
        "abi": {"kind": "c", "unwind": false},
    })
}

fn rust_body(identity: &str) -> Value {
    json!({
        "arg_count": 0,
        "is_unsafe": false,
        "is_external": false,
        "identity": identity,
    })
}

fn valid_ffi_exports_json(identity: &str, symbol: &str) -> Value {
    use std::collections::BTreeMap;

    use cargo_anneal::core::foreign_entry::{
        FfiAmbientObligation, FfiExportManifestAbi, FfiExportManifestEntry, FfiExportManifestParam,
        FfiExportManifestReturn, FfiExportsManifestFile, FfiPassMode, FfiType, ParamValidityClass,
        SymbolBindingKind, compute_export_signature_sha256,
    };

    let target = "x86_64-unknown-linux-gnu".to_owned();
    let pointer_bits = 64u64;
    let c_char_signed = true;
    let u32_ty = FfiType::Int { bits: 32, signed: false, c_alias: None, source_alias: None };
    let mut entry = FfiExportManifestEntry {
        rust_identity: identity.to_owned(),
        symbol: symbol.to_owned(),
        symbol_binding: SymbolBindingKind::NoMangle,
        requires_safety_pre: false,
        abi: FfiExportManifestAbi { kind: "c".to_owned(), unwind: false, c_variadic: false },
        params: vec![FfiExportManifestParam {
            index: 0,
            name: "x".to_owned(),
            ty: u32_ty.clone(),
            pass_mode: FfiPassMode::Direct { ext: None },
            validity_class: ParamValidityClass::BaselineInitialized,
            extra_validity_reasons: Vec::new(),
        }],
        ret: FfiExportManifestReturn { ty: u32_ty, pass_mode: FfiPassMode::Direct { ext: None } },
        signature_sha256: String::new(),
    };
    entry.signature_sha256 = compute_export_signature_sha256(
        &target,
        pointer_bits,
        c_char_signed,
        &entry,
        &BTreeMap::new(),
        &BTreeMap::new(),
    )
    .unwrap();
    serde_json::to_value(FfiExportsManifestFile {
        schema_version: 1,
        target,
        pointer_bits,
        c_char_signed,
        ambient_obligations: vec![FfiAmbientObligation {
            id: "ambient.symbol_binding".to_owned(),
            status: "residual".to_owned(),
            statement: "linker binds exported symbol".to_owned(),
        }],
        exports: vec![entry],
        records: Vec::new(),
        enums: Vec::new(),
    })
    .unwrap()
}

fn run_guard_case(
    d: &Path,
    crate_name: &str,
    extra_verify_args: &[&str],
    extra_rustc_args: &[&str],
    capture_doc: &Value,
    ffi_mode: Option<Option<&Value>>,
    exp: (i32, &str, &str, &str),
) {
    for f in ["staged_capture.json", "staged_ffi_exports.json", "staged_ffi_dir"] {
        let _ = fs::remove_file(d.join(f));
        let _ = fs::remove_dir_all(d.join(f));
    }
    fs::write(d.join("staged_capture.json"), serde_json::to_vec(capture_doc).unwrap()).unwrap();
    match ffi_mode {
        None => {}
        Some(None) => fs::create_dir(d.join("staged_ffi_dir")).unwrap(),
        Some(Some(doc)) => {
            fs::write(d.join("staged_ffi_exports.json"), serde_json::to_vec(doc).unwrap()).unwrap()
        }
    }
    let mut args = vec![
        "verify",
        "--format",
        "json",
        "--capture",
        "./cap",
        "--sysroot",
        "sysroot",
        "--lean",
        "lean",
    ];
    args.extend_from_slice(extra_verify_args);
    args.extend_from_slice(&[
        "rustc",
        "lib.rs",
        "--crate-name",
        crate_name,
        "--spec-file",
        "Spec=Spec.lean",
        "--proof-file",
        "Proof=Proof.lean",
    ]);
    args.extend_from_slice(extra_rustc_args);
    let out = command(Route::Direct, d).args(args).output().unwrap();
    let v: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid receipt json ({e}): status={} stdout={:?} stderr={:?}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        )
    });
    assert!(
        out.status.code() == Some(exp.0)
            && v["status"] == exp.1
            && v["phase"] == exp.2
            && v["detail"].as_str().unwrap_or("").contains(exp.3),
        "expected {exp:?}, got code={:?} receipt={v}",
        out.status.code(),
    );
}

#[test]
fn verify_capture_rejects_foreign_export_flag_and_artifact_mismatches() {
    let p = seed_foreign_guard_pkg();
    let d = p.path();
    let ffi_doc = valid_ffi_exports_json("demo::c_fn", "c_fn");
    let crate_scope = json!({"kind": "crate"});

    // 1. Explicit `false` or non-boolean `allow_foreign_exports` fails closed.
    run_guard_case(
        d,
        "demo",
        &[],
        &[],
        &base_capture_json(
            "demo",
            Some(json!(false)),
            None,
            crate_scope.clone(),
            json!([rust_body("demo::f")]),
        ),
        None,
        (2, "tool_failed", "capture", "must be omitted rather than false"),
    );
    let captured_args = fs::read_to_string(d.join("capture.args")).unwrap();
    assert!(
        captured_args.lines().any(|l| l == "--allow-foreign-exports"),
        "expected non-stdlib verify to pass --allow-foreign-exports:\n{captured_args}"
    );

    run_guard_case(
        d,
        "demo",
        &[],
        &[],
        &base_capture_json(
            "demo",
            Some(json!("yes")),
            None,
            crate_scope.clone(),
            json!([rust_body("demo::f")]),
        ),
        None,
        (2, "tool_failed", "capture", "must be a boolean"),
    );

    // 2. `--allow-stdlib-crate --stdlib-crate core` omits
    //    `--allow-foreign-exports` and rejects `allow_foreign_exports = true`.
    run_guard_case(
        d,
        "core",
        &["--allow-stdlib-crate"],
        &["--select", "f", "--stdlib-crate", "core"],
        &base_capture_json(
            "core",
            Some(json!(true)),
            Some("core"),
            json!({"kind": "selected_unit", "roots": ["f"]}),
            json!([rust_body("core::f")]),
        ),
        None,
        (2, "tool_failed", "capture", "cannot be enabled with stdlib_crate"),
    );
    let stdlib_args = fs::read_to_string(d.join("capture.args")).unwrap();
    assert!(
        !stdlib_args.lines().any(|l| l == "--allow-foreign-exports"),
        "expected --allow-stdlib-crate verify to omit --allow-foreign-exports:\n{stdlib_args}"
    );

    // 3. Foreign-ABI body without `allow_foreign_exports = true` fails closed.
    run_guard_case(
        d,
        "demo",
        &[],
        &[],
        &base_capture_json(
            "demo",
            None,
            None,
            crate_scope.clone(),
            json!([foreign_body("demo::c_fn", false)]),
        ),
        None,
        (2, "tool_failed", "capture", "without configuration.allow_foreign_exports = true"),
    );

    // 4. Foreign-ABI body with `allow_foreign_exports` but missing
    //    `ffi_exports.json`.
    run_guard_case(
        d,
        "demo",
        &[],
        &[],
        &base_capture_json(
            "demo",
            Some(json!(true)),
            None,
            crate_scope.clone(),
            json!([foreign_body("demo::c_fn", false)]),
        ),
        None,
        (2, "tool_failed", "capture", "without ffi_exports.json"),
    );

    // 5. `ffi_exports.json` that is not a regular file fails closed.
    run_guard_case(
        d,
        "demo",
        &[],
        &[],
        &base_capture_json(
            "demo",
            Some(json!(true)),
            None,
            crate_scope.clone(),
            json!([foreign_body("demo::c_fn", false)]),
        ),
        Some(None),
        (2, "tool_failed", "capture", "ffi_exports.json must be a regular file"),
    );

    // 6. `ffi_exports.json` without `allow_foreign_exports` fails closed.
    run_guard_case(
        d,
        "demo",
        &[],
        &[],
        &base_capture_json("demo", None, None, crate_scope.clone(), json!([rust_body("demo::f")])),
        Some(Some(&ffi_doc)),
        (
            2,
            "tool_failed",
            "capture",
            "ffi_exports.json emitted without configuration.allow_foreign_exports = true",
        ),
    );

    // 7. `ffi_exports.json` without any foreign-ABI body fails closed.
    run_guard_case(
        d,
        "demo",
        &[],
        &[],
        &base_capture_json(
            "demo",
            Some(json!(true)),
            None,
            crate_scope.clone(),
            json!([rust_body("demo::f")]),
        ),
        Some(Some(&ffi_doc)),
        (
            2,
            "tool_failed",
            "capture",
            "ffi_exports.json emitted without any foreign-ABI body in capture.json",
        ),
    );

    // 7b. External unwinding foreign-ABI stubs fail closed with or without
    // `ffi_exports.json`, while non-unwinding external `extern "C"` stubs are
    // admitted as outgoing `--assume-stub` declarations and excluded from
    // foreign exports (so pairing them alone with `ffi_exports.json` fails
    // closed as an export-less manifest, and omitting `allow_foreign_exports`
    // + `ffi_exports.json` passes the capture foreign-ABI gate).
    for kind in ["c", "system"] {
        let mut unwinding_stub = foreign_body("demo::c_fn", true);
        unwinding_stub["abi"] = json!({"kind": kind, "unwind": true});
        for ffi_arg in [None, Some(Some(&ffi_doc))] {
            run_guard_case(
                d,
                "demo",
                &[],
                &[],
                &base_capture_json(
                    "demo",
                    Some(json!(true)),
                    None,
                    crate_scope.clone(),
                    json!([unwinding_stub]),
                ),
                ffi_arg,
                (2, "tool_failed", "capture", "external unwinding foreign-ABI body"),
            );
        }
    }
    run_guard_case(
        d,
        "demo",
        &[],
        &[],
        &base_capture_json(
            "demo",
            Some(json!(true)),
            None,
            crate_scope.clone(),
            json!([foreign_body("demo::c_fn", true)]),
        ),
        Some(Some(&ffi_doc)),
        (
            2,
            "tool_failed",
            "capture",
            "ffi_exports.json emitted without any foreign-ABI body in capture.json",
        ),
    );
    {
        for f in ["staged_capture.json", "staged_ffi_exports.json", "staged_ffi_dir"] {
            let _ = fs::remove_file(d.join(f));
            let _ = fs::remove_dir_all(d.join(f));
        }
        let ext_stub_doc = base_capture_json(
            "demo",
            None,
            None,
            crate_scope.clone(),
            json!([rust_body("demo::f"), foreign_body("demo::c_fn", true)]),
        );
        fs::write(d.join("staged_capture.json"), serde_json::to_vec(&ext_stub_doc).unwrap())
            .unwrap();
        let out = command(Route::Direct, d)
            .args([
                "verify",
                "--format",
                "json",
                "--capture",
                "./cap",
                "--sysroot",
                "sysroot",
                "--lean",
                "lean",
                "rustc",
                "lib.rs",
                "--crate-name",
                "demo",
                "--spec-file",
                "Spec=Spec.lean",
                "--proof-file",
                "Proof=Proof.lean",
            ])
            .output()
            .unwrap();
        let v: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_ne!(
            v["phase"], "capture",
            "non-unwinding external foreign-ABI stub should pass capture gate, got {v}"
        );
    }

    // 8. `MirEnvelope` (`--spec-closure`) refuses valid foreign-ABI captures.
    let spec_sha = sha256_hex(b"");
    let sc_doc = json!({
        "root_spec_module": {
            "module": "Spec",
            "sha256": spec_sha,
            "trailing_newline": false,
            "lines": [],
        },
        "imported_spec_modules": {},
        "user_declarations": [{ "module": "Spec", "name": "Spec.specs", "kind": "def" }],
        "envelope_summary": {
            "entries": [{
                "identity": "demo::c_fn",
                "is_unsafe": false,
                "terminates": true,
                "no_unwind": true,
                "no_abort": true,
                "require_inhabited": true,
            }],
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forallSafety", "termination"],
            "gaps": [],
            "law_heads": [],
            "has_step_bounds": false,
        },
    });
    fs::write(d.join("spec-surface.golden.json"), serde_json::to_vec(&sc_doc).unwrap()).unwrap();
    run_guard_case(
        d,
        "demo",
        &[],
        &["--spec-closure", "spec-surface.golden.json"],
        &base_capture_json(
            "demo",
            Some(json!(true)),
            None,
            crate_scope,
            json!([foreign_body("demo::c_fn", false)]),
        ),
        Some(Some(&ffi_doc)),
        (1, "unsupported", "capture", "not yet supported under MirEnvelope"),
    );
}
