// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs, io,
    path::Path,
    time::Duration,
};

use cargo_anneal::{
    ActiveSandbox, Checker, Failure, SandboxMode, TargetAuditRequest, TargetBindings, TargetModule,
    TargetRole, sandbox::DEFAULT_MAX_INSPECTOR_RESULT_BYTES, source_starts_with_module_keyword,
};

fn assert_failure(err: Failure, code: i32, phase: &str, needle: &str) {
    assert_eq!(err.code, code, "wrong code in {err:?}");
    assert_eq!(err.phase, phase, "wrong phase in {err:?}");
    assert!(err.message.contains(needle), "expected message containing {needle:?}, got: {err:?}");
}

fn sample_request(root: &Path) -> TargetAuditRequest {
    let mod_p = root.join("Model.lean");
    let spec_p = root.join("Spec.lean");
    let exp_p = root.join("Expected.lean");
    let prf_p = root.join("Proof.lean");
    for p in [&mod_p, &spec_p, &exp_p, &prf_p] {
        fs::write(p, b"-- stub\n").unwrap();
    }
    let h = "a".repeat(64);
    TargetAuditRequest {
        modules: vec![
            TargetModule {
                module: "Model".into(),
                source: mod_p,
                expected_sha256: h.clone(),
                role: TargetRole::Model,
            },
            TargetModule {
                module: "Spec".into(),
                source: spec_p,
                expected_sha256: h.clone(),
                role: TargetRole::Specification,
            },
            TargetModule {
                module: "Expected".into(),
                source: exp_p,
                expected_sha256: h.clone(),
                role: TargetRole::Expected,
            },
            TargetModule {
                module: "Proof".into(),
                source: prf_p,
                expected_sha256: h.clone(),
                role: TargetRole::Proof,
            },
        ],
        theorem_module: "Proof".into(),
        theorem_name: "Proof.ok".into(),
        expected_module: "Expected".into(),
        expected_declaration: "Expected.claim".into(),
        canonical_root: "Trusted.MirSemantics.CrateTheorem".into(),
        subject_declaration: "Captured.fn".into(),
        specification_declaration: "Spec.spec".into(),
        allow_sorry_in_proof: false,
        bindings: TargetBindings {
            request_sha256: h.clone(),
            capture_sha256: h.clone(),
            model_manifest_sha256: h.clone(),
            specification_manifest_sha256: h,
        },
    }
}

#[test]
fn source_starts_with_module_keyword_whitespace_comments_and_bom() {
    for valid in [
        &b"module"[..],
        b"module\nprelude",
        b"module\r\n",
        b"module\tprelude",
        b"module prelude",
        b"module--comment\n",
        b"module/-block-/\n",
        b" \t\r\n-- lead\n/- outer /- inner -/ outer -/  module ",
        b"-- line\n-- line2\nmodule",
    ] {
        assert!(source_starts_with_module_keyword(valid), "expected true for {valid:?}");
    }

    for invalid in [
        &b""[..],
        b"   \t\r\n",
        b"-- just comment\n",
        b"/- unterminated module",
        b"/- nested /- unclosed -/ module",
        b"\xef\xbb\xbfmodule\n",
        b"\xffmodule\n",
        b"module_foo",
        b"modules",
        b"module1",
        b"module;",
        b"import Init\nmodule\n",
        b"prelude\nmodule\n",
    ] {
        assert!(!source_starts_with_module_keyword(invalid), "expected false for {invalid:?}");
    }
}

#[test]
fn target_role_allows_exhaustive_5x5_authority_matrix() {
    use TargetRole::{Capture, Expected, Model, Proof, Specification};
    let all = [Model, Specification, Capture, Expected, Proof];
    let expected: [(TargetRole, &[TargetRole]); 5] = [
        (Model, &[Model]),
        (Capture, &[Model, Capture]),
        (Specification, &[Model, Specification]),
        (Expected, &[Model, Specification, Capture, Expected]),
        (Proof, &[Model, Specification, Capture, Expected, Proof]),
    ];
    for (role, allowed) in expected {
        for dep in all {
            assert_eq!(
                role.allows(dep),
                allowed.contains(&dep),
                "unexpected TargetRole::allows({role:?}, {dep:?})"
            );
        }
    }
}

#[test]
fn checker_env_defaults_setters_limits_and_export_path_guards() {
    let tmp = tempfile::tempdir().unwrap();
    let missing = tmp.path().join("no_such_root");
    let Err(err) = Checker::new_with_env(&missing, None, []) else {
        panic!("expected missing root error");
    };
    assert_eq!(err.kind(), io::ErrorKind::NotFound);

    let ambient = [
        ("LEAN_PATH".to_owned(), "/evil".to_owned()),
        ("HOME".to_owned(), tmp.path().display().to_string()),
    ];
    let mut c = Checker::new_with_env(tmp.path(), Some(Path::new("rel/lean")), ambient).unwrap();
    assert_eq!(c.root(), fs::canonicalize(tmp.path()).unwrap());
    assert!(c.stage().is_dir());
    assert!(c.lean().is_absolute() && c.lean().ends_with("rel/lean"));
    assert!(!c.environment().contains_key("LEAN_PATH"));
    assert_eq!(c.environment().get("PATH").map(String::as_str), Some("/usr/bin:/bin"));
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let mode = fs::metadata(c.stage()).unwrap().permissions().mode() & 0o777;
        assert_eq!(mode, 0o700, "stage dir must be 0o700");
    }

    assert!(!c.paranoid_quorum());
    c.set_paranoid_quorum(true);
    assert!(c.paranoid_quorum());

    assert_eq!(c.sandbox_mode(), SandboxMode::PreferBwrapOrLandlock);
    assert_eq!(c.active_sandbox(), None);
    c.set_sandbox_mode(SandboxMode::Unsandboxed);
    assert_eq!(c.sandbox_mode(), SandboxMode::Unsandboxed);
    assert_eq!(c.active_sandbox(), Some(ActiveSandbox::None));

    c.set_child_timeout(Duration::from_secs(42));
    assert_eq!(c.child_timeout(), Duration::from_secs(42));

    assert_eq!(c.max_inspector_result_bytes(), DEFAULT_MAX_INSPECTOR_RESULT_BYTES);
    c.set_max_inspector_result_bytes(Some(4096)).unwrap();
    assert_eq!(c.max_inspector_result_bytes(), 4096);
    c.set_max_inspector_result_bytes(None).unwrap();
    assert_eq!(c.max_inspector_result_bytes(), DEFAULT_MAX_INSPECTOR_RESULT_BYTES);
    assert_failure(
        c.set_max_inspector_result_bytes(Some(0)).unwrap_err(),
        2,
        "door1",
        "at least 1",
    );
    assert_failure(
        c.set_max_inspector_result_bytes(Some(1 << 40)).unwrap_err(),
        2,
        "door1",
        "hard ceiling",
    );

    // Memory limit defaults, floors, and overrides across modes.
    assert!(!c.allow_unpinned_lean());
    assert_eq!(c.effective_lean_memory_limit_mb(Some("correspondence-preflight")), 8192);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("correspondence-audit")), 8192);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("audit")), 4096);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("resolve-imports")), 2048);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("compile-inspector")), 2048);
    assert_eq!(c.effective_lean_memory_limit_mb(None), 2048);

    c.set_lean_memory_limit_mb(Some(1024));
    assert_eq!(c.effective_lean_memory_limit_mb(Some("correspondence-audit")), 8192);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("audit")), 4096);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("resolve-imports")), 1024);
    assert_eq!(c.effective_lean_memory_limit_mb(None), 1024);

    c.set_allow_unpinned_lean(true);
    assert!(c.allow_unpinned_lean());
    assert_eq!(c.effective_lean_memory_limit_mb(Some("resolve-imports")), 4096);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("compile-inspector")), 4096);
    assert_eq!(c.effective_lean_memory_limit_mb(None), 1024);

    c.set_lean_memory_limit_mb(Some(12_000));
    assert_eq!(c.effective_lean_memory_limit_mb(Some("correspondence-audit")), 12_000);
    assert_eq!(c.effective_lean_memory_limit_mb(None), 12_000);
    c.set_lean_memory_limit_mb(None);
    assert_eq!(c.effective_lean_memory_limit_mb(Some("resolve-imports")), 4096);

    c.set_generated_modules(BTreeSet::from(["Proof.Gen".to_owned()]));
    c.set_spec_preflight_mode_via_spec_preflight(true);
    c.set_use_olean_cache(false);
    c.set_no_rebuild_bundled(true);
    c.set_prebuilt_olean_dir(Some(tmp.path().join("prebuilt")));
    c.set_require_prebuilt_olean_dir(true);
    c.set_olean_disk_cache_dir(Some(tmp.path().join("cache")));
    assert_eq!(c.olean_cache_stats(), (0, 0));

    // Export destination path validation fails closed on non-normal paths.
    for bad in ["", "out/", ".", "..", "a/.", "a/.."] {
        assert_failure(
            c.export_target_oleans(Path::new(bad)).unwrap_err(),
            2,
            "export-lean-lib",
            "invalid export destination path",
        );
    }
    let file_dst = tmp.path().join("not_a_dir");
    fs::write(&file_dst, b"x").unwrap();
    assert_failure(
        c.export_target_oleans(&file_dst).unwrap_err(),
        2,
        "export-lean-lib",
        "unexpected non-directory destination",
    );
    #[cfg(unix)]
    {
        let sym_dst = tmp.path().join("sym_dst");
        std::os::unix::fs::symlink(tmp.path(), &sym_dst).unwrap();
        assert_failure(
            c.export_target_oleans(&sym_dst).unwrap_err(),
            2,
            "export-lean-lib",
            "unexpected non-directory destination",
        );
    }
    assert!(!c.export_target_oleans_gated(&tmp.path().join("fresh_out"), false).unwrap());
}

#[test]
fn pre_lean_target_validation_and_admission_fail_closed() {
    let tmp = tempfile::tempdir().unwrap();
    let fake_lean = tmp.path().join("lean");
    fs::write(&fake_lean, b"").unwrap();
    let mut c = Checker::new(tmp.path(), Some(&fake_lean)).unwrap();

    // Inspect/admit APIs fail closed before tool_admission succeeds.
    assert_failure(c.admitted().unwrap_err(), 2, "admission", "tool_admission must succeed");
    assert_failure(
        c.inspect_headers(&[]).unwrap_err(),
        2,
        "admission",
        "tool_admission must succeed",
    );
    assert_failure(
        c.inspect_spec_preflight(&[]).unwrap_err(),
        2,
        "admission",
        "tool_admission must succeed",
    );

    let req = sample_request(tmp.path());
    let mut bad_src = req.clone();
    bad_src.modules[0].source = tmp.path().join("missing.lean");
    assert_failure(
        c.inspect_target(&bad_src).unwrap_err(),
        2,
        "target-audit",
        "cannot read target source",
    );

    let full_modes = BTreeMap::from([
        ("Model".to_owned(), false),
        ("Spec".to_owned(), false),
        ("Expected".to_owned(), false),
        ("Proof".to_owned(), false),
    ]);
    for bad_spec in ["", "Spec-1", "1Spec", "Spec..Sub"] {
        let mut bad_req = req.clone();
        bad_req.modules[1].module = bad_spec.to_owned();
        let mut modes = full_modes.clone();
        modes.insert(bad_spec.to_owned(), false);
        assert_failure(
            c.inspect_target_with_modes(&bad_req, &modes).unwrap_err(),
            1,
            "target-input",
            "invalid target module name",
        );
    }

    let mut incomplete_modes = full_modes.clone();
    incomplete_modes.remove("Proof");
    assert_failure(
        c.inspect_target_with_modes(&req, &incomplete_modes).unwrap_err(),
        2,
        "target-audit",
        "missing isModule expectation for Proof",
    );
    assert_failure(
        c.inspect_target_with_modes(&req, &full_modes).unwrap_err(),
        2,
        "admission",
        "tool_admission must succeed",
    );
    assert_failure(
        c.inspect_target_export(&req).unwrap_err(),
        2,
        "admission",
        "tool_admission must succeed",
    );

    // tool_admission and run_target reject missing TrustedBoundary.lean.
    assert_failure(c.tool_admission().unwrap_err(), 2, "tool-snapshot", "TrustedBoundary.lean");
    assert_failure(c.run_target(&req).unwrap_err(), 2, "tool-snapshot", "TrustedBoundary.lean");
}
