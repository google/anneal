// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Binding of the request's standard-library crate to the capture.

use super::*;

#[cfg(unix)]
#[test]
fn verify_passes_stdlib_crate_flag_and_rejects_mismatched_capture_capability() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    fs::write(project.path().join("lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    fs::write(project.path().join("Spec.lean"), b"").unwrap();
    fs::write(project.path().join("Proof.lean"), b"").unwrap();
    let sysroot = project.path().join("sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let fake_lean = project.path().join("lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();
    let recorded_args = project.path().join("capture_args.txt");
    let fake_capture = project.path().join("fake-capture");

    // A capture with relaxed language-item admission must never satisfy a
    // request that did not ask for it, and vice versa.
    for (request_capability, manifest_capability) in [(true, ""), (false, "\"core\"")] {
        let stdlib_field = if manifest_capability.is_empty() {
            String::new()
        } else {
            format!(",\\n\"stdlib_crate\": {manifest_capability}")
        };
        let script = format!(
            "#!/bin/sh\n\
             out_dir=\"\"\n\
             : > \"{args_file}\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               printf '%s\\n' \"$1\" >> \"{args_file}\"\n\
               if [ \"$1\" = \"--out-dir\" ]; then shift; out_dir=\"$1\"; fi\n\
               shift\n\
             done\n\
             mkdir -p \"$out_dir\"\n\
             printf '{{\\n\
               \"schema_version\": 5,\\n\
               \"compiler\": {{\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"}},\\n\
               \"configuration\": {{\\n\
                 \"crate_root\": \"lib.rs\",\\n\
                 \"crate_name\": \"core\",\\n\
                 \"crate_type\": \"lib\",\\n\
                 \"panic\": \"unwind\",\\n\
                 \"overflow_checks\": false,\\n\
                 \"target\": \"x86_64-unknown-linux-gnu\",\\n\
                 \"edition\": \"2024\",\\n\
                 \"cfg\": [],\\n\
                 \"env\": {{}}{stdlib_field}\\n\
               }},\\n\
               \"source_files\": [],\\n\
               \"census\": [],\\n\
               \"selected\": [],\\n\
               \"program\": {{\"scope\": {{\"kind\": \"selected_unit\", \"roots\": [\"f\"]}}, \"bodies\": []}}\\n\
             }}\\n' > \"$out_dir/capture.json\"\n\
             printf '{{\"status\":\"captured\"}}\\n'\n",
            args_file = recorded_args.display(),
        );
        fs::write(&fake_capture, script).unwrap();
        fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();
        let mut args = vec![
            "verify",
            "--format",
            "json",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
        ];
        if request_capability {
            args.push("--allow-stdlib-crate");
        }
        args.extend([
            "rustc",
            "lib.rs",
            "--crate-name",
            "core",
            "--select",
            "f",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ]);
        if request_capability {
            args.extend(["--stdlib-crate", "core"]);
        }
        let output = command(Route::Direct, project.path()).args(&args).output().unwrap();
        let expected_stderr = if request_capability { "--allow-stdlib-crate" } else { "" };
        assert_result(&output, 2, "", expected_stderr);
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "tool_failed", "{receipt}");
        assert_eq!(receipt["phase"], "capture", "{receipt}");
        assert_eq!(
            receipt["taint_reasons"],
            if request_capability {
                serde_json::json!(["unauthenticated_stdlib_crate"])
            } else {
                serde_json::json!([])
            },
            "{receipt}"
        );
        assert!(
            receipt["detail"]
                .as_str()
                .unwrap_or("")
                .contains("capture differs from the requested compilation or scope"),
            "{receipt}"
        );
        let args_text = fs::read_to_string(&recorded_args).unwrap();
        let recorded: Vec<&str> = args_text.lines().collect();
        assert_eq!(
            recorded.windows(2).any(|w| w == ["--stdlib-crate", "core"]),
            request_capability,
            "capture args:\n{args_text}"
        );
    }
}

#[cfg(unix)]
#[test]
fn verify_rejects_whole_crate_stdlib_crate_as_unsupported() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    fs::write(project.path().join("lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    fs::write(project.path().join("Spec.lean"), b"").unwrap();
    fs::write(project.path().join("Proof.lean"), b"").unwrap();
    let sysroot = project.path().join("sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let fake_lean = project.path().join("fake-lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();
    let capture_invoked = project.path().join("capture_invoked");
    let fake_capture = project.path().join("fake-capture");
    let capture_script = format!("#!/bin/sh\n: > {:?}\nexit 99\n", capture_invoked.display());
    fs::write(&fake_capture, capture_script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let request_path = project.path().join("request.json");
    fs::write(
        &request_path,
        r#"{
  "schema_version": 1,
  "compilation": {
    "source_root": ".",
    "crate_root": "lib.rs",
    "crate_name": "core",
    "source_files": ["lib.rs"],
    "stdlib_crate": "core"
  },
  "scope": {"kind": "crate"},
  "proof": {
    "source_root": ".",
    "specification": "Spec.specs",
    "theorem": "Proof.verify",
    "sources": [
      {"module": "Spec", "path": "Spec.lean", "role": "specification"},
      {"module": "Proof", "path": "Proof.lean", "role": "proof"}
    ]
  }
}
"#,
    )
    .unwrap();

    let request_args = [
        "verify",
        "--format",
        "json",
        "--allow-stdlib-crate",
        "--capture",
        fake_capture.to_str().unwrap(),
        "--sysroot",
        sysroot.to_str().unwrap(),
        "--lean",
        fake_lean.to_str().unwrap(),
        "--request",
        request_path.to_str().unwrap(),
    ];
    let rustc_args = [
        "verify",
        "--format",
        "json",
        "--allow-stdlib-crate",
        "--capture",
        fake_capture.to_str().unwrap(),
        "--sysroot",
        sysroot.to_str().unwrap(),
        "--lean",
        fake_lean.to_str().unwrap(),
        "rustc",
        "lib.rs",
        "--crate-name",
        "core",
        "--stdlib-crate",
        "core",
        "--spec-file",
        "Spec=Spec.lean",
        "--proof-file",
        "Proof=Proof.lean",
    ];
    for args in [&request_args[..], &rustc_args[..]] {
        let output = command(Route::Direct, project.path()).args(args).output().unwrap();
        assert_result(&output, 1, "", "--allow-stdlib-crate");
        let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(receipt["status"], "unsupported", "{receipt}");
        assert_eq!(receipt["phase"], "request", "{receipt}");
        assert_eq!(
            receipt["taint_reasons"],
            serde_json::json!(["unauthenticated_stdlib_crate"]),
            "{receipt}"
        );
        assert!(
            receipt["detail"]
                .as_str()
                .unwrap_or("")
                .contains("--stdlib-crate requires selected scope"),
            "{receipt}"
        );
        assert!(!capture_invoked.exists(), "capture should not be invoked for {args:?}");
    }
}

#[cfg(unix)]
#[test]
fn verify_rejects_stdlib_crate_without_allow_flag() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    fs::write(project.path().join("lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    fs::write(project.path().join("Spec.lean"), b"").unwrap();
    fs::write(project.path().join("Proof.lean"), b"").unwrap();
    let sysroot = project.path().join("sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let fake_lean = project.path().join("fake-lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();
    let capture_invoked = project.path().join("capture_invoked");
    let fake_capture = project.path().join("fake-capture");
    let capture_script = format!("#!/bin/sh\n: > {:?}\nexit 99\n", capture_invoked.display());
    fs::write(&fake_capture, capture_script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let request_path = project.path().join("request.json");
    fs::write(
        &request_path,
        r#"{
  "schema_version": 1,
  "compilation": {
    "source_root": ".",
    "crate_root": "lib.rs",
    "crate_name": "core",
    "source_files": ["lib.rs"],
    "stdlib_crate": "core"
  },
  "scope": {"kind": "selected_unit", "roots": ["f"]},
  "proof": {
    "source_root": ".",
    "specification": "Spec.specs",
    "theorem": "Proof.verify",
    "sources": [
      {"module": "Spec", "path": "Spec.lean", "role": "specification"},
      {"module": "Proof", "path": "Proof.lean", "role": "proof"}
    ]
  }
}
"#,
    )
    .unwrap();

    // Negative control 1: `--request` JSON with `compilation.stdlib_crate`
    // fails closed unless `--allow-stdlib-crate` is passed on the CLI.
    let req_out = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "--request",
            request_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&req_out, 1, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&req_out.stdout).unwrap();
    assert_eq!(receipt["status"], "unsupported", "{receipt}");
    assert_eq!(receipt["phase"], "request", "{receipt}");
    assert_eq!(receipt["taint_reasons"], serde_json::json!([]), "{receipt}");
    assert!(receipt["detail"].as_str().unwrap_or("").contains("--allow-stdlib-crate"), "{receipt}");
    assert!(!capture_invoked.exists(), "capture must not run without --allow-stdlib-crate");

    // Negative control 2: `verify rustc --stdlib-crate core` without
    // `--allow-stdlib-crate` fails at argument validation (exit 2).
    let rustc_out = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "rustc",
            "lib.rs",
            "--crate-name",
            "core",
            "--stdlib-crate",
            "core",
            "--select",
            "f",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ])
        .output()
        .unwrap();
    assert_result(&rustc_out, 2, "", "--allow-stdlib-crate");
    assert!(rustc_out.stdout.is_empty(), "{rustc_out:?}");
    assert!(!capture_invoked.exists(), "capture must not run without --allow-stdlib-crate");

    // Negative control 3: `--allow-stdlib-crate` conflicts with
    // `--allow-unstable-feature` at argument validation (exit 2).
    let conflict_out = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--allow-stdlib-crate",
            "--allow-unstable-feature",
            "doc_cfg",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "--request",
            request_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&conflict_out, 2, "", "--allow-stdlib-crate");
    assert!(conflict_out.stdout.is_empty(), "{conflict_out:?}");

    // Positive control: adding `--allow-stdlib-crate` admits the `--request`
    // JSON `compilation.stdlib_crate`, invokes capture, and taints the receipt.
    let allowed_out = command(Route::Direct, project.path())
        .args([
            "verify",
            "--format",
            "json",
            "--allow-stdlib-crate",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--lean",
            fake_lean.to_str().unwrap(),
            "--request",
            request_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&allowed_out, 2, "", "--allow-stdlib-crate");
    assert!(capture_invoked.exists(), "capture must run when --allow-stdlib-crate is supplied");
    let allowed_receipt: serde_json::Value = serde_json::from_slice(&allowed_out.stdout).unwrap();
    assert_eq!(allowed_receipt["phase"], "capture", "{allowed_receipt}");
    assert_eq!(
        allowed_receipt["taint_reasons"],
        serde_json::json!(["unauthenticated_stdlib_crate"]),
        "{allowed_receipt}"
    );
}

#[test]
fn verify_allow_stdlib_crate_taints_early_failure_and_quiet_human_card() {
    let project = tempfile::tempdir().unwrap();
    let req = project.path().join("bad.json");
    std::fs::write(&req, b"not JSON\n").unwrap();

    let mut json_cmd = command(Route::Direct, project.path());
    json_cmd.args(["verify", "--format", "json", "--allow-stdlib-crate", "--request"]).arg(&req);
    #[cfg(not(feature = "setup"))]
    json_cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let json_out = json_cmd.output().unwrap();
    assert_result(&json_out, 1, "", "TAINTED");
    let receipt: serde_json::Value = serde_json::from_slice(&json_out.stdout).unwrap();
    assert_eq!(
        receipt["taint_reasons"],
        serde_json::json!(["unauthenticated_stdlib_crate"]),
        "{receipt}"
    );

    let mut quiet_cmd = command(Route::Direct, project.path());
    quiet_cmd
        .args(["-q", "verify", "--format", "human", "--allow-stdlib-crate", "--request"])
        .arg(&req);
    #[cfg(not(feature = "setup"))]
    quiet_cmd.args(["--capture", "cap", "--sysroot", "sys", "--lean", "lean"]);
    let quiet_out = quiet_cmd.output().unwrap();
    assert_result(&quiet_out, 1, "[TAINTED RUN: unauthenticated_stdlib_crate]", "TAINTED");
    let stdout = String::from_utf8_lossy(&quiet_out.stdout);
    assert!(
        stdout.contains("! TAINT    : unauthenticated_stdlib_crate (--allow-stdlib-crate)"),
        "{stdout}"
    );
}

#[cfg(unix)]
#[test]
fn shard_plan_rejects_stdlib_crate_without_allow_flag() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    fs::write(project.path().join("lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    let sysroot = project.path().join("sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let capture_invoked = project.path().join("capture_invoked");
    let fake_capture = project.path().join("fake-capture");
    let capture_script = format!("#!/bin/sh\n: > {:?}\nexit 99\n", capture_invoked.display());
    fs::write(&fake_capture, capture_script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let request_path = project.path().join("request.json");
    fs::write(
        &request_path,
        r#"{
  "schema_version": 1,
  "compilation": {
    "source_root": ".",
    "crate_root": "lib.rs",
    "crate_name": "core",
    "source_files": ["lib.rs"],
    "stdlib_crate": "core"
  },
  "scope": {"kind": "selected_unit", "roots": ["f"]},
  "proof": {
    "source_root": ".",
    "specification": "Spec.specs",
    "theorem": "Proof.verify",
    "sources": []
  }
}
"#,
    )
    .unwrap();

    // Negative control: `shard-plan --request` with `compilation.stdlib_crate`
    // fails closed unless `--allow-stdlib-crate` is passed on the CLI.
    let denied = command(Route::Direct, project.path())
        .args([
            "shard-plan",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--request",
            request_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&denied, 1, "", "--allow-stdlib-crate");
    assert!(!capture_invoked.exists(), "capture must not run without --allow-stdlib-crate");

    // Positive control: adding `--allow-stdlib-crate` admits the request and
    // proceeds to invoke capture.
    let allowed = command(Route::Direct, project.path())
        .args([
            "shard-plan",
            "--allow-stdlib-crate",
            "--capture",
            fake_capture.to_str().unwrap(),
            "--sysroot",
            sysroot.to_str().unwrap(),
            "--request",
            request_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert_result(&allowed, 2, "", "shard-plan failed (capture)");
    assert!(capture_invoked.exists(), "capture must run when --allow-stdlib-crate is supplied");
}
