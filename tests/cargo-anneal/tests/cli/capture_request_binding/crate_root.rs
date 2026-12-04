// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Binding of the request's crate root to the capture.

use super::*;

#[cfg(unix)]
#[test]
fn verify_rejects_mismatched_capture_crate_root() {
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
    let fake_capture = project.path().join("fake-capture");
    let script = "#!/bin/sh\n\
         out_dir=\"\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           if [ \"$1\" = \"--out-dir\" ]; then shift; out_dir=\"$1\"; fi\n\
           shift\n\
         done\n\
         mkdir -p \"$out_dir\"\n\
         cat > \"$out_dir/capture.json\" <<'JSON'\n\
         {\n\
           \"schema_version\": 5,\n\
           \"compiler\": {\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"},\n\
           \"configuration\": {\n\
             \"crate_root\": \"other.rs\",\n\
             \"crate_name\": \"demo\",\n\
             \"crate_type\": \"lib\",\n\
             \"panic\": \"unwind\",\n\
             \"overflow_checks\": false,\n\
             \"target\": \"x86_64-unknown-linux-gnu\",\n\
             \"edition\": \"2024\",\n\
             \"cfg\": [],\n\
             \"env\": {}\n\
           },\n\
           \"source_files\": [],\n\
           \"census\": [],\n\
           \"selected\": [],\n\
           \"program\": {\"scope\": {\"kind\": \"selected_unit\", \"roots\": [\"f\"]}, \"bodies\": []}\n\
         }\n\
         JSON\n\
         printf '{\"status\":\"captured\"}\\n'\n";
    fs::write(&fake_capture, script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let output = command(Route::Direct, project.path())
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
            "demo",
            "--select",
            "f",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ])
        .output()
        .unwrap();
    assert_result(&output, 2, "", "");
    let receipt: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(receipt["status"], "tool_failed", "{receipt}");
    assert_eq!(receipt["phase"], "capture", "{receipt}");
    assert!(
        receipt["detail"]
            .as_str()
            .unwrap_or("")
            .contains("capture differs from the requested compilation or scope"),
        "{receipt}"
    );
}

#[cfg(unix)]
#[test]
fn verify_rejects_unclean_request_crate_root_spellings() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    fs::create_dir_all(project.path().join("src")).unwrap();
    fs::write(project.path().join("src/lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    fs::write(project.path().join("Spec.lean"), b"").unwrap();
    fs::write(project.path().join("Proof.lean"), b"").unwrap();
    let sysroot = project.path().join("sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let fake_lean = project.path().join("lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 0\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();

    let write_fake_capture = |name: &str, crate_root_field: &str| {
        let path = project.path().join(name);
        let script = format!(
            "#!/bin/sh\n\
             out_dir=\"\"\n\
             while [ \"$#\" -gt 0 ]; do\n\
               if [ \"$1\" = \"--out-dir\" ]; then shift; out_dir=\"$1\"; fi\n\
               shift\n\
             done\n\
             mkdir -p \"$out_dir\"\n\
             cat > \"$out_dir/capture.json\" <<'JSON'\n\
             {{\n\
               \"schema_version\": 5,\n\
               \"compiler\": {{\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"}},\n\
               \"configuration\": {{\n\
                 {crate_root_field}\
                 \"crate_name\": \"demo\",\n\
                 \"crate_type\": \"lib\",\n\
                 \"panic\": \"unwind\",\n\
                 \"overflow_checks\": false,\n\
                 \"target\": \"x86_64-unknown-linux-gnu\",\n\
                 \"edition\": \"2024\",\n\
                 \"cfg\": [],\n\
                 \"env\": {{}}\n\
               }},\n\
               \"source_files\": [],\n\
               \"census\": [],\n\
               \"selected\": [],\n\
               \"program\": {{\"scope\": {{\"kind\": \"selected_unit\", \"roots\": [\"f\"]}}, \"bodies\": []}}\n\
             }}\n\
             JSON\n\
             printf -- '-- captured\\n' > \"$out_dir/Captured.lean\"\n\
             printf '{{\"status\":\"captured\"}}\\n'\n"
        );
        fs::write(&path, script).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
        path
    };

    let run_req = |capture_bin: &std::path::Path,
                   crate_root: &str,
                   source_files: &[&str],
                   expected_code: i32|
     -> serde_json::Value {
        let req_path = project.path().join("request.json");
        let req = serde_json::json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": crate_root,
                "crate_name": "demo",
                "crate_type": "lib",
                "panic": "unwind",
                "overflow_checks": false,
                "target": "x86_64-unknown-linux-gnu",
                "edition": "2024",
                "cfg": [],
                "env": {},
                "source_files": source_files
            },
            "scope": { "kind": "selected_unit", "roots": ["f"] },
            "proof": {
                "source_root": ".",
                "sources": [
                    { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                    { "module": "Proof", "path": "Proof.lean", "role": "proof" }
                ],
                "specification": "Spec.specs",
                "theorem": "Proof.verify"
            }
        });
        fs::write(&req_path, serde_json::to_vec(&req).unwrap()).unwrap();
        let output = command(Route::Direct, project.path())
            .args([
                "verify",
                "--format",
                "json",
                "--capture",
                capture_bin.to_str().unwrap(),
                "--sysroot",
                sysroot.to_str().unwrap(),
                "--lean",
                fake_lean.to_str().unwrap(),
                "--request",
                req_path.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert_result(&output, expected_code, "", "");
        serde_json::from_slice(&output.stdout).unwrap()
    };

    // Canonical relative `crate_root` passes capture authentication and
    // reaches audit, whereas non-canonical spellings (`//`, `/./`, trailing
    // `/`) are rejected fail-closed before capture (even when `source_files`
    // contains the canonical spelling and `Path::eq` would otherwise match).
    let norm_cap = write_fake_capture("fake-capture-norm", "\"crate_root\": \"src/lib.rs\",\n");
    let ok_receipt = run_req(&norm_cap, "src/lib.rs", &["src/lib.rs"], 2);
    assert_eq!(ok_receipt["phase"], "audit", "{ok_receipt}");
    for (crate_root, source_files) in [
        ("src//lib.rs", &["src//lib.rs"][..]),
        ("src/./lib.rs", &["src/./lib.rs"][..]),
        ("src/", &["src/"][..]),
        ("src/./lib.rs", &["src/lib.rs"][..]),
        ("src//lib.rs", &["src/lib.rs"][..]),
    ] {
        let receipt = run_req(&norm_cap, crate_root, source_files, 1);
        assert_eq!(
            receipt["status"], "unsupported",
            "crate_root={crate_root} source_files={source_files:?}: {receipt}"
        );
        assert_eq!(
            receipt["phase"], "inputs",
            "crate_root={crate_root} source_files={source_files:?}: {receipt}"
        );
        assert!(
            receipt["detail"].as_str().unwrap_or("").contains("clean relative paths"),
            "crate_root={crate_root} source_files={source_files:?}: {receipt}"
        );
    }

    // Missing or non-string `crate_root` in `capture.json` still fails closed.
    let missing_cap = write_fake_capture("fake-capture-missing", "");
    let nonstr_cap = write_fake_capture("fake-capture-nonstr", "\"crate_root\": 123,\n");
    for bad_cap in [&missing_cap, &nonstr_cap] {
        let receipt = run_req(bad_cap, "src/lib.rs", &["src/lib.rs"], 2);
        assert_eq!(receipt["phase"], "capture", "{receipt}");
        assert!(
            receipt["detail"]
                .as_str()
                .unwrap_or("")
                .contains("capture differs from the requested compilation or scope"),
            "{receipt}"
        );
    }
}

#[cfg(unix)]
#[test]
fn request_specification_manifest_binds_decl_and_is_source_order_independent() {
    use std::{fs, os::unix::fs::PermissionsExt};

    let project = tempfile::tempdir().unwrap();
    fs::create_dir_all(project.path().join("src")).unwrap();
    fs::write(project.path().join("src/lib.rs"), b"pub fn f() -> u64 { 0 }\n").unwrap();
    fs::write(project.path().join("Spec.lean"), b"-- spec\n").unwrap();
    fs::write(project.path().join("SpecHelper.lean"), b"-- helper\n").unwrap();
    fs::write(project.path().join("Proof.lean"), b"-- proof\n").unwrap();
    let sysroot = project.path().join("sysroot");
    fs::create_dir_all(&sysroot).unwrap();
    let fake_lean = project.path().join("lean");
    fs::write(&fake_lean, b"#!/bin/sh\nexit 1\n").unwrap();
    fs::set_permissions(&fake_lean, fs::Permissions::from_mode(0o755)).unwrap();
    let fake_capture = project.path().join("fake-capture");
    let script = "#!/bin/sh\n\
         out_dir=\"\"\n\
         while [ \"$#\" -gt 0 ]; do\n\
           if [ \"$1\" = \"--out-dir\" ]; then shift; out_dir=\"$1\"; fi\n\
           shift\n\
         done\n\
         mkdir -p \"$out_dir\"\n\
         cat > \"$out_dir/capture.json\" <<'JSON'\n\
         {\n\
           \"schema_version\": 5,\n\
           \"compiler\": {\"commit\": \"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\"},\n\
           \"configuration\": {\n\
             \"crate_root\": \"src/lib.rs\",\n\
             \"crate_name\": \"demo\",\n\
             \"crate_type\": \"lib\",\n\
             \"panic\": \"unwind\",\n\
             \"overflow_checks\": false,\n\
             \"target\": \"x86_64-unknown-linux-gnu\",\n\
             \"edition\": \"2024\",\n\
             \"cfg\": [],\n\
             \"env\": {}\n\
           },\n\
           \"source_files\": [],\n\
           \"census\": [],\n\
           \"selected\": [],\n\
           \"program\": {\"scope\": {\"kind\": \"selected_unit\", \"roots\": [\"f\"]}, \"bodies\": []}\n\
         }\n\
         JSON\n\
         printf -- '-- captured\\n' > \"$out_dir/Captured.lean\"\n\
         printf '{\"status\":\"captured\"}\\n'\n";
    fs::write(&fake_capture, script).unwrap();
    fs::set_permissions(&fake_capture, fs::Permissions::from_mode(0o755)).unwrap();

    let run_case = |tag: &str, spec_decl: &str, sources: serde_json::Value| -> String {
        let req_path = project.path().join(format!("req-{tag}.json"));
        let art_dir = project.path().join(format!("art-{tag}"));
        let req = serde_json::json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "src/lib.rs",
                "crate_name": "demo",
                "crate_type": "lib",
                "panic": "unwind",
                "overflow_checks": false,
                "target": "x86_64-unknown-linux-gnu",
                "edition": "2024",
                "cfg": [],
                "env": {},
                "source_files": ["src/lib.rs"]
            },
            "scope": { "kind": "selected_unit", "roots": ["f"] },
            "proof": {
                "source_root": ".",
                "sources": sources,
                "specification": spec_decl,
                "theorem": "Proof.verify"
            }
        });
        fs::write(&req_path, serde_json::to_vec(&req).unwrap()).unwrap();
        let output = command(Route::Direct, project.path())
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
                "--artifacts",
                art_dir.to_str().unwrap(),
                "--request",
                req_path.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert_result(&output, 2, "", "");
        let audit_req: serde_json::Value =
            serde_json::from_slice(&fs::read(art_dir.join("audit-request.json")).unwrap()).unwrap();
        audit_req["bindings"]["specificationManifestSha256"].as_str().unwrap().to_owned()
    };

    let order_ab = serde_json::json!([
        { "module": "Spec", "path": "Spec.lean", "role": "specification" },
        { "module": "Spec.Helper", "path": "SpecHelper.lean", "role": "specification" },
        { "module": "Proof", "path": "Proof.lean", "role": "proof" }
    ]);
    let order_ba = serde_json::json!([
        { "module": "Spec.Helper", "path": "SpecHelper.lean", "role": "specification" },
        { "module": "Spec", "path": "Spec.lean", "role": "specification" },
        { "module": "Proof", "path": "Proof.lean", "role": "proof" }
    ]);

    let single_spec = serde_json::json!([
        { "module": "Spec", "path": "Spec.lean", "role": "specification" },
        { "module": "Proof", "path": "Proof.lean", "role": "proof" }
    ]);
    let sha_single = run_case("single", "Spec.specs", single_spec);
    assert_eq!(
        sha_single,
        "546663c89af02b9e993aaef39b1ba77b29fb913d80b38c27b4da1d09a3fe1e78",
        "single-module verify digest must match golden cross-tool vector"
    );

    let sha_ab = run_case("ab", "Spec.specs", order_ab.clone());
    let sha_ba = run_case("ba", "Spec.specs", order_ba);
    let sha_trivial = run_case("trivial", "Spec.trivial", order_ab);
    let expected_ab = cargo_anneal::specification_manifest_sha256(
        "Spec.specs",
        &std::collections::BTreeMap::from([
            ("Spec".to_owned(), cargo_anneal::sha256_bytes(b"-- spec\n")),
            ("Spec.Helper".to_owned(), cargo_anneal::sha256_bytes(b"-- helper\n")),
        ]),
    )
    .unwrap();
    assert_eq!(sha_ab, expected_ab, "verify must match core::specification_manifest_sha256");
    assert_eq!(sha_ab, sha_ba, "reordering specification sources must preserve manifest digest");
    assert_ne!(
        sha_ab, sha_trivial,
        "changing target specification declaration must change manifest digest"
    );
}
