// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Anti-regression end-to-end stability tests for the untrusted
//! `Anneal.MirWp.*` proof API across Profile v1 and Profile v2.
//!
//! Verifies realistic crates built through `Anneal.MirWp.*` and
//! `Anneal.MirWp.V2ReturnMem`, enforcing that fixture `Proof.lean` modules
//! avoid `import Trusted.*` / `import Captured`, direct step/terminator and
//! return-memory dispatch helpers (`evalStatementV2`, `resolvePlaceDestV2`,
//! `evalTerminatorV2`, `evalCallTerminator`, `extractCallerMemory`, unshielded
//! `extractReturnMemoryV2`, `sysrootNumBody`, `.isExternal`), and direct `Val`
//! match arms for `boxPtr`/`optionVal`/`scalar`/`adtVal`.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::OnceLock,
};

use anneal_testkit::{
    SharedOleanCache, ToolchainEnv, ToolchainMode, VerifyReceipt, assert_rejected,
    assert_verified_untainted,
};
use serde_json::{Value, json};
use tempfile::TempDir;

const V1_SYSROOT_LIB: &str = include_str!("fixtures/mir_wp_stability_api/v1_sysroot/lib.rs");
const V1_SYSROOT_SPEC: &str = include_str!("fixtures/mir_wp_stability_api/v1_sysroot/Spec.lean");
const V1_SYSROOT_PROOF: &str = include_str!("fixtures/mir_wp_stability_api/v1_sysroot/Proof.lean");

const V2_VALUES_LIB: &str = include_str!("fixtures/mir_wp_stability_api/v2_values/lib.rs");
const V2_VALUES_SPEC: &str = include_str!("fixtures/mir_wp_stability_api/v2_values/Spec.lean");
const V2_VALUES_PROOF: &str = include_str!("fixtures/mir_wp_stability_api/v2_values/Proof.lean");

const V2_CALLS_LIB: &str = include_str!("fixtures/mir_wp_stability_api/v2_calls/lib.rs");
const V2_CALLS_SPEC: &str = include_str!("fixtures/mir_wp_stability_api/v2_calls/Spec.lean");
const V2_CALLS_PROOF: &str = include_str!("fixtures/mir_wp_stability_api/v2_calls/Proof.lean");

fn tools() -> &'static ToolchainEnv {
    static TOOLS: OnceLock<ToolchainEnv> = OnceLock::new();
    TOOLS.get_or_init(|| {
        ToolchainEnv::resolve(ToolchainMode::WorkspaceBuild {
            cli_bin: Some(PathBuf::from(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"))),
            capture_bin: None,
            auditor_bin: None,
        })
        .expect("resolve mir_wp_stability_api toolchain coordinates")
    })
}

fn shared_cache() -> &'static SharedOleanCache {
    static CACHE: OnceLock<SharedOleanCache> = OnceLock::new();
    CACHE.get_or_init(|| {
        SharedOleanCache::shared().expect("initialize persistent shared OleanCache")
    })
}

struct VerifyOutcome {
    name: String,
    receipt: VerifyReceipt,
    output: Output,
}

impl VerifyOutcome {
    fn expect_crate_verified(&self) {
        assert_eq!(
            self.output.status.code(),
            Some(0),
            "{} failed unexpectedly:\nstdout:\n{}\nstderr:\n{}",
            self.name,
            String::from_utf8_lossy(&self.output.stdout),
            String::from_utf8_lossy(&self.output.stderr)
        );
        let verified = assert_verified_untainted(&self.receipt).unwrap_or_else(|error| {
            panic!(
                "{}: {error}\nstdout:\n{}",
                self.name,
                String::from_utf8_lossy(&self.output.stdout)
            )
        });
        assert_eq!(verified.status, "crate_verified", "{}: {:?}", self.name, verified);
        assert_eq!(verified.audit["exactType"], true, "{}: {}", self.name, verified.audit);
        assert_eq!(verified.audit["replay"], true, "{}: {}", self.name, verified.audit);
        assert!(verified.spec_warnings.is_empty(), "{}: {:?}", self.name, verified.spec_warnings);
        let axioms = verified.audit["axioms"]
            .as_array()
            .unwrap_or_else(|| panic!("{}: missing audit.axioms: {}", self.name, verified.audit));
        for ax in axioms {
            assert!(
                matches!(ax.as_str(), Some("propext" | "Quot.sound")),
                "{}: unexpected axiom {ax} in {}",
                self.name,
                verified.audit
            );
        }
    }

    fn expect_proof_failed(&self) {
        assert_eq!(
            self.output.status.code(),
            Some(1),
            "{} must fail closed:\nstdout:\n{}\nstderr:\n{}",
            self.name,
            String::from_utf8_lossy(&self.output.stdout),
            String::from_utf8_lossy(&self.output.stderr)
        );
        assert_rejected(&self.receipt, "proof_failed", Some("audit"), "").unwrap_or_else(|error| {
            panic!(
                "{}: {error}\nstdout:\n{}",
                self.name,
                String::from_utf8_lossy(&self.output.stdout)
            )
        });
    }
}

fn stage_crate_case(
    crate_name: &str,
    lib_src: &str,
    spec_src: &str,
    proof_src: &str,
    panic_strategy: Option<&str>,
) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), lib_src).unwrap();
    fs::write(lean_dir.join("Spec.lean"), spec_src).unwrap();
    fs::write(lean_dir.join("Proof.lean"), proof_src).unwrap();

    let mut compilation = json!({
        "source_root": rust_dir.to_str().unwrap(),
        "crate_root": "lib.rs",
        "crate_name": crate_name,
        "edition": "2021",
        "target": "x86_64-unknown-linux-gnu",
        "cfg": [],
        "source_files": ["lib.rs"],
    });
    if let Some(strategy) = panic_strategy {
        compilation["panic"] = json!(strategy);
    }

    let request = json!({
        "schema_version": 1,
        "compilation": compilation,
        "scope": {"kind": "crate"},
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });
    (dir, request)
}

fn run_request(dir: &Path, name: &str, request: &Value) -> VerifyOutcome {
    let tools = tools();
    let cache = shared_cache();
    let cli = tools.cli.as_deref().expect("resolved cargo-anneal binary");
    let capture = tools
        .capture
        .as_deref()
        .expect("resolved anneal-rustc-capture binary; build it before running this test");

    let req_path = dir.join(format!("{name}.json"));
    fs::write(&req_path, serde_json::to_vec_pretty(request).unwrap()).unwrap();
    let artifacts = dir.join(format!("artifacts-{name}"));
    let output = Command::new(cli)
        .current_dir(dir)
        .env("HOME", cache.home_dir())
        .env("XDG_CACHE_HOME", cache.xdg_cache_home())
        .args(["verify", "--format", "json"])
        .arg("--capture")
        .arg(capture)
        .arg("--lean")
        .arg(&tools.lean)
        .arg("--sysroot")
        .arg(&tools.sysroot)
        .arg("--request")
        .arg(&req_path)
        .arg("--artifacts")
        .arg(&artifacts)
        .output()
        .unwrap_or_else(|e| panic!("failed to run {name}: {e}"));
    let receipt = VerifyReceipt::from_json_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "{name} did not emit valid Schema v3 JSON receipt: {e}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    VerifyOutcome { name: name.to_owned(), receipt, output }
}

/// Ensures every `Proof.lean` fixture imports `Anneal.MirWp.*` (never
/// `Trusted.*` or `Captured`) and stays off the guarded step, terminator,
/// return-memory, sysroot-body, and `Val`-branch tokens.
#[test]
fn proof_fixtures_stay_on_public_mir_wp_api() {
    let forbidden_tokens = [
        "import Trusted.",
        "import Captured",
        "sysrootNumBody",
        ".isExternal",
        "evalCallTerminator",
        "extractCallerMemory",
        "evalStatementV2",
        "resolvePlaceDestV2",
        "evalTerminatorV2",
        "| .boxPtr",
        "| boxPtr",
        "| .optionVal",
        "| optionVal",
        "| .scalar",
        "| scalar",
        "| .adtVal",
        "| adtVal",
    ];
    for (name, src) in [
        ("v1_sysroot/Proof.lean", V1_SYSROOT_PROOF),
        ("v2_values/Proof.lean", V2_VALUES_PROOF),
        ("v2_calls/Proof.lean", V2_CALLS_PROOF),
    ] {
        assert!(src.contains("import Anneal.MirWp"), "{name} must import Anneal.MirWp.*");
        for token in forbidden_tokens {
            assert!(!src.contains(token), "{name} must stay shielded from `{token}`");
        }
        // Only shielded `extractReturnMemoryV2_{entry_eq,append}` lemmas are
        // allowed; direct calls to `Trusted.MirSemantics.extractReturnMemoryV2`
        // would couple proofs to return-memory internals.
        let mut rest = src;
        while let Some(pos) = rest.find("extractReturnMemoryV2") {
            let after = &rest[pos + "extractReturnMemoryV2".len()..];
            assert!(
                after.starts_with("_entry_eq") || after.starts_with("_append"),
                "{name} contains unshielded `extractReturnMemoryV2` reference: {:?}",
                &rest[pos..rest.len().min(pos + 40)]
            );
            rest = after;
        }
    }
}

/// Verifies Profile v1 `core::num` wrapping addition through
/// `stepV1_sysrootNum_exec_ok`, `stepV1_sysrootNum_ok`, and
/// `stepV1_sysrootNum_reaches` without naming `sysrootNumBody` or
/// `.isExternal`.
#[test]
fn verifies_mir_wp_stability_api_v1_sysroot() {
    let (dir, request) = stage_crate_case(
        "v1_sysroot_demo",
        V1_SYSROOT_LIB,
        V1_SYSROOT_SPEC,
        V1_SYSROOT_PROOF,
        None,
    );
    let ok = run_request(dir.path(), "v1-sysroot-ok", &request);
    ok.expect_crate_verified();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-v1-sysroot-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 1, "{capture_json}");
}

/// Verifies Profile v2 scalar/reference/Option/ADT/Vec/Box/slice/raw-pointer
/// values using width-parametric `checkValV2_*_iff` and step shields.
#[test]
fn verifies_mir_wp_stability_api_v2_values() {
    let (dir, request) =
        stage_crate_case("v2_values_demo", V2_VALUES_LIB, V2_VALUES_SPEC, V2_VALUES_PROOF, None);
    let ok = run_request(dir.path(), "v2-values-ok", &request);
    ok.expect_crate_verified();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-v2-values-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
}

/// Verifies Profile v2 direct `.call`, `.callNe`, `.callVia (.refPartialEq)`,
/// `.callVia (.boxClone)`, and `.coreCall .panicAbort` through `V2StepShield`.
#[test]
fn verifies_mir_wp_stability_api_v2_calls() {
    let (dir, request) = stage_crate_case(
        "v2_calls_demo",
        V2_CALLS_LIB,
        V2_CALLS_SPEC,
        V2_CALLS_PROOF,
        Some("abort"),
    );
    let ok = run_request(dir.path(), "v2-calls-ok", &request);
    ok.expect_crate_verified();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-v2-calls-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    assert_eq!(capture_json["program"]["panic"], "abort", "{capture_json}");
}

/// A falsified Profile v1 sysroot specification must fail closed in `audit`
/// (`proof_failed`).
#[test]
fn rejects_falsified_v1_sysroot_spec() {
    let bad_v1 = V1_SYSROOT_SPEC
        .replace("decodeScalar ⟨.i8, false, b₂⟩))⟩", "decodeScalar ⟨.i8, false, b₂⟩ + 1))⟩");
    assert_ne!(bad_v1, V1_SYSROOT_SPEC);
    let (d1, r1) =
        stage_crate_case("v1_sysroot_demo", V1_SYSROOT_LIB, &bad_v1, V1_SYSROOT_PROOF, None);
    run_request(d1.path(), "v1-sysroot-falsified", &r1).expect_proof_failed();
}

/// A falsified Profile v2 value-eliminator specification must fail closed in
/// `audit` (`proof_failed`).
#[test]
fn rejects_falsified_v2_values_spec() {
    let bad_v2_values =
        V2_VALUES_SPEC.replace("BitVec.ofNat 128 len.toNat", "BitVec.ofNat 128 (len.toNat + 1)");
    assert_ne!(bad_v2_values, V2_VALUES_SPEC);
    let (d2, r2) =
        stage_crate_case("v2_values_demo", V2_VALUES_LIB, &bad_v2_values, V2_VALUES_PROOF, None);
    run_request(d2.path(), "v2-values-falsified", &r2).expect_proof_failed();
}

/// A falsified Profile v2 call-shield specification must fail closed in
/// `audit` (`proof_failed`).
#[test]
fn rejects_falsified_v2_calls_spec() {
    let bad_v2_calls = V2_CALLS_SPEC.replace(
        "r.bits.toNat = a.bits.toNat + b.bits.toNat",
        "r.bits.toNat = a.bits.toNat + b.bits.toNat + 1",
    );
    assert_ne!(bad_v2_calls, V2_CALLS_SPEC);
    let (d3, r3) = stage_crate_case(
        "v2_calls_demo",
        V2_CALLS_LIB,
        &bad_v2_calls,
        V2_CALLS_PROOF,
        Some("abort"),
    );
    run_request(d3.path(), "v2-calls-falsified", &r3).expect_proof_failed();
}
