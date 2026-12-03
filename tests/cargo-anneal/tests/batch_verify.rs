// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end regressions for `cargo anneal verify --batch` and
//! `--timing-sidecar-out`:
//!
//! 1. Batch-vs-single receipt equality on `assets/scalar` ×2 with a failing
//!    unit in the middle (failure isolation), unchanged closed receipt keys,
//!    and timing-sidecar proof of `OnceLock` cache amortization
//!    (`sysroot_consts` and `init_primitives` cache hits + reduced subprocess
//!    count).
//! 2. Same-name module isolation (`Proof` with different definitions across
//!    units in one batch) and the (d)-analog isolation canary (unit B's `Proof`
//!    imports a helper that only unit A defines -> B rejects identically to
//!    isolated while A accepts).
//! 3. (e)-analog batch isolation: 1 bad unit among 20 -> exactly 1 rejection
//!    and 19 receipts identical to isolated runs.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::OnceLock,
};

use anneal_testkit::{SharedOleanCache, ToolchainEnv, ToolchainMode};
use serde_json::{Value, json};
use tempfile::TempDir;

const SCALAR_LIB: &str = include_str!("../../../trusted/cargo-anneal/assets/scalar/lib.rs");
const SCALAR_SPEC: &str = include_str!("../../../trusted/cargo-anneal/assets/scalar/Spec.lean");
const SCALAR_PROOF: &str = include_str!("../../../trusted/cargo-anneal/assets/scalar/Proof.lean");
const SCALAR_REQUEST: &str =
    include_str!("../../../trusted/cargo-anneal/assets/scalar/request.json");

fn tools() -> &'static ToolchainEnv {
    static TOOLS: OnceLock<ToolchainEnv> = OnceLock::new();
    TOOLS.get_or_init(|| {
        ToolchainEnv::resolve(ToolchainMode::WorkspaceBuild {
            cli_bin: Some(PathBuf::from(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"))),
            capture_bin: None,
            auditor_bin: None,
        })
        .expect("resolve batch_verify toolchain coordinates")
    })
}

fn shared_cache() -> &'static SharedOleanCache {
    static CACHE: OnceLock<SharedOleanCache> = OnceLock::new();
    CACHE.get_or_init(|| {
        SharedOleanCache::shared().expect("initialize persistent shared OleanCache")
    })
}

fn is_volatile_key(key: &str, path: &[&str]) -> bool {
    // Strip only currently emitted volatile fields at receipt root and direct
    // `audit` children so user-named Lean modules in data-keyed maps such as
    // `audit.moduleIdentities` (e.g. `Proof.Helper_ms`) and any newly added
    // receipt fields are never silently dropped.
    match path {
        [] => matches!(key, "artifacts" | "timing_ms" | "timingMs" | "elapsed_ms"),
        ["audit"] => matches!(key, "timing_ms" | "timingMs" | "elapsed_ms"),
        _ => false,
    }
}

fn normalize_at<'a>(val: &'a Value, path: &mut Vec<&'a str>) -> Value {
    match val {
        Value::Object(map) => {
            let mut out = serde_json::Map::new();
            for (k, v) in map {
                if !is_volatile_key(k, path) {
                    path.push(k);
                    let child = normalize_at(v, path);
                    path.pop();
                    out.insert(k.clone(), child);
                }
            }
            Value::Object(out)
        }
        Value::Array(items) => {
            path.push("[]");
            let out = Value::Array(items.iter().map(|i| normalize_at(i, path)).collect());
            path.pop();
            out
        }
        other => other.clone(),
    }
}

fn normalize_receipt(val: &Value) -> Value {
    let mut path = Vec::new();
    normalize_at(val, &mut path)
}

fn stage_scalar_unit(dir: &Path, proof_override: Option<&str>) -> PathBuf {
    fs::create_dir_all(dir).unwrap();
    fs::write(dir.join("lib.rs"), SCALAR_LIB).unwrap();
    fs::write(dir.join("Spec.lean"), SCALAR_SPEC).unwrap();
    fs::write(dir.join("Proof.lean"), proof_override.unwrap_or(SCALAR_PROOF)).unwrap();
    let req_path = dir.join("request.json");
    fs::write(&req_path, SCALAR_REQUEST).unwrap();
    req_path
}

fn run_single(
    req_path: &Path,
    receipt_out: &Path,
    sidecar_out: Option<&Path>,
) -> (i32, Value, Option<Value>) {
    let tools = tools();
    let cache = shared_cache();
    let cli = tools.cli.as_deref().expect("resolved cargo-anneal binary");
    let capture = tools
        .capture
        .as_deref()
        .expect("resolved anneal-rustc-capture binary; set ANNEAL_CAPTURE or build workspace");
    let mut cmd = Command::new(cli);
    cmd.current_dir(req_path.parent().unwrap())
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
        .arg(req_path)
        .arg("--receipt-out")
        .arg(receipt_out);
    if let Some(so) = sidecar_out {
        cmd.arg("--timing-sidecar-out").arg(so);
    }
    let output = cmd.output().expect("spawn single verify");
    let code = output.status.code().unwrap_or(-1);
    let stdout_val: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "single verify invalid JSON (exit {code}): {e}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let file_val: Value =
        serde_json::from_slice(&fs::read(receipt_out).expect("read receipt_out")).unwrap();
    assert_eq!(stdout_val, file_val, "stdout receipt must match --receipt-out file");
    let sidecar = sidecar_out
        .map(|p| serde_json::from_slice(&fs::read(p).expect("read timing sidecar")).unwrap());
    (code, file_val, sidecar)
}

fn run_batch(manifest_path: &Path, jobs: usize) -> (i32, Value) {
    let tools = tools();
    let cache = shared_cache();
    let cli = tools.cli.as_deref().expect("resolved cargo-anneal binary");
    let capture = tools
        .capture
        .as_deref()
        .expect("resolved anneal-rustc-capture binary; set ANNEAL_CAPTURE or build workspace");
    let output = Command::new(cli)
        .current_dir(manifest_path.parent().unwrap())
        .env("HOME", cache.home_dir())
        .env("XDG_CACHE_HOME", cache.xdg_cache_home())
        .args(["verify", "--format", "json", "--batch"])
        .arg(manifest_path)
        .args(["--batch-jobs", &jobs.to_string()])
        .arg("--capture")
        .arg(capture)
        .arg("--lean")
        .arg(&tools.lean)
        .arg("--sysroot")
        .arg(&tools.sysroot)
        .output()
        .expect("spawn batch verify");
    let code = output.status.code().unwrap_or(-1);
    let summary: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "batch verify invalid JSON (exit {code}): {e}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (code, summary)
}

#[test]
fn batch_vs_single_receipt_equality_failure_isolation_and_sidecar_telemetry() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();

    let broken_proof = "module\nprelude\npublic import Expected\n\
                        namespace Proof\npublic theorem verify : Expected.claim := by trivial\nend Proof\n";
    let req_a = stage_scalar_unit(&root.join("unit_a"), None);
    let req_bad = stage_scalar_unit(&root.join("unit_bad"), Some(broken_proof));
    let req_b = stage_scalar_unit(&root.join("unit_b"), None);

    // Isolated baseline runs.
    let (code_a_iso, rec_a_iso, sidecar_a_iso) =
        run_single(&req_a, &root.join("iso_a.receipt.json"), Some(&root.join("iso_a.timing.json")));
    assert_eq!(code_a_iso, 0, "isolated scalar_a must pass: {rec_a_iso}");
    let sidecar_a_iso = sidecar_a_iso.unwrap();
    assert_eq!(sidecar_a_iso["schema_version"], json!(1));
    assert!(
        sidecar_a_iso["subprocess_count"].as_u64().unwrap_or(0) >= 6,
        "isolated sidecar must count subprocesses: {sidecar_a_iso}"
    );
    assert!(
        rec_a_iso.get("subprocess_count").is_none() && rec_a_iso.get("phases_ms").is_none(),
        "timing sidecar fields must stay outside Receipt Schema v3: {rec_a_iso}"
    );

    let (code_bad_iso, rec_bad_iso, _) =
        run_single(&req_bad, &root.join("iso_bad.receipt.json"), None);
    assert_eq!(code_bad_iso, 1, "isolated bad unit must reject: {rec_bad_iso}");
    assert_eq!(rec_bad_iso["status"], json!("proof_failed"));

    // Batch run with scalar_a, failing unit_bad in the middle, and scalar_b.
    let ro_a = root.join("batch_a.receipt.json");
    let ro_bad = root.join("batch_bad.receipt.json");
    let ro_b = root.join("batch_b.receipt.json");
    let so_a = root.join("batch_a.timing.json");
    let so_bad = root.join("batch_bad.timing.json");
    let so_b = root.join("batch_b.timing.json");
    let manifest_path = root.join("batch.json");
    fs::write(
        &manifest_path,
        serde_json::to_vec_pretty(&json!({
            "schema_version": 1,
            "units": [
                { "id": "unit_a", "request": req_a, "receipt_out": ro_a, "timing_sidecar_out": so_a },
                { "id": "unit_bad", "request": req_bad, "receipt_out": ro_bad, "timing_sidecar_out": so_bad },
                { "id": "unit_b", "request": req_b, "receipt_out": ro_b, "timing_sidecar_out": so_b },
            ]
        }))
        .unwrap(),
    )
    .unwrap();

    let (batch_code, summary) = run_batch(&manifest_path, 1);
    assert_eq!(batch_code, 1, "batch with 1 proof_failed unit must exit 1: {summary}");
    assert_eq!(summary["passed_count"], json!(2));
    assert_eq!(summary["failed_count"], json!(1));
    let units = summary["units"].as_array().unwrap();
    assert_eq!(units.len(), 3);

    // unit_a and unit_b passed with receipts identical to isolated run, and
    // each unit's on-disk receipt_out matches its embedded summary receipt.
    let batch_rec_a: Value = serde_json::from_slice(&fs::read(&ro_a).unwrap()).unwrap();
    let batch_rec_bad: Value = serde_json::from_slice(&fs::read(&ro_bad).unwrap()).unwrap();
    let batch_rec_b: Value = serde_json::from_slice(&fs::read(&ro_b).unwrap()).unwrap();
    assert_eq!(
        units[0]["receipt"], batch_rec_a,
        "batch summary receipt must match receipt_out for unit_a"
    );
    assert_eq!(
        units[1]["receipt"], batch_rec_bad,
        "batch summary receipt must match receipt_out for unit_bad"
    );
    assert_eq!(
        units[2]["receipt"], batch_rec_b,
        "batch summary receipt must match receipt_out for unit_b"
    );
    assert_eq!(units[0]["exit_code"], json!(0));
    assert_eq!(units[1]["exit_code"], json!(1));
    assert_eq!(units[2]["exit_code"], json!(0));
    assert_eq!(normalize_receipt(&batch_rec_a), normalize_receipt(&rec_a_iso));
    assert_eq!(normalize_receipt(&batch_rec_b), normalize_receipt(&rec_a_iso));
    assert_eq!(batch_rec_bad["status"], rec_bad_iso["status"]);
    assert_eq!(batch_rec_bad["phase"], rec_bad_iso["phase"]);

    // Sidecars prove OnceLock cache amortization: unit_b gets both
    // sysroot_consts and init_primitives cache hits and spawns fewer processes
    // than unit_a. Also confirm failing-phase timing (`elaborate_ms`) is
    // recorded on the `proof_failed` sidecar (`unit_bad`).
    let sc_a: Value = serde_json::from_slice(&fs::read(&so_a).unwrap()).unwrap();
    let sc_bad: Value = serde_json::from_slice(&fs::read(&so_bad).unwrap()).unwrap();
    let sc_b: Value = serde_json::from_slice(&fs::read(&so_b).unwrap()).unwrap();
    assert_eq!(sc_bad["status"], json!("proof_failed"), "{sc_bad}");
    assert!(
        sc_bad["phases_ms"]["elaborate"].as_u64().unwrap_or(0) > 0,
        "failing elaboration phase must still report nonzero elaborate ms: {sc_bad}"
    );
    assert_eq!(sc_a["cache_hits"]["sysroot_consts"], json!(false), "{sc_a}");
    assert_eq!(sc_a["cache_hits"]["init_primitives"], json!(false), "{sc_a}");
    assert_eq!(sc_b["cache_hits"]["sysroot_consts"], json!(true), "{sc_b}");
    assert_eq!(sc_b["cache_hits"]["init_primitives"], json!(true), "{sc_b}");
    let procs_a = sc_a["subprocess_count"].as_u64().unwrap();
    let procs_b = sc_b["subprocess_count"].as_u64().unwrap();
    assert!(
        procs_b + 2 <= procs_a,
        "cached batch unit should avoid at least 2 subprocesses (sysroot-consts + 5-init): a={procs_a}, b={procs_b}"
    );
}

#[test]
fn batch_same_name_module_isolation_and_d_analog() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();

    // Unit A defines `Helper` and imports it from `Proof`.
    let dir_a = root.join("unit_a_helper");
    fs::create_dir_all(&dir_a).unwrap();
    fs::write(dir_a.join("lib.rs"), SCALAR_LIB).unwrap();
    fs::write(dir_a.join("Spec.lean"), SCALAR_SPEC).unwrap();
    fs::write(
        dir_a.join("Helper.lean"),
        "module\nprelude\npublic import Trusted.MirSemantics\n@[expose] public section\nnamespace Helper\ndef witness : Prop := True\nend Helper\nend\n",
    )
    .unwrap();
    let proof_with_helper = SCALAR_PROOF.replace(
        "import Anneal.MirWp",
        "import Anneal.MirWp\nimport Helper\nprivate theorem usesHelper : Helper.witness := trivial",
    );
    fs::write(dir_a.join("Proof.lean"), &proof_with_helper).unwrap();
    let req_a = dir_a.join("request.json");
    fs::write(
        &req_a,
        serde_json::to_vec_pretty(&json!({
            "schema_version": 1,
            "compilation": {
                "source_root": ".",
                "crate_root": "lib.rs",
                "crate_name": "scalar",
                "source_files": ["lib.rs"]
            },
            "scope": { "kind": "selected_unit", "roots": ["zero"] },
            "proof": {
                "source_root": ".",
                "sources": [
                    { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                    { "module": "Helper", "path": "Helper.lean", "role": "proof" },
                    { "module": "Proof", "path": "Proof.lean", "role": "proof" }
                ]
            }
        }))
        .unwrap(),
    )
    .unwrap();

    // Unit B ((d)-analog): same module name `Proof`, tries to import `Helper`
    // which ONLY Unit A has. Must reject identically to isolated.
    let req_b = stage_scalar_unit(&root.join("unit_b_d_analog"), Some(&proof_with_helper));

    // Unit C: same module name `Proof`, different valid definition from Unit A.
    let proof_c = format!(
        "{SCALAR_PROOF}\nnamespace Proof\nprivate theorem distinctDef : True := trivial\nend Proof\n"
    );
    let req_c = stage_scalar_unit(&root.join("unit_c_distinct"), Some(&proof_c));

    // Isolated references.
    let (iso_a_code, iso_a_rec, _) = run_single(&req_a, &root.join("iso_a.json"), None);
    let (iso_b_code, iso_b_rec, _) = run_single(&req_b, &root.join("iso_b.json"), None);
    let (iso_c_code, iso_c_rec, _) = run_single(&req_c, &root.join("iso_c.json"), None);
    assert_eq!(iso_a_code, 0, "isolated unit_a must pass: {iso_a_rec}");
    assert_eq!(iso_b_code, 1, "isolated unit_b ((d)-analog) must reject: {iso_b_rec}");
    assert_eq!(iso_c_code, 0, "isolated unit_c must pass: {iso_c_rec}");

    // Batch run with all three sharing module name `Proof`.
    let manifest_path = root.join("batch_iso.json");
    let ro_a = root.join("batch_a.json");
    let ro_b = root.join("batch_b.json");
    let ro_c = root.join("batch_c.json");
    fs::write(
        &manifest_path,
        serde_json::to_vec_pretty(&json!({
            "schema_version": 1,
            "units": [
                { "id": "unit_a", "request": req_a, "receipt_out": ro_a },
                { "id": "unit_b", "request": req_b, "receipt_out": ro_b },
                { "id": "unit_c", "request": req_c, "receipt_out": ro_c },
            ]
        }))
        .unwrap(),
    )
    .unwrap();
    // Run sequentially (`--batch-jobs 1`) so `unit_a` deterministically
    // compiles `Helper.olean` before the `(d)`-analog canary `unit_b` runs,
    // verifying `unit_b` cannot observe `unit_a`'s module artifacts.
    let (batch_code, summary) = run_batch(&manifest_path, 1);
    assert_eq!(batch_code, 1, "batch must exit 1 due to unit_b: {summary}");
    let units = summary["units"].as_array().unwrap();
    assert_eq!(units[0]["exit_code"], json!(0));
    assert_eq!(units[1]["exit_code"], json!(1));
    assert_eq!(units[2]["exit_code"], json!(0));

    let b_rec_a: Value = serde_json::from_slice(&fs::read(&ro_a).unwrap()).unwrap();
    let b_rec_b: Value = serde_json::from_slice(&fs::read(&ro_b).unwrap()).unwrap();
    let b_rec_c: Value = serde_json::from_slice(&fs::read(&ro_c).unwrap()).unwrap();
    assert_eq!(normalize_receipt(&b_rec_a), normalize_receipt(&iso_a_rec));
    assert_eq!(b_rec_b["status"], iso_b_rec["status"]);
    assert_eq!(b_rec_b["phase"], iso_b_rec["phase"]);
    assert_eq!(normalize_receipt(&b_rec_c), normalize_receipt(&iso_c_rec));
    assert_ne!(
        normalize_receipt(&b_rec_a)["audit"]["sources"],
        normalize_receipt(&b_rec_c)["audit"]["sources"],
        "same-name Proof modules from distinct units must remain isolated"
    );
}

#[test]
fn batch_e_analog_one_bad_unit_among_twenty() {
    let tmp = TempDir::new().unwrap();
    let root = tmp.path();

    let broken_proof = "module\nprelude\npublic import Expected\n\
                        namespace Proof\npublic theorem verify : Expected.claim := by trivial\nend Proof\n";
    let iso_req = stage_scalar_unit(&root.join("iso_ref"), None);
    let (iso_code, iso_rec, _) = run_single(&iso_req, &root.join("iso_ref.json"), None);
    assert_eq!(iso_code, 0, "isolated scalar reference must pass: {iso_rec}");
    let iso_norm = normalize_receipt(&iso_rec);

    let bad_index = 10usize;
    let mut manifest_units = Vec::with_capacity(20);
    let mut receipt_paths = Vec::with_capacity(20);
    for i in 0..20usize {
        let id = format!("unit_{i:02}");
        let req = stage_scalar_unit(
            &root.join(&id),
            if i == bad_index { Some(broken_proof) } else { None },
        );
        let ro = root.join(format!("{id}.receipt.json"));
        let so = root.join(format!("{id}.timing.json"));
        manifest_units.push(json!({
            "id": id,
            "request": req,
            "receipt_out": ro,
            "timing_sidecar_out": so,
        }));
        receipt_paths.push(ro);
    }
    let manifest_path = root.join("batch_20.json");
    fs::write(
        &manifest_path,
        serde_json::to_vec_pretty(&json!({
            "schema_version": 1,
            "units": manifest_units,
        }))
        .unwrap(),
    )
    .unwrap();

    let (batch_code, summary) = run_batch(&manifest_path, 4);
    assert_eq!(batch_code, 1, "20-unit batch with 1 bad unit must exit 1: {summary}");
    assert_eq!(summary["unit_count"], json!(20));
    assert_eq!(summary["passed_count"], json!(19));
    assert_eq!(summary["failed_count"], json!(1));
    let units = summary["units"].as_array().unwrap();
    for (i, u) in units.iter().enumerate() {
        let rec: Value = serde_json::from_slice(&fs::read(&receipt_paths[i]).unwrap()).unwrap();
        if i == bad_index {
            assert_eq!(u["exit_code"], json!(1), "unit {i} must fail");
            assert_eq!(rec["status"], json!("proof_failed"));
        } else {
            assert_eq!(u["exit_code"], json!(0), "unit {i} must pass: {rec}");
            assert_eq!(normalize_receipt(&rec), iso_norm, "unit {i} receipt mismatch");
        }
    }
}

#[test]
fn failing_decide_fallback_runs_toolchain_and_preflight_once() {
    let tmp = TempDir::new().unwrap();
    let broken_proof =
        format!("{SCALAR_PROOF}\ntheorem Proof.broken_decide : (1 = 2) := by decide +kernel\n");
    let req_path = stage_scalar_unit(&tmp.path().join("bad_decide"), Some(&broken_proof));
    let receipt_out = tmp.path().join("receipt.json");
    let sidecar_out = tmp.path().join("sidecar.json");

    let tools = tools();
    let cache = shared_cache();
    let cli = tools.cli.as_deref().expect("resolved cargo-anneal binary");
    let capture = tools.capture.as_deref().expect("resolved anneal-rustc-capture binary");

    let out = Command::new(cli)
        .current_dir(req_path.parent().unwrap())
        .env("HOME", cache.home_dir())
        .env("XDG_CACHE_HOME", cache.xdg_cache_home())
        .arg("--verbose")
        .arg("verify")
        .arg("--capture")
        .arg(capture)
        .arg("--sysroot")
        .arg(&tools.sysroot)
        .arg("--lean")
        .arg(&tools.lean)
        .arg("--request")
        .arg(&req_path)
        .arg("--receipt-out")
        .arg(&receipt_out)
        .arg("--timing-sidecar-out")
        .arg(&sidecar_out)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stdout.contains("proof_failed"), "{stdout}");
    assert!(stdout.contains("decide") || stdout.contains("1 = 2"), "{stdout}");
    assert_eq!(
        stderr.matches("[3/6] Admitting Lean toolchain and locks").count(),
        1,
        "toolchain admission must run exactly once on fallback:\n{stderr}"
    );
    assert_eq!(
        stderr.matches("[4/6] Checking specification preflight").count(),
        1,
        "spec preflight must run exactly once on fallback:\n{stderr}"
    );
    assert_eq!(
        stderr.matches("[5/6] Elaborating Lean modules").count(),
        1,
        "attempt 1 must finish [5/6] and enter [6/6] before fallback:\n{stderr}"
    );
    assert_eq!(
        stderr.matches("[6/6] Auditing kernel replay").count(),
        0,
        "failed [6/6] before fallback must not print `... ok`:\n{stderr}"
    );
    let sidecar: Value = serde_json::from_slice(&fs::read(&sidecar_out).unwrap()).unwrap();
    assert_eq!(sidecar["status"], json!("proof_failed"));
    assert!(
        sidecar["subprocess_count"].as_u64().unwrap_or(0) >= 6,
        "expected combined subprocess count in sidecar: {sidecar}"
    );
}
