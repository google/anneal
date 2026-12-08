// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end `cargo anneal verify` + `inspect` + output rendering tests for
//! Phase 1 non-unwinding `extern "C"` exports under real `panic=unwind`.

use std::{ffi::OsStr, fs, process::Command};

use cargo_anneal::{
    core::foreign_entry::{FOREIGN_ENTRY_RECEIPT_ASSUMPTION, REQUIRED_AMBIENT_CLAUSE_IDS},
    output::{CardRenderOptions, render_success_card},
};
use serde_json::{Value, json};

use crate::helpers::{
    ALLOW_CANDIDATE_CARTRIDGES, expect_failed, expect_verified, lean_source, new_workspace,
    run_verify_inv, run_verify_strs, sha256_hex, verify_invocation, workspace_tools,
    write_json_file,
};

const OVERFLOW_STEP_LEMMAS: &str = include_str!("../fixtures/profile_v2_overflow/StepLemmas.lean");
const OVERFLOW_GUARDED_PROOF: &str =
    include_str!("../fixtures/profile_v2_overflow/GuardedProof.lean");

fn run_strict_inspect(receipt_path: &std::path::Path) -> Value {
    let cli = workspace_tools().cli.as_deref().expect("workspace cli binary");
    let out = Command::new(cli)
        .args([
            OsStr::new("inspect"),
            OsStr::new(ALLOW_CANDIDATE_CARTRIDGES),
            receipt_path.as_os_str(),
            OsStr::new("--unknown-fields"),
            OsStr::new("deny"),
            OsStr::new("--format"),
            OsStr::new("json"),
        ])
        .output()
        .expect("run cargo-anneal inspect");
    assert!(
        out.status.success(),
        "strict inspect failed: stdout={}, stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse inspect JSON")
}

#[test]
fn scalar_extern_c_export_verifies_under_unwind_with_foreign_entry_contract() {
    let staged = new_workspace("anneal-ffi-export-scalar-").stage().unwrap();
    let work = staged.work_dir();
    let rust_dir = work.join("rust");
    let lean_dir = work.join("lean");
    let art_dir = work.join("artifacts");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    // Scalar `extern "C"` export with a guarded overflow-checked addition
    // verified directly under `--panic=unwind` and `--overflow-checks`:
    // rustc emits `Assert(..., UnwindAction.terminate)` and
    // `Body.abi := .c false`.
    fs::write(
        rust_dir.join("lib.rs"),
        r#"
#[unsafe(no_mangle)]
pub extern "C" fn color_to_pix_fmt_canary(x: u8) -> u8 {
    if x < 255 { x + 1 } else { 255 }
}
"#,
    )
    .unwrap();

    fs::write(lean_dir.join("StepLemmas.lean"), OVERFLOW_STEP_LEMMAS).unwrap();
    fs::write(
        lean_dir.join("Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            r#"namespace Spec
open Trusted.MirAst Trusted.MirSemantics

def guardedAddIdentity : String := "rust-path-v1::color_to_pix_fmt_canary"

def saturatingInc (x : Nat) : Nat :=
  if x < 255 then x + 1 else 255

def property (p : Program) : Prop :=
  p.overflowChecks = true ∧
  p.panicStrategy = .unwind ∧
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = guardedAddIdentity ∧
    body.abi = .c false ∧
    ∀ q : Query,
      ValidEntryArgsV2 body q →
      ¬ DivergesV2 (entryProgForBody p 0) q ∧
      match q.args with
      | [.scalar x] =>
        ∃ out : Out,
          BehaviorV2 (entryProgForBody p 0) q (.returned out) ∧
          out.ret =
            .scalar ⟨.i8, false, BitVec.ofNat 128 (saturatingInc x.bits.toNat)⟩
      | _ => False

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩
end Spec"#,
        ),
    )
    .unwrap();

    // Adapt `GuardedProof.lean`'s final `property` tuple for the two extra
    // `rfl` conjuncts (`p.panicStrategy = .unwind` and `body.abi = .c false`).
    let proof_src = OVERFLOW_GUARDED_PROOF.replace(
        "· exact ⟨rfl, rfl, fun q hValid => (guarded_correct q hValid).2⟩",
        "· exact ⟨rfl, rfl, rfl, rfl, fun q hValid => (guarded_correct q hValid).2⟩",
    );
    fs::write(lean_dir.join("Proof.lean"), proof_src).unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir,
            "crate_root": "lib.rs",
            "crate_name": "ffi_scalar_canary",
            "crate_type": "lib",
            "panic": "unwind",
            "overflow_checks": true,
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": lean_dir,
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                { "module": "StepLemmas", "path": "StepLemmas.lean", "role": "proof" },
                { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                { "module": "Proof", "path": "Proof.lean", "role": "proof" }
            ]
        }
    });
    let req_path = write_json_file(&work.join("request.json"), &request);
    let inv = verify_invocation(&[
        OsStr::new("--request"),
        req_path.as_os_str(),
        OsStr::new("--artifacts"),
        art_dir.as_os_str(),
    ]);
    let run = run_verify_inv(&staged, &inv);
    let _verified = expect_verified(&run, "crate_verified", true);

    let receipt: Value = serde_json::from_slice(&run.process.stdout).expect("parse receipt");
    assert_eq!(receipt["configuration"]["panic"], "unwind");
    assert_eq!(receipt["configuration"]["overflow_checks"], true);
    assert_eq!(receipt["configuration"]["allow_foreign_exports"], true);

    // Retained `ffi_exports.json` hash matches `ffi_exports_manifest_sha256`.
    let ffi_bytes =
        fs::read(art_dir.join("capture/ffi_exports.json")).expect("retained ffi_exports.json");
    let expected_sha = sha256_hex(&ffi_bytes);
    assert_eq!(receipt["ffi_exports_manifest_sha256"], expected_sha);
    assert!(
        receipt["assumptions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|a| a.as_str() == Some(FOREIGN_ENTRY_RECEIPT_ASSUMPTION)),
        "receipt must record FOREIGN_ENTRY_RECEIPT_ASSUMPTION: {}",
        receipt["assumptions"]
    );

    let contracts = receipt["foreign_entry_contracts"].as_array().unwrap();
    assert_eq!(contracts.len(), 1);
    let c = &contracts[0];
    assert_eq!(c["symbol"], "color_to_pix_fmt_canary");
    assert_eq!(c["abi"], json!({ "kind": "c", "unwind": false }));
    assert_eq!(c["rust_identity"], "rust-path-v1::color_to_pix_fmt_canary");
    assert_eq!(c["manifest_hash"], expected_sha);
    assert!(
        c.get("warnings").is_none(),
        "pure scalar export must not emit extra-validity warnings"
    );

    let clauses = c["clauses"].as_array().unwrap();
    assert!(
        !clauses.iter().any(|cl| cl["source"] == "safety_pre"),
        "safe export must omit safety_pre"
    );
    let baseline = clauses
        .iter()
        .find(|cl| cl["id"] == "entry_validity.baseline_byte_initialization")
        .expect("baseline byte-initialization clause");
    let baseline_stmt = baseline["statement"].as_str().unwrap();
    assert!(baseline_stmt.contains("MaybeUninit<T>"), "{baseline_stmt}");
    assert!(baseline_stmt.contains("initialized"), "{baseline_stmt}");
    for &ambient_id in REQUIRED_AMBIENT_CLAUSE_IDS {
        assert!(
            clauses.iter().any(|cl| cl["id"] == ambient_id && cl["source"] == "ambient"),
            "missing ambient clause {ambient_id}"
        );
    }
    let panic_clause =
        clauses.iter().find(|cl| cl["id"] == "ambient.panic_link_consistency").unwrap();
    assert!(panic_clause["statement"].as_str().unwrap().contains("panic=unwind"));

    // Strict `cargo anneal inspect --unknown-fields deny --verify-artifacts`
    // accepts the receipt and verifies `capture/ffi_exports.json` hash +
    // contract parity against retained `capture/capture.json`.
    let cli = workspace_tools().cli.as_deref().expect("workspace cli binary");
    let receipt_path = work.join("verify_receipt.json");
    fs::write(&receipt_path, &run.process.stdout).unwrap();
    let inspect_ok = Command::new(cli)
        .args([
            "inspect",
            ALLOW_CANDIDATE_CARTRIDGES,
            "--format",
            "json",
            "--unknown-fields",
            "deny",
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            receipt_path.to_str().unwrap(),
        ])
        .output()
        .expect("run cargo anneal inspect --verify-artifacts");
    assert!(
        inspect_ok.status.success(),
        "inspect --verify-artifacts failed: stdout={} stderr={}",
        String::from_utf8_lossy(&inspect_ok.stdout),
        String::from_utf8_lossy(&inspect_ok.stderr)
    );
    let inspected: Value = serde_json::from_slice(&inspect_ok.stdout).expect("parse inspect JSON");
    assert_eq!(inspected["unknown_fields"].as_array().map_or(0, Vec::len), 0, "{inspected}");
    assert_eq!(inspected["invariant_violations"].as_array().map_or(0, Vec::len), 0, "{inspected}");

    // Human text `inspect` also surfaces the baseline non-omission caveat even
    // for pure scalar exports with zero extra-validity warnings.
    let inspect_text = Command::new(cli)
        .args([
            "inspect",
            ALLOW_CANDIDATE_CARTRIDGES,
            "--unknown-fields",
            "deny",
            receipt_path.to_str().unwrap(),
        ])
        .output()
        .expect("run cargo anneal inspect text");
    assert!(inspect_text.status.success());
    let inspect_text_out = String::from_utf8_lossy(&inspect_text.stdout);
    assert!(
        inspect_text_out.contains("Foreign-Entry Contracts: 1 export(s)"),
        "{inspect_text_out}"
    );
    assert!(inspect_text_out.contains("MaybeUninit<T>"), "{inspect_text_out}");

    // Stripping only `configuration.allow_foreign_exports` fails strict
    // inspect AND `--verify-artifacts`.
    let mut missing_allow = receipt.clone();
    missing_allow["configuration"].as_object_mut().unwrap().remove("allow_foreign_exports");
    let missing_allow_path = work.join("missing_allow_receipt.json");
    fs::write(&missing_allow_path, serde_json::to_vec_pretty(&missing_allow).unwrap()).unwrap();
    let inspect_missing_allow = Command::new(cli)
        .args([
            "inspect",
            ALLOW_CANDIDATE_CARTRIDGES,
            "--format",
            "json",
            "--unknown-fields",
            "deny",
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            missing_allow_path.to_str().unwrap(),
        ])
        .output()
        .expect("run cargo anneal inspect without allow_foreign_exports");
    assert!(!inspect_missing_allow.status.success());
    let missing_allow_out = String::from_utf8_lossy(&inspect_missing_allow.stdout);
    assert!(
        missing_allow_out.contains("configuration.allow_foreign_exports = true"),
        "{missing_allow_out}"
    );
    assert!(
        missing_allow_out.contains("configuration.allow_foreign_exports` disagrees with receipt"),
        "{missing_allow_out}"
    );

    // Stripping only the foreign-ABI assumption must fail strict inspect.
    let mut missing_assumption = receipt.clone();
    missing_assumption["assumptions"].as_array_mut().unwrap().retain(|a| {
        !a.as_str().is_some_and(|s| s.contains("foreign-ABI export caller obligations"))
    });
    let missing_assumption_path = work.join("missing_assumption_receipt.json");
    fs::write(&missing_assumption_path, serde_json::to_vec_pretty(&missing_assumption).unwrap())
        .unwrap();
    let inspect_missing_assumption = Command::new(cli)
        .args([
            "inspect",
            ALLOW_CANDIDATE_CARTRIDGES,
            "--format",
            "json",
            "--unknown-fields",
            "deny",
            missing_assumption_path.to_str().unwrap(),
        ])
        .output()
        .expect("run cargo anneal inspect without foreign assumption");
    assert!(!inspect_missing_assumption.status.success());
    assert!(
        String::from_utf8_lossy(&inspect_missing_assumption.stdout)
            .contains("disagrees with foreign-ABI `assumptions`"),
        "{}",
        String::from_utf8_lossy(&inspect_missing_assumption.stdout)
    );

    // Stripping both FFI fields and the foreign-ABI assumption from the receipt
    // must still fail `--verify-artifacts` against `capture/capture.json`.
    let mut stripped = missing_assumption;
    stripped.as_object_mut().unwrap().remove("ffi_exports_manifest_sha256");
    stripped.as_object_mut().unwrap().remove("foreign_entry_contracts");
    let stripped_path = work.join("stripped_receipt.json");
    fs::write(&stripped_path, serde_json::to_vec_pretty(&stripped).unwrap()).unwrap();
    let inspect_stripped = Command::new(cli)
        .args([
            "inspect",
            ALLOW_CANDIDATE_CARTRIDGES,
            "--format",
            "json",
            "--unknown-fields",
            "deny",
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            stripped_path.to_str().unwrap(),
        ])
        .output()
        .expect("run cargo anneal inspect on stripped receipt");
    assert!(
        !inspect_stripped.status.success(),
        "stripped receipt must fail --verify-artifacts: {}",
        String::from_utf8_lossy(&inspect_stripped.stdout)
    );
    let stripped_out = format!(
        "{}{}",
        String::from_utf8_lossy(&inspect_stripped.stdout),
        String::from_utf8_lossy(&inspect_stripped.stderr)
    );
    assert!(stripped_out.contains("receipt omits `ffi_exports_manifest_sha256`"), "{stripped_out}");

    // Tampering with retained `capture/ffi_exports.json` must fail
    // `--verify-artifacts` with a SHA-256 mismatch.
    let ffi_disk = art_dir.join("capture/ffi_exports.json");
    let orig_ffi = fs::read(&ffi_disk).unwrap();
    let mut tampered_ffi = orig_ffi.clone();
    tampered_ffi.push(b' ');
    fs::write(&ffi_disk, &tampered_ffi).unwrap();
    let inspect_tampered = Command::new(cli)
        .args([
            "inspect",
            ALLOW_CANDIDATE_CARTRIDGES,
            "--format",
            "json",
            "--unknown-fields",
            "deny",
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            receipt_path.to_str().unwrap(),
        ])
        .output()
        .expect("run cargo anneal inspect on tampered ffi_exports.json");
    assert!(
        !inspect_tampered.status.success(),
        "tampered ffi_exports.json must fail --verify-artifacts: {}",
        String::from_utf8_lossy(&inspect_tampered.stdout)
    );
    let tampered_out = format!(
        "{}{}",
        String::from_utf8_lossy(&inspect_tampered.stdout),
        String::from_utf8_lossy(&inspect_tampered.stderr)
    );
    assert!(tampered_out.contains("capture/ffi_exports.json` SHA-256 mismatch"), "{tampered_out}");

    // Tampering `signature_sha256` inside `capture/ffi_exports.json` (even if
    // the receipt's manifest hash is updated to match) must still fail
    // `--verify-artifacts` via per-export `signature_sha256` recomputation.
    let mut bad_sig_manifest: Value = serde_json::from_slice(&orig_ffi).unwrap();
    bad_sig_manifest["exports"][0]["signature_sha256"] = json!("9".repeat(64));
    let bad_sig_bytes = serde_json::to_vec(&bad_sig_manifest).unwrap();
    let bad_sig_sha = sha256_hex(&bad_sig_bytes);
    fs::write(&ffi_disk, &bad_sig_bytes).unwrap();
    let mut bad_sig_receipt = receipt.clone();
    bad_sig_receipt["ffi_exports_manifest_sha256"] = json!(bad_sig_sha);
    bad_sig_receipt["foreign_entry_contracts"][0]["manifest_hash"] = json!(bad_sig_sha);
    bad_sig_receipt["foreign_entry_contracts"][0]["signature_hash"] = json!("9".repeat(64));
    for cl in bad_sig_receipt["foreign_entry_contracts"][0]["clauses"].as_array_mut().unwrap() {
        if cl["id"] == "ambient.prototype_match" {
            cl["evidence_hash"] = json!(bad_sig_sha);
        }
    }
    let bad_sig_receipt_path = work.join("bad_sig_receipt.json");
    fs::write(&bad_sig_receipt_path, serde_json::to_vec_pretty(&bad_sig_receipt).unwrap()).unwrap();
    let inspect_bad_sig = Command::new(cli)
        .args([
            "inspect",
            ALLOW_CANDIDATE_CARTRIDGES,
            "--format",
            "json",
            "--unknown-fields",
            "deny",
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            bad_sig_receipt_path.to_str().unwrap(),
        ])
        .output()
        .expect("run cargo anneal inspect on tampered signature_sha256");
    fs::write(&ffi_disk, &orig_ffi).unwrap();
    assert!(!inspect_bad_sig.status.success());
    let bad_sig_out = String::from_utf8_lossy(&inspect_bad_sig.stdout);
    assert!(bad_sig_out.contains("signature_sha256 mismatch"), "{bad_sig_out}");

    // Tampering export symbol or ABI in receipt must fail `--verify-artifacts`
    // because re-derived contracts disagree with the receipt.
    let mut bad_sym_receipt = receipt.clone();
    bad_sym_receipt["foreign_entry_contracts"][0]["symbol"] = json!("forged_symbol");
    let bad_sym_path = work.join("bad_sym_receipt.json");
    fs::write(&bad_sym_path, serde_json::to_vec_pretty(&bad_sym_receipt).unwrap()).unwrap();
    let inspect_bad_sym = Command::new(cli)
        .args([
            "inspect",
            ALLOW_CANDIDATE_CARTRIDGES,
            "--format",
            "json",
            "--unknown-fields",
            "deny",
            "--verify-artifacts",
            art_dir.to_str().unwrap(),
            bad_sym_path.to_str().unwrap(),
        ])
        .output()
        .expect("run cargo anneal inspect on tampered symbol");
    assert!(!inspect_bad_sym.status.success());
    let bad_sym_out = String::from_utf8_lossy(&inspect_bad_sym.stdout);
    assert!(bad_sym_out.contains("re-derived contracts differ from receipt"), "{bad_sym_out}");

    // Human card surfaces FFI Export disclosure and digest.
    let card = render_success_card(
        &receipt,
        CardRenderOptions {
            ansi_color: false,
            quiet: false,
            verbose: true,
            receipt_out_path: None,
        },
    );
    assert!(card.contains("FFI Digest "), "{card}");
    assert!(card.contains("FFI Export : 1 foreign-ABI entry contract(s)"), "{card}");
    assert!(card.contains("MaybeUninit<T>"), "{card}");
}

#[test]
fn extra_validity_unsafe_export_emits_warnings_caveat_and_safety_pre() {
    let staged = new_workspace("anneal-ffi-export-warn-").stage().unwrap();
    let work = staged.work_dir();
    let rust_dir = work.join("rust");
    let lean_dir = work.join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(
        rust_dir.join("lib.rs"),
        r#"
#[repr(u8)]
pub enum Mode {
    A = 0,
    B = 1,
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn extra_validity_export(
    _flag: bool,
    _mode: Mode,
    _r: &u32,
    count: u32,
) -> u32 {
    count
}
"#,
    )
    .unwrap();

    fs::write(
        lean_dir.join("Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            r#"namespace Spec
open Trusted.MirAst Trusted.MirSemantics

def property (p : Program) : Prop :=
  p.panicStrategy = .unwind ∧
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    body.identity = "rust-path-v1::extra_validity_export" ∧
    body.isUnsafe = true ∧
    body.abi = .c false

def specs : SpecsV2 :=
  ⟨fun fn q => fn = "rust-path-v1::extra_validity_export" ∧ q.args.length = 4, property⟩
end Spec"#,
        ),
    )
    .unwrap();

    fs::write(
        lean_dir.join("Proof.lean"),
        lean_source(
            "import Anneal.MirWp.V2StepShield\nimport Spec\nimport Expected",
            r#"namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

private theorem copy_u32_wellFormed (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    WellFormedV2 (entryProgForBody Captured.program 0) q := by
  let ⟨hCM, hArgs, hRefs, hSpans, _⟩ := hValid
  cases q with
  | mk args cm =>
    dsimp only at hArgs hRefs hSpans
    cases args with
    | nil => cases hArgs
    | cons a0 rest1 =>
      have h1 := bool_and_right hArgs
      cases rest1 with
      | nil => cases h1
      | cons a1 rest2 =>
        have h2 := bool_and_right h1
        cases rest2 with
        | nil => cases h2
        | cons a2 rest3 =>
          have h3 := bool_and_right h2
          cases rest3 with
          | nil => cases h3
          | cons a3 rest4 =>
            have h4 := bool_and_right h3
            cases rest4 with
            | cons _ _ => cases h4
            | nil =>
              have hChk3 : checkValV2 a3 (.int .i32 false) = true := bool_and_left h3
              have hInit :
                  initStateV2 (entryProgForBody Captured.program 0) ⟨[a0, a1, a2, a3], cm⟩ =
                  .ok (stateV2 (frameV2 0 0 0
                    [.immediate none, .immediate (some a0), .immediate (some a1),
                     .immediate (some a2), .immediate (some a3)])
                    cm (entryMemoryWithCaller cm)) :=
                Anneal.MirWp.initStateV2_ok_of rfl rfl hCM rfl rfl rfl rfl rfl rfl rfl rfl
                  hArgs hRefs hSpans rfl
              have hStep0 :
                  evalStepV2 (entryProgForBody Captured.program 0)
                    (stateV2 (frameV2 0 0 0
                      [.immediate none, .immediate (some a0), .immediate (some a1),
                       .immediate (some a2), .immediate (some a3)])
                      cm (entryMemoryWithCaller cm)) =
                  .step (stateV2 (frameV2 0 0 1
                    [.immediate (some a3), .immediate (some a0), .immediate (some a1),
                     .immediate (some a2), .immediate (some a3)])
                    cm (entryMemoryWithCaller cm)) :=
                evalStepV2_assign_local rfl rfl rfl rfl rfl
                  (writePlaceDestV2_immediate_ok hChk3 rfl rfl)
              let retOut : TerminalOut :=
                .returned ⟨a3, extractReturnMemoryV2 cm (entryMemoryWithCaller cm)
                  [.immediate (some a3), .immediate (some a0), .immediate (some a1),
                   .immediate (some a2), .immediate (some a3)]⟩
              have hRet :
                  evalStepV2 (entryProgForBody Captured.program 0)
                    (stateV2 (frameV2 0 0 1
                      [.immediate (some a3), .immediate (some a0), .immediate (some a1),
                       .immediate (some a2), .immediate (some a3)])
                      cm (entryMemoryWithCaller cm)) =
                  .done retOut := by
                cases a3 with
                | scalar sv => rfl
                | bool _ | unit | char _ | ordering _ | tuple _ | enumVal _ _ | ptr _
                | slicePtr _ _ | array _ | range _ _ | rangeTo _ | rangeFrom _ | bytes _
                | vec _ _ _ | adtVal _ _ | dynPtr _ _ | dynMeta _ => cases hChk3
                | optionVal o => cases o <;> cases hChk3
                | boxPtr _ o => cases o <;> cases hChk3
              have hRuns :
                  RunsV2 (entryProgForBody Captured.program 0) (fun o => o = retOut)
                    (stateV2 (frameV2 0 0 0
                      [.immediate none, .immediate (some a0), .immediate (some a1),
                       .immediate (some a2), .immediate (some a3)])
                      cm (entryMemoryWithCaller cm)) :=
                runsV2_step hStep0 (runsV2_done hRet rfl)
              let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
              let ⟨hWf, _, _, _⟩ := spec_and_behaviorV2_of_exec_eq hExec
              exact hWf

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩⟩
  intro defId body hFound
  cases defId with
  | zero =>
    have hEq : Captured.body_0 = body := Option.some.inj hFound
    subst hEq
    exact ⟨hFound, rfl, fun q hValid _ => copy_u32_wellFormed q hValid⟩
  | succ _ => cases hFound

end Proof"#,
        ),
    )
    .unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir,
            "crate_root": "lib.rs",
            "crate_name": "ffi_extra_validity",
            "crate_type": "lib",
            "panic": "unwind",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": lean_dir,
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                { "module": "Proof", "path": "Proof.lean", "role": "proof" }
            ]
        }
    });
    let req_path = write_json_file(&work.join("request.json"), &request);
    let run = run_verify_strs(&staged, &["--request", req_path.to_str().unwrap()]);
    let _verified = expect_verified(&run, "crate_verified", true);

    let receipt: Value = serde_json::from_slice(&run.process.stdout).expect("parse receipt");
    assert_eq!(receipt["configuration"]["allow_foreign_exports"], true);
    let contracts = receipt["foreign_entry_contracts"].as_array().unwrap();
    assert_eq!(contracts.len(), 1);
    let c = &contracts[0];
    assert_eq!(c["symbol"], "extra_validity_export");

    // 3 extra-validity warnings (`_flag`, `_mode`, `_r`) with non-omission
    // caveat; baseline `count` is NOT warned, and `safety_pre` IS emitted.
    let warnings = c["warnings"].as_array().unwrap();
    assert_eq!(warnings.len(), 3, "{warnings:?}");
    let warned_params: Vec<&str> =
        warnings.iter().map(|w| w["parameter"].as_str().unwrap()).collect();
    assert_eq!(warned_params, vec!["_flag", "_mode", "_r"]);
    for w in warnings {
        let msg = w["message"].as_str().unwrap();
        assert!(msg.contains("MaybeUninit<T>"), "{msg}");
        assert!(msg.contains("never validity-free"), "{msg}");
    }
    let clauses = c["clauses"].as_array().unwrap();
    assert!(
        clauses.iter().any(|cl| cl["id"] == "safety_pre" && cl["source"] == "safety_pre"),
        "unsafe export must carry safety_pre clause"
    );
    let baseline = clauses
        .iter()
        .find(|cl| cl["id"] == "entry_validity.baseline_byte_initialization")
        .unwrap();
    assert!(baseline["statement"].as_str().unwrap().contains("count"));
    assert!(baseline["statement"].as_str().unwrap().contains("MaybeUninit<T>"));

    // Verify rendered card shows warnings and caveat even in `--quiet` mode.
    let quiet_card = render_success_card(
        &receipt,
        CardRenderOptions {
            ansi_color: false,
            quiet: true,
            verbose: false,
            receipt_out_path: None,
        },
    );
    assert!(
        quiet_card.contains("! WARNING  : [foreign-entry: extra_validity_parameter]"),
        "{quiet_card}"
    );
    assert!(quiet_card.contains("MaybeUninit<T>"), "{quiet_card}");

    let receipt_path = work.join("verify_receipt.json");
    fs::write(&receipt_path, &run.process.stdout).unwrap();
    let inspected = run_strict_inspect(&receipt_path);
    assert_eq!(inspected["unknown_fields"].as_array().map_or(0, Vec::len), 0, "{inspected}");
    assert_eq!(inspected["invariant_violations"].as_array().map_or(0, Vec::len), 0, "{inspected}");
}

#[test]
fn safe_extern_c_export_needing_caller_precondition_fails_closed() {
    // Safe `extern "C"` export (`isUnsafe = false`) negative control:
    // dereferencing a raw pointer receives NO `safetyPre` assumption in
    // `BodyVerifiedV2`, so even a `False` safety predicate in `Spec.specs`
    // cannot discharge it.
    let staged = new_workspace("anneal-ffi-export-safe-pre-").stage().unwrap();
    let work = staged.work_dir();
    let rust_dir = work.join("rust");
    let lean_dir = work.join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(
        rust_dir.join("lib.rs"),
        r#"
#[unsafe(no_mangle)]
pub extern "C" fn safe_needs_pre(p: *const u32) -> u32 {
    unsafe { *p }
}
"#,
    )
    .unwrap();

    fs::write(
        lean_dir.join("Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            r#"namespace Spec
open Trusted.MirAst Trusted.MirSemantics
noncomputable def specs : SpecsV2 := ⟨fun _ _ => False, fun _ => True⟩
end Spec"#,
        ),
    )
    .unwrap();
    fs::write(
        lean_dir.join("Proof.lean"),
        lean_source(
            "import Expected",
            r#"namespace Proof
open Trusted.MirAst Trusted.MirSemantics
theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.program.bodies[0] = body := Option.some.inj found
    subst body
    exact ⟨found, rfl, fun _ _ hSafety => False.elim (hSafety rfl)⟩
  | succ _ => cases found
end Proof"#,
        ),
    )
    .unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir,
            "crate_root": "lib.rs",
            "crate_name": "ffi_safe_pre_fail",
            "crate_type": "lib",
            "panic": "unwind",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": { "kind": "crate" },
        "proof": {
            "source_root": lean_dir,
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                { "module": "Proof", "path": "Proof.lean", "role": "proof" }
            ]
        }
    });
    let req_path = write_json_file(&work.join("request.json"), &request);
    let run = run_verify_strs(&staged, &["--request", req_path.to_str().unwrap()]);
    expect_failed(&run, 1, "proof_failed", Some("audit"), "isUnsafe = true");
}
