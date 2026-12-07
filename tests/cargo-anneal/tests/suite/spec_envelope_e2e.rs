// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end `cargo-anneal verify` & `inspect` coverage for structured
//! `MirEnvelopeSpec` verification (`rustc --spec-closure` with companion
//! `.spec-surface.golden.json`, retained artifact authentication & request
//! replay, strict duplicate-key JSON rejection, fatal envelope warnings, and
//! non-empty `refutations` rejection).

use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::OnceLock,
};

use anneal_testkit::{
    SharedOleanCache, ToolchainEnv, ToolchainMode, VerifyReceipt, assert_rejected,
    assert_verified_untainted, sha256_hex,
};
use serde_json::{Value, json};
use tempfile::TempDir;

use crate::helpers::ALLOW_CANDIDATE_CARTRIDGES;

pub(super) fn tools() -> &'static ToolchainEnv {
    static TOOLS: OnceLock<ToolchainEnv> = OnceLock::new();
    TOOLS.get_or_init(|| {
        ToolchainEnv::resolve(ToolchainMode::WorkspaceBuild {
            cli_bin: Some(PathBuf::from(env!("CARGO_BIN_EXE_cargo-anneal-test-bin"))),
            capture_bin: None,
            auditor_bin: None,
        })
        .expect("resolve spec-envelope e2e toolchain")
    })
}

fn shared_cache() -> &'static SharedOleanCache {
    static CACHE: OnceLock<SharedOleanCache> = OnceLock::new();
    CACHE.get_or_init(|| SharedOleanCache::shared().expect("shared OleanCache"))
}

pub(super) fn spec_module_golden(module: &str, content: &str) -> Value {
    let trailing_newline = content.ends_with('\n');
    let body = content.strip_suffix('\n').unwrap_or(content);
    let lines: Vec<String> =
        if content.is_empty() { Vec::new() } else { body.split('\n').map(str::to_owned).collect() };
    json!({
        "module": module,
        "sha256": sha256_hex(content.as_bytes()),
        "trailing_newline": trailing_newline,
        "lines": lines,
    })
}

pub(super) fn run_cli(cwd: &Path, args: &[&OsStr]) -> Output {
    let tools = tools();
    let cache = shared_cache();
    let cli = tools.cli.as_deref().expect("workspace cargo-anneal binary");
    Command::new(cli)
        .current_dir(cwd)
        .env("HOME", cache.home_dir())
        .env("XDG_CACHE_HOME", cache.xdg_cache_home())
        .args(args)
        .output()
        .expect("spawn cargo-anneal")
}

pub(super) fn run_verify(cwd: &Path, args: &[&OsStr]) -> (Output, VerifyReceipt) {
    let tools = tools();
    let capture = tools.capture.as_deref().expect("workspace capture binary");
    let mut full: Vec<&OsStr> = vec![
        OsStr::new("verify"),
        OsStr::new("--format"),
        OsStr::new("json"),
        OsStr::new("--capture"),
        capture.as_os_str(),
        OsStr::new("--lean"),
        tools.lean.as_os_str(),
        OsStr::new("--sysroot"),
        tools.sysroot.as_os_str(),
    ];
    let has_cache_override = args.iter().any(|a| {
        let s = a.to_string_lossy();
        matches!(
            s.as_ref(),
            "--no-cache"
                | "--prebuilt-dir"
                | "--olean-cache-dir"
                | "--no-rebuild-bundled"
                | "--allow-unpinned-lean"
                | "--lean-memory-mb"
        ) || s.starts_with("--prebuilt-dir=")
            || s.starts_with("--olean-cache-dir=")
            || s.starts_with("--lean-memory-mb=")
    });
    if !has_cache_override && let Some(pb) = &tools.prebuilt_dir {
        full.push(OsStr::new("--prebuilt-dir"));
        full.push(pb.as_os_str());
    }
    full.extend_from_slice(args);
    let out = run_cli(cwd, &full);
    let receipt = VerifyReceipt::from_json_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid Schema v3 receipt: {e}\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (out, receipt)
}

#[test]
fn rustc_spec_closure_with_companion_golden_verifies_inspects_replays_and_rejects_tampers() {
    let dir = TempDir::new().unwrap();
    let work = dir.path();

    let rust_path = work.join("lib.rs");
    fs::write(&rust_path, "pub fn zero() {}\n").unwrap();

    let helper_src = "\
prelude
import Init.NotationExtra
namespace SpecHelper
def helperLawProp : Prop := (1 : Nat) = 1
end SpecHelper
";
    let spec_src = "\
prelude
import Init.NotationExtra
import SpecHelper
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def zeroLawProp : Prop := SpecHelper.helperLawProp
def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"rust-path-v1::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := {
      postReturn := fun _ r _ => r = .unit
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety, .termination]
  gaps := defaultMirDownstreamGaps
  laws := [zeroLawProp]
}
end Spec
";
    let proof_src = "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
import Anneal.MirWp
import Anneal.Framework
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp Anneal.Framework
private theorem wp_zero :
    wpProg (entryProgForBody Captured.program 0) 2 { args := [] }
      (fun o => o = .returned ⟨.unit, ⟨[]⟩⟩) :=
  wpProg_of_execProg rfl

theorem verify : Expected.claim := by
  dsimp only [Expected.claim, CrateMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, (fun h => by cases h),
      ⟨⟨nonEmpty_profile_id, rfl, ?_, rfl,
          fun h => Bool.noConfusion h, nonEmpty_oracle_id, ?_, fun _ hg => hg⟩,
        ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩,
      ⟨rfl, True.intro⟩, True.intro⟩
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      rfl
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ h2 =>
      cases h2 with
      | head => exact ⟨rfl, absurd_mem_nil⟩
      | tail _ hNil => cases hNil
  · intro _ _
    exact ⟨List.Mem.head _, fun _ => List.Mem.tail _ (List.Mem.head _)⟩
  · exact ⟨ne_string_of_len_beq_false rfl, absurd_mem_nil, True.intro⟩
  · intro e hMem
    cases hMem with
    | head =>
      refine ⟨0, Captured.body_0, rfl, rfl, rfl, rfl, absurd_mem_nil, ?_, ?_, ?_⟩
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          let ⟨valid, hMemCm⟩ := hDom
          dsimp at valid hMemCm
          subst hMemCm
          have hNil : args = [] := checkArgsMatch_nil_iff.mp valid
          subst hNil
          exact (spec_and_behavior_of_wp_eq wp_zero).1
      · intro q hDom _
        cases q with
        | mk args callerMem =>
          let ⟨valid, hMemCm⟩ := hDom
          dsimp at valid hMemCm
          subst hMemCm
          have hNil : args = [] := checkArgsMatch_nil_iff.mp valid
          subst hNil
          have hSpec := spec_and_behavior_of_wp_eq wp_zero
          refine ⟨fun _ => hSpec.2.2.1, ?_, ?_, ?_⟩
          · intro r m ⟨out, hBeh, hMap⟩
            have hEq := (hSpec.2.2.2 _ rfl).2 out hBeh
            subst hEq
            injection hMap with hR hM
            subst hR hM
            exact ⟨⟨rfl, rfl⟩, rfl⟩
          · intro m ⟨out, hBeh, hMap⟩
            have hEq := (hSpec.2.2.2 _ rfl).2 out hBeh
            subst hEq
            cases hMap
          · intro m ⟨out, hBeh, hMap⟩
            have hEq := (hSpec.2.2.2 _ rfl).2 out hBeh
            subst hEq
            cases hMap
      · exact Or.inl ⟨rfl, Or.inl ⟨{ args := [] }, ⟨rfl, rfl⟩,
          ⟨fun h => Bool.noConfusion h, True.intro⟩⟩⟩
    | tail _ hNil => cases hNil
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      exact List.Mem.head _
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
end Proof
";

    fs::create_dir_all(work.join("specs")).unwrap();
    fs::write(work.join("specs/SpecHelper.lean"), helper_src).unwrap();
    fs::write(work.join("Spec.lean"), spec_src).unwrap();
    fs::write(work.join("Proof.lean"), proof_src).unwrap();

    let helper_golden = spec_module_golden("SpecHelper", helper_src);
    let helper_golden_bytes = serde_json::to_vec_pretty(&helper_golden).unwrap();
    fs::write(work.join("SpecHelper.spec-surface.golden.json"), &helper_golden_bytes).unwrap();

    let golden = json!({
        "root_spec_module": spec_module_golden("Spec", spec_src),
        "imported_spec_modules": {
            "SpecHelper": {
                "sha256": sha256_hex(helper_src.as_bytes()),
                "source_path": "specs/SpecHelper.lean",
                "golden_path": "SpecHelper.spec-surface.golden.json"
            }
        },
        "user_declarations": [
            { "module": "Spec", "name": "Spec.specs", "kind": "def" },
            { "module": "Spec", "name": "Spec.zeroLawProp", "kind": "def" },
            { "module": "SpecHelper", "name": "SpecHelper.helperLawProp", "kind": "def" }
        ],
        "envelope_summary": {
            "entries": [{
                "identity": "rust-path-v1::zero",
                "is_unsafe": false,
                "terminates": true,
                "no_unwind": true,
                "no_abort": true,
                "require_inhabited": true
            }],
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forallSafety", "termination"],
            "gaps": [
                "unverifiedDownstream(rustc_mir_opt)",
                "unverifiedDownstream(llvm_codegen)",
                "unverifiedDownstream(linker)",
                "unverifiedDownstream(microarch_timing)"
            ],
            "law_heads": [{ "head": "Eq", "target_const": "Nat" }],
            "has_step_bounds": false
        }
    });
    let sc_bytes = serde_json::to_vec_pretty(&golden).unwrap();
    let sc_sha = sha256_hex(&sc_bytes);
    let sc_path = work.join("spec-surface.golden.json");
    fs::write(&sc_path, &sc_bytes).unwrap();

    let art_dir = work.join("artifacts");
    let receipt_path = work.join("receipt.json");
    let (out, receipt) = run_verify(
        work,
        &[
            OsStr::new("--artifacts"),
            art_dir.as_os_str(),
            OsStr::new("--receipt-out"),
            receipt_path.as_os_str(),
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--spec-file"),
            OsStr::new("SpecHelper=specs/SpecHelper.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
            OsStr::new("--spec-closure"),
            sc_path.as_os_str(),
        ],
    );
    assert_eq!(
        out.status.code(),
        Some(0),
        "rustc --spec-closure failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let verified = assert_verified_untainted(&receipt).unwrap();
    assert_eq!(verified.status, "crate_verified");
    assert_eq!(verified.spec_closure_sha256.as_deref(), Some(sc_sha.as_str()));
    assert!(verified.candidate_features.contains(&"refinement".to_owned()));
    assert_eq!(verified.audit["canonicalRoot"], "Trusted.Framework.CrateMirEnvelopeTheorem");

    // Retained `request.json` must bind `proof.spec_closure`.
    let retained_req: Value =
        serde_json::from_slice(&fs::read(art_dir.join("request.json")).unwrap()).unwrap();
    assert_eq!(retained_req["proof"]["spec_closure"], json!("spec-surface.golden.json"));

    // `cargo-anneal inspect` passes strictly with `--require-exact-artifacts`
    // and renders envelope summary across human, ledger, and markdown.
    for (fmt, substr) in [
        ("human", &"  envelope: entries=1, stubs=[], refutations=[]".to_owned()),
        ("ledger", &format!("digest.spec_closure_sha256={sc_sha}")),
        ("markdown", &format!("| Spec Closure Digest | `{}` |", &sc_sha[..12])),
    ] {
        let insp = run_cli(
            work,
            &[
                OsStr::new("inspect"),
                OsStr::new(ALLOW_CANDIDATE_CARTRIDGES),
                receipt_path.as_os_str(),
                OsStr::new("--verify-artifacts"),
                art_dir.as_os_str(),
                OsStr::new("--require-exact-artifacts"),
                OsStr::new("--check"),
                OsStr::new("--require-untainted"),
                OsStr::new("--unknown-fields"),
                OsStr::new("deny"),
                OsStr::new("--format"),
                OsStr::new(fmt),
            ],
        );
        assert_eq!(
            insp.status.code(),
            Some(0),
            "inspect fmt={fmt}\nstderr: {}",
            String::from_utf8_lossy(&insp.stderr)
        );
        let stdout = String::from_utf8_lossy(&insp.stdout);
        assert!(stdout.contains(substr), "fmt={fmt}\n{stdout}");
    }

    // Tampering with retained `spec-surface.golden.json` or companion golden
    // fails `inspect --verify-artifacts --require-exact-artifacts`, and
    // restoring allows replaying retained `request.json`.
    let retained_sc = art_dir.join("spec-surface.golden.json");
    let mut tampered_golden = golden.clone();
    tampered_golden["non_normative_context"] = json!({"tampered": true});
    fs::write(&retained_sc, serde_json::to_vec_pretty(&tampered_golden).unwrap()).unwrap();
    let insp_tamper_root = run_cli(
        work,
        &[
            OsStr::new("inspect"),
            OsStr::new(ALLOW_CANDIDATE_CARTRIDGES),
            receipt_path.as_os_str(),
            OsStr::new("--verify-artifacts"),
            art_dir.as_os_str(),
            OsStr::new("--require-exact-artifacts"),
        ],
    );
    assert_eq!(insp_tamper_root.status.code(), Some(1));
    let tamper_out = String::from_utf8_lossy(&insp_tamper_root.stdout);
    assert!(tamper_out.contains("spec-surface.golden.json"), "{tamper_out}");
    fs::write(&retained_sc, &sc_bytes).unwrap();

    let retained_comp = art_dir.join("authored/SpecHelper.spec-surface.golden.json");
    fs::write(&retained_comp, b"{\"module\":\"SpecHelper\"}\n").unwrap();
    let insp_tamper_comp = run_cli(
        work,
        &[
            OsStr::new("inspect"),
            OsStr::new(ALLOW_CANDIDATE_CARTRIDGES),
            receipt_path.as_os_str(),
            OsStr::new("--verify-artifacts"),
            art_dir.as_os_str(),
            OsStr::new("--require-exact-artifacts"),
        ],
    );
    assert_eq!(insp_tamper_comp.status.code(), Some(1));
    let comp_out = String::from_utf8_lossy(&insp_tamper_comp.stdout);
    assert!(comp_out.contains("SpecHelper.spec-surface.golden.json"), "{comp_out}");
    fs::write(&retained_comp, &helper_golden_bytes).unwrap();

    // Replaying retained `<artifacts>/request.json` via `--request` (even with
    // `SpecHelper` staged from `specs/SpecHelper.lean`) selects
    // `CrateMirEnvelopeTheorem` and produces matching `spec_closure_sha256`,
    // and its retained artifacts also pass `inspect --verify-artifacts`.
    let retained_req_path = art_dir.join("request.json");
    let art_dir2 = work.join("artifacts_replay");
    let replay_receipt_path = work.join("receipt_replay.json");
    let (replay_out, replay_rec) = run_verify(
        work,
        &[
            OsStr::new("--artifacts"),
            art_dir2.as_os_str(),
            OsStr::new("--receipt-out"),
            replay_receipt_path.as_os_str(),
            OsStr::new("--request"),
            retained_req_path.as_os_str(),
        ],
    );
    assert_eq!(
        replay_out.status.code(),
        Some(0),
        "replay request.json failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&replay_out.stdout),
        String::from_utf8_lossy(&replay_out.stderr)
    );
    let replay_verified = assert_verified_untainted(&replay_rec).unwrap();
    assert_eq!(replay_verified.spec_closure_sha256.as_deref(), Some(sc_sha.as_str()));
    assert_eq!(replay_verified.audit["canonicalRoot"], "Trusted.Framework.CrateMirEnvelopeTheorem");
    let replay_insp = run_cli(
        work,
        &[
            OsStr::new("inspect"),
            OsStr::new(ALLOW_CANDIDATE_CARTRIDGES),
            replay_receipt_path.as_os_str(),
            OsStr::new("--verify-artifacts"),
            art_dir2.as_os_str(),
            OsStr::new("--require-exact-artifacts"),
            OsStr::new("--check"),
            OsStr::new("--require-untainted"),
            OsStr::new("--unknown-fields"),
            OsStr::new("deny"),
        ],
    );
    assert_eq!(
        replay_insp.status.code(),
        Some(0),
        "inspect on replayed artifacts failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&replay_insp.stdout),
        String::from_utf8_lossy(&replay_insp.stderr)
    );

    // `inspect --diff --require-unchanged-specs` classifies changed
    // `spec_closure_sha256` as Tier A (exit 1).
    let mut modified_receipt: Value =
        serde_json::from_slice(&fs::read(&receipt_path).unwrap()).unwrap();
    modified_receipt["spec_closure_sha256"] = json!("f".repeat(64));
    let mod_receipt_path = work.join("receipt_modified.json");
    fs::write(&mod_receipt_path, serde_json::to_vec(&modified_receipt).unwrap()).unwrap();
    let diff_out = run_cli(
        work,
        &[
            OsStr::new("inspect"),
            OsStr::new("--diff"),
            receipt_path.as_os_str(),
            mod_receipt_path.as_os_str(),
            OsStr::new("--require-unchanged-specs"),
            OsStr::new("--format"),
            OsStr::new("json"),
        ],
    );
    assert_eq!(diff_out.status.code(), Some(1));
    let diff_json: Value = serde_json::from_slice(&diff_out.stdout).unwrap();
    assert_eq!(diff_json["has_regressions"], true, "{diff_json}");
    assert!(
        diff_json["changes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|c| c["field"] == "spec_closure_sha256" && c["tier"] == "tier_a"),
        "expected Tier A spec_closure_sha256 change: {diff_json}"
    );

    // Negative: omitting `--spec-closure` or non-CODEOWNERS filename or
    // tampered metadata/digests fail closed.
    let (out_no_sc, rec_no_sc) = run_verify(
        work,
        &[
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--spec-file"),
            OsStr::new("SpecHelper=specs/SpecHelper.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
        ],
    );
    assert_eq!(out_no_sc.status.code(), Some(1));
    assert_rejected(&rec_no_sc, "proof_failed", None, "").unwrap();

    let bad_name_path = work.join("bad_name.json");
    fs::write(&bad_name_path, &sc_bytes).unwrap();
    let (out_bad_name, rec_bad_name) = run_verify(
        work,
        &[
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--spec-file"),
            OsStr::new("SpecHelper=specs/SpecHelper.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
            OsStr::new("--spec-closure"),
            bad_name_path.as_os_str(),
        ],
    );
    assert_eq!(out_bad_name.status.code(), Some(1));
    assert_rejected(&rec_bad_name, "unsupported", Some("spec"), "spec-surface.golden.json")
        .unwrap();

    for (fname, patched, status, needle) in [
        (
            "bad_sha.spec-surface.golden.json",
            {
                let mut g = golden.clone();
                g["root_spec_module"]["sha256"] = json!("0".repeat(64));
                g
            },
            "proof_failed",
            "digest mismatch",
        ),
        (
            "bad_root_lines.spec-surface.golden.json",
            {
                let mut g = golden.clone();
                g["root_spec_module"] = spec_module_golden("Spec", "-- different\n");
                g
            },
            "proof_failed",
            "root_spec_module lines do not match",
        ),
        (
            "bad_decls.spec-surface.golden.json",
            {
                let mut g = golden.clone();
                g["user_declarations"] =
                    json!([{ "module": "Spec", "name": "Spec.specs", "kind": "def" }]);
                g
            },
            "proof_failed",
            "user_declarations",
        ),
        (
            "bad_summary.spec-surface.golden.json",
            {
                let mut g = golden.clone();
                g["envelope_summary"]["claim_shapes"] = json!(["forallSafety"]);
                g
            },
            "proof_failed",
            "envelope_summary",
        ),
    ] {
        let p = work.join(fname);
        fs::write(&p, serde_json::to_vec(&patched).unwrap()).unwrap();
        let (o, r) = run_verify(
            work,
            &[
                OsStr::new("rustc"),
                rust_path.as_os_str(),
                OsStr::new("--crate-name"),
                OsStr::new("demo"),
                OsStr::new("--spec-file"),
                OsStr::new("Spec=Spec.lean"),
                OsStr::new("--spec-file"),
                OsStr::new("SpecHelper=specs/SpecHelper.lean"),
                OsStr::new("--proof-file"),
                OsStr::new("Proof=Proof.lean"),
                OsStr::new("--spec-closure"),
                p.as_os_str(),
            ],
        );
        assert_eq!(o.status.code(), Some(1), "{fname}");
        assert_rejected(&r, status, Some("spec"), needle).unwrap();
    }
}

#[test]
fn spec_closure_rejects_duplicate_json_keys_in_root_and_companion() {
    let dir = TempDir::new().unwrap();
    let work = dir.path();

    let rust_path = work.join("lib.rs");
    fs::write(&rust_path, "pub fn zero() {}\n").unwrap();
    let helper_src = "prelude\ndef SpecHelper.h : Nat := 0\n";
    let spec_src = "prelude\nimport SpecHelper\ndef Spec.specs : Nat := SpecHelper.h\n";
    let proof_src = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := rfl\n";
    fs::write(work.join("SpecHelper.lean"), helper_src).unwrap();
    fs::write(work.join("Spec.lean"), spec_src).unwrap();
    fs::write(work.join("Proof.lean"), proof_src).unwrap();

    let helper_sha = sha256_hex(helper_src.as_bytes());
    let spec_mod_json = serde_json::to_string(&spec_module_golden("Spec", spec_src)).unwrap();

    // 1. Duplicate key in `imported_spec_modules`.
    let dup_imp_json = format!(
        r#"{{
          "root_spec_module": {spec_mod_json},
          "imported_spec_modules": {{
            "SpecHelper": {{"sha256": "{helper_sha}", "source_path": "SpecHelper.lean", "golden_path": "Evil.spec-surface.golden.json"}},
            "SpecHelper": {{"sha256": "{helper_sha}", "source_path": "SpecHelper.lean", "golden_path": "SpecHelper.spec-surface.golden.json"}}
          }},
          "user_declarations": [{{"module": "Spec", "name": "Spec.specs", "kind": "def"}}],
          "envelope_summary": {{"entries": [], "stubs": [], "refutations": [], "claim_shapes": [], "gaps": [], "law_heads": [], "has_step_bounds": false}}
        }}"#
    );
    let dup_imp_path = work.join("dup_imp.spec-surface.golden.json");
    fs::write(&dup_imp_path, dup_imp_json).unwrap();
    fs::write(
        work.join("SpecHelper.spec-surface.golden.json"),
        serde_json::to_vec(&spec_module_golden("SpecHelper", helper_src)).unwrap(),
    )
    .unwrap();
    let (out1, rec1) = run_verify(
        work,
        &[
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--spec-file"),
            OsStr::new("SpecHelper=SpecHelper.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
            OsStr::new("--spec-closure"),
            dup_imp_path.as_os_str(),
        ],
    );
    assert_eq!(out1.status.code(), Some(1));
    assert_rejected(&rec1, "unsupported", Some("spec"), "duplicate").unwrap();

    // 2. Duplicate key inside `non_normative_context`.
    let dup_ctx_json = format!(
        r#"{{
          "root_spec_module": {spec_mod_json},
          "imported_spec_modules": {{}},
          "user_declarations": [{{"module": "Spec", "name": "Spec.specs", "kind": "def"}}],
          "envelope_summary": {{"entries": [], "stubs": [], "refutations": [], "claim_shapes": [], "gaps": [], "law_heads": [], "has_step_bounds": false}},
          "non_normative_context": {{"note": 1, "note": 2}}
        }}"#
    );
    let dup_ctx_path = work.join("dup_ctx.spec-surface.golden.json");
    fs::write(&dup_ctx_path, dup_ctx_json).unwrap();
    let (out2, rec2) = run_verify(
        work,
        &[
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
            OsStr::new("--spec-closure"),
            dup_ctx_path.as_os_str(),
        ],
    );
    assert_eq!(out2.status.code(), Some(1));
    assert_rejected(&rec2, "unsupported", Some("spec"), "duplicate").unwrap();

    // 3. Duplicate key inside companion `.spec-surface.golden.json`.
    let dup_comp_json = format!(
        r#"{{
          "module": "Wrong",
          "module": "SpecHelper",
          "sha256": "{helper_sha}",
          "trailing_newline": true,
          "lines": ["prelude", "def SpecHelper.h : Nat := 0"]
        }}"#
    );
    fs::write(work.join("DupComp.spec-surface.golden.json"), dup_comp_json).unwrap();
    let clean_root = json!({
        "root_spec_module": spec_module_golden("Spec", spec_src),
        "imported_spec_modules": {
            "SpecHelper": {
                "sha256": helper_sha,
                "source_path": "SpecHelper.lean",
                "golden_path": "DupComp.spec-surface.golden.json"
            }
        },
        "user_declarations": [
            { "module": "Spec", "name": "Spec.specs", "kind": "def" },
            { "module": "SpecHelper", "name": "SpecHelper.h", "kind": "def" }
        ],
        "envelope_summary": {
            "entries": [],
            "stubs": [],
            "refutations": [],
            "claim_shapes": [],
            "gaps": [],
            "law_heads": [],
            "has_step_bounds": false
        }
    });
    let clean_root_path = work.join("clean_root.spec-surface.golden.json");
    fs::write(&clean_root_path, serde_json::to_vec(&clean_root).unwrap()).unwrap();
    let (out3, rec3) = run_verify(
        work,
        &[
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--spec-file"),
            OsStr::new("SpecHelper=SpecHelper.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
            OsStr::new("--spec-closure"),
            clean_root_path.as_os_str(),
        ],
    );
    assert_eq!(out3.status.code(), Some(1));
    assert_rejected(&rec3, "unsupported", Some("spec"), "duplicate").unwrap();
}

#[test]
fn fatal_envelope_spec_warning_and_non_empty_refutations_fail_closed() {
    let dir = TempDir::new().unwrap();
    let work = dir.path();

    // 1. Vacuous `safetyPre := fun _ => False` with `requireInhabited := false`
    //    discharges `Expected.claim` constructively without `sorry`, yet fails
    //    closed as `proof_failed` via `FATAL_ENVELOPE_SPEC_WARNING_CODES`
    //    (`unsatisfiable_safety`).
    let rust_path = work.join("lib.rs");
    fs::write(&rust_path, "pub unsafe fn vacuous_fn(_: &()) {}\n").unwrap();

    let spec_vacuous = "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"rust-path-v1::vacuous_fn\"
    sig := { isUnsafe := true, abi := .rust, params := [.ref .shared .unit], ret := .unit }
    contract := {
      safetyPre := fun _ => False
      effects := { terminates := false, noUnwind := false, noAbort := false }
    }
    requireInhabited := false
  }]
  claimShapes := [.forallSafety]
  gaps := .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          .waivedInhabitation \"rust-path-v1::vacuous_fn\" ::
          mirProfileV2ModelGaps
  laws := []
}
end Spec
";
    let proof_vacuous = "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
import Anneal.MirWp
import Anneal.Framework
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp Anneal.Framework
theorem verify : Expected.claim := by
  dsimp only [Expected.claim, CrateMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, (fun h => by cases h),
      ⟨⟨nonEmpty_profile_v2_id, rfl, ?_, rfl,
          fun h => Bool.noConfusion h, ⟨rfl, List.Mem.head _⟩, ?_,
          fun g hg => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hg))⟩,
        ?_, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩,
      True.intro, True.intro⟩
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      rfl
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ hNil => cases hNil
  · intro e hMem
    cases hMem with
    | head => exact ⟨List.Mem.head _, fun h => Bool.noConfusion h⟩
    | tail _ hNil => cases hNil
  · exact ⟨ne_string_of_len_beq_false rfl, absurd_mem_nil, True.intro⟩
  · intro e hMem
    cases hMem with
    | head =>
      refine ⟨0, Captured.body_0, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro g hg
        have hEq : g = .callerMemoryThreadIsolation \"mir_profile_v2\" := by
          cases hg with
          | head => rfl
          | tail _ hNil => cases hNil
        subst hEq
        exact List.Mem.tail _ (List.Mem.head _)
      · intro _ _ hSafe
        exact False.elim (hSafe rfl)
      · intro _ _ hBeh
        exact False.elim (hBeh.1 rfl)
      · exact Or.inr ⟨rfl, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))⟩
    | tail _ hNil => cases hNil
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      exact List.Mem.head _
    | succ _ =>
      dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
      cases hGet
end Proof
";
    fs::write(work.join("Spec.lean"), spec_vacuous).unwrap();
    fs::write(work.join("Proof.lean"), proof_vacuous).unwrap();
    let golden_vacuous = json!({
        "root_spec_module": spec_module_golden("Spec", spec_vacuous),
        "imported_spec_modules": {},
        "user_declarations": [{ "module": "Spec", "name": "Spec.specs", "kind": "def" }],
        "envelope_summary": {
            "entries": [{
                "identity": "rust-path-v1::vacuous_fn",
                "is_unsafe": true,
                "terminates": false,
                "no_unwind": false,
                "no_abort": false,
                "require_inhabited": false
            }],
            "stubs": [],
            "refutations": [],
            "claim_shapes": ["forallSafety"],
            "gaps": [
                "unbridgedSemantics(mir_profile_v2)",
                "callerMemoryThreadIsolation(mir_profile_v2)",
                "waivedInhabitation(rust-path-v1::vacuous_fn)",
                "panicRuntimeAbstraction(mir_profile_v2)",
                "unverifiedDownstream(rustc_mir_opt)",
                "unverifiedDownstream(llvm_codegen)",
                "unverifiedDownstream(linker)",
                "unverifiedDownstream(microarch_timing)"
            ],
            "law_heads": [],
            "has_step_bounds": false
        }
    });
    let sc_vacuous = work.join("spec-surface.golden.json");
    fs::write(&sc_vacuous, serde_json::to_vec_pretty(&golden_vacuous).unwrap()).unwrap();
    let (out_vac, rec_vac) = run_verify(
        work,
        &[
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
            OsStr::new("--spec-closure"),
            sc_vacuous.as_os_str(),
        ],
    );
    assert_eq!(out_vac.status.code(), Some(1));
    assert_rejected(&rec_vac, "proof_failed", Some("audit"), "unsatisfiable_safety").unwrap();

    // 2. Non-empty `MirEnvelopeSpec.refutations` (`entries := []`) is rejected
    //    fail-closed by `cargo-anneal verify` at both pre-stage input load and
    //    post-audit `verify_spec_closure_audit` (alongside `.existsWitness`
    //    being unlicensed at the kernel level under `MirProfileV2`).
    fs::write(
        &rust_path,
        "pub unsafe fn reach_ub() -> u32 { unsafe { u32::MAX.unchecked_add(1) } }\n",
    )
    .unwrap();
    let spec_refut = "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def specs : MirEnvelopeSpec := {
  entries := []
  refutations := [{
    identity := \"rust-path-v1::reach_ub\"
    sig := { isUnsafe := true, abi := .rust, params := [], ret := .int .i32 false }
    safetyPre := fun _ => True
  }]
  claimShapes := [.existsWitness]
  gaps := .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          mirProfileV2ModelGaps
  laws := []
}
end Spec
";
    let proof_refut = "prelude\nimport Expected\ntheorem Proof.verify : Expected.claim := sorry\n";
    fs::write(work.join("Spec.lean"), spec_refut).unwrap();
    fs::write(work.join("Proof.lean"), proof_refut).unwrap();
    let golden_refut = json!({
        "root_spec_module": spec_module_golden("Spec", spec_refut),
        "imported_spec_modules": {},
        "user_declarations": [{ "module": "Spec", "name": "Spec.specs", "kind": "def" }],
        "envelope_summary": {
            "entries": [],
            "stubs": [],
            "refutations": ["rust-path-v1::reach_ub"],
            "claim_shapes": ["existsWitness"],
            "gaps": [
                "unbridgedSemantics(mir_profile_v2)",
                "callerMemoryThreadIsolation(mir_profile_v2)",
                "panicRuntimeAbstraction(mir_profile_v2)",
                "unverifiedDownstream(rustc_mir_opt)",
                "unverifiedDownstream(llvm_codegen)",
                "unverifiedDownstream(linker)",
                "unverifiedDownstream(microarch_timing)"
            ],
            "law_heads": [],
            "has_step_bounds": false
        }
    });
    let sc_refut = work.join("refut.spec-surface.golden.json");
    fs::write(&sc_refut, serde_json::to_vec_pretty(&golden_refut).unwrap()).unwrap();
    let (out_refut, rec_refut) = run_verify(
        work,
        &[
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
            OsStr::new("--spec-closure"),
            sc_refut.as_os_str(),
        ],
    );
    assert_eq!(out_refut.status.code(), Some(1));
    assert_rejected(&rec_refut, "unsupported", Some("spec"), "refutations").unwrap();

    // Even if `spec-surface.golden.json` omits `refutations` to bypass input
    // validation and `--allow-sorry-in-proof` allows reaching post-audit
    // inspection, `verify_spec_closure_audit` still rejects the audited
    // `MirEnvelopeSpec.refutations` fail-closed after kernel replay.
    let mut forged_refut = golden_refut;
    forged_refut["envelope_summary"]["refutations"] = json!([]);
    let sc_forged = work.join("forged_refut.spec-surface.golden.json");
    fs::write(&sc_forged, serde_json::to_vec_pretty(&forged_refut).unwrap()).unwrap();
    let (out_forged, rec_forged) = run_verify(
        work,
        &[
            OsStr::new("--allow-sorry-in-proof"),
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
            OsStr::new("--spec-closure"),
            sc_forged.as_os_str(),
        ],
    );
    assert_eq!(out_forged.status.code(), Some(1));
    assert_rejected(&rec_forged, "unsupported", Some("spec"), "refutations").unwrap();
}

#[test]
fn outgoing_extern_c_assume_stub_verifies_and_inspects_without_foreign_exports() {
    // End-to-end verification + `inspect --verify-artifacts` for a crate
    // carrying an outgoing `extern "C"` declaration admitted solely via
    // `--assume-stub` (`isExternal = true`, `abi = .c false`). Even though
    // `cargo-anneal` enables `--allow-foreign-exports` on non-stdlib captures,
    // an outgoing external stub is not an exported entry point, so neither
    // `ffi_exports.json` nor `foreign_entry_contracts` is emitted.
    let dir = TempDir::new().unwrap();
    let work = dir.path();

    let rust_path = work.join("lib.rs");
    fs::write(
        &rust_path,
        "unsafe extern \"C\" {\n    pub fn ext_noop();\n}\npub fn zero() {}\n",
    )
    .unwrap();

    let spec_src = "\
prelude
import Init.NotationExtra
import Trusted.Framework.Bridge
namespace Spec
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework
def specs : MirEnvelopeSpec := {
  entries := [{
    identity := \"rust-path-v1::zero\"
    sig := { isUnsafe := false, abi := .rust, params := [], ret := .unit }
    contract := {
      postReturn := fun _ r _ => r = .unit
      effects := { terminates := false, noUnwind := false, noAbort := false }
    }
  }]
  stubs := [{
    identity := \"rust-path-v1::ext_noop\"
    sig := { isUnsafe := true, abi := .c false, params := [], ret := .unit }
    contract := {
      postReturn := fun _ r _ => r = .unit
      effects := { terminates := true, noUnwind := true, noAbort := true }
    }
  }]
  claimShapes := [.forallSafety]
  gaps := .unbridgedSemantics \"mir_profile_v2\" ::
          .callerMemoryThreadIsolation \"mir_profile_v2\" ::
          .unverifiedDownstream \"uninspected_stub_body\" ::
          .assumedExternalCallee \"rust-path-v1::ext_noop\" ::
          mirProfileV2ModelGaps
  laws := []
}
end Spec
";
    let proof_src = "\
prelude
import Init.NotationExtra
import Init.Data.List.Basic
import Expected
import Anneal.MirWp
import Anneal.MirWp.V2ReturnMem
import Anneal.MirWp.V2StepShield
import Anneal.Framework
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Trusted.Framework Anneal.MirWp Anneal.Framework

private theorem zero_runs (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_1 q) :
    WellFormedV2 (entryProgForBody Captured.program 1) q ∧
    ∀ out : TerminalOut,
      BehaviorV2 (entryProgForBody Captured.program 1) q out →
      out = .returned ⟨.unit, q.callerMem⟩ := by
  have ⟨hCM, hArgs, _, _, _⟩ := hValid
  cases hQ : q.args with
  | cons _ _ => rw [hQ] at hArgs; cases hArgs
  | nil =>
    let p := entryProgForBody Captured.program 1
    let m0 := entryMemoryWithCaller q.callerMem
    let s0 : State :=
      stateV2 (frameV2 1 0 0 [.immediate (some .unit)]) q.callerMem m0
    have hInit : initStateV2 p q = .ok s0 := by
      unfold initStateV2; rw [hCM, hQ]; rfl
    have hRuns : RunsV2 p (fun o => o = .returned ⟨.unit, q.callerMem⟩) s0 :=
      runsV2_step
        (s' := stateV2 (frameV2 1 0 1 [.immediate (some .unit)]) q.callerMem m0) rfl <|
      runsV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl
    let ⟨_, hExec⟩ := execProgV2_of_runsV2 hInit hRuns
    have hSpec := spec_and_behaviorV2_of_exec_eq hExec
    exact ⟨hSpec.1, fun out hBeh => ((hSpec.2.2.2 _ rfl).2 out hBeh).symm⟩

theorem verify : Expected.claim := by
  dsimp only [Expected.claim, CrateMirEnvelopeTheorem, MirEnvelopeHolds,
    mirEnvelopeModel, EnvelopeTheorem, mkEnvelope, AllSpecLaws, NoDupStrings,
    List.map, List.append]
  refine ⟨rfl, (fun h => by cases h),
      ⟨⟨nonEmpty_profile_v2_id, rfl, ?_, rfl,
          fun h => Bool.noConfusion h, ⟨rfl, List.Mem.head _⟩, ?_,
          fun g hg => List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hg)))⟩,
        ?_, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩,
      True.intro, True.intro⟩
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      rfl
    | succ defId' =>
      cases defId' with
      | zero =>
        injection hGet with hEq
        subst hEq
        rfl
      | succ _ =>
        dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
        cases hGet
  · intro cs hMem
    cases hMem with
    | head => exact ⟨rfl, absurd_mem_nil⟩
    | tail _ hNil => cases hNil
  · intro e hMem
    cases hMem with
    | head => exact ⟨List.Mem.head _, fun h => Bool.noConfusion h⟩
    | tail _ hNil => cases hNil
  · refine ⟨ne_string_of_len_beq_false rfl, ?_, ne_string_of_len_beq_false rfl,
      absurd_mem_nil, True.intro⟩
    intro _ hMem
    cases hMem with
    | head => exact ne_string_of_len_beq_false rfl
    | tail _ hNil => cases hNil
  · intro e hMem
    cases hMem with
    | head =>
      refine ⟨1, Captured.body_1, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · intro g hg
        cases hg with
        | head => exact List.Mem.tail _ (List.Mem.head _)
        | tail _ hNil => cases hNil
      · intro q hDom _
        exact (zero_runs q hDom).1
      · intro q hDom _
        have hBeh := (zero_runs q hDom).2
        refine ⟨fun h => Bool.noConfusion h, ?_, ?_, ?_⟩
        · intro r m ⟨out, hB, hMap⟩
          have hEq := hBeh out hB
          subst hEq
          injection hMap with hR hM
          subst hR hM
          exact ⟨⟨rfl, hDom.1, rfl, rfl, rfl⟩, rfl⟩
        · intro m ⟨out, hB, hMap⟩
          have hEq := hBeh out hB
          subst hEq
          cases hMap
        · intro m ⟨out, hB, hMap⟩
          have hEq := hBeh out hB
          subst hEq
          cases hMap
      · exact Or.inl ⟨rfl, Or.inl ⟨{ args := [] }, ⟨rfl, rfl, rfl, rfl, rfl⟩,
          ⟨fun h => Bool.noConfusion h, True.intro⟩⟩⟩
    | tail _ hNil => cases hNil
  · intro s hMem
    cases hMem with
    | head =>
      refine ⟨0, Captured.body_0, rfl, rfl, rfl, rfl, ?_,
        List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), ?_⟩
      · intro g hg
        cases hg with
        | head => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
        | tail _ h2 =>
          cases h2 with
          | head => exact List.Mem.tail _ (List.Mem.head _)
          | tail _ hNil => cases hNil
      · intro q hDom _
        exact Or.inr (Or.inl ⟨.unit, q.callerMem, ⟨rfl, hDom.1, rfl, rfl, rfl⟩, rfl⟩)
    | tail _ hNil => cases hNil
  · intro defId b hGet
    cases defId with
    | zero =>
      injection hGet with hEq
      subst hEq
      exact List.Mem.tail _ (List.Mem.head _)
    | succ defId' =>
      cases defId' with
      | zero =>
        injection hGet with hEq
        subst hEq
        exact List.Mem.head _
      | succ _ =>
        dsimp [Captured.program, Trusted.MirSemantics.getElem?] at hGet
        cases hGet
end Proof
";

    fs::write(work.join("Spec.lean"), spec_src).unwrap();
    fs::write(work.join("Proof.lean"), proof_src).unwrap();

    let golden = json!({
        "root_spec_module": spec_module_golden("Spec", spec_src),
        "imported_spec_modules": {},
        "user_declarations": [{ "module": "Spec", "name": "Spec.specs", "kind": "def" }],
        "envelope_summary": {
            "entries": [{
                "identity": "rust-path-v1::zero",
                "is_unsafe": false,
                "terminates": false,
                "no_unwind": false,
                "no_abort": false,
                "require_inhabited": true
            }],
            "stubs": ["rust-path-v1::ext_noop"],
            "refutations": [],
            "claim_shapes": ["forallSafety"],
            "gaps": [
                "unbridgedSemantics(mir_profile_v2)",
                "callerMemoryThreadIsolation(mir_profile_v2)",
                "unverifiedDownstream(uninspected_stub_body)",
                "assumedExternalCallee(rust-path-v1::ext_noop)",
                "panicRuntimeAbstraction(mir_profile_v2)",
                "unverifiedDownstream(rustc_mir_opt)",
                "unverifiedDownstream(llvm_codegen)",
                "unverifiedDownstream(linker)",
                "unverifiedDownstream(microarch_timing)"
            ],
            "law_heads": [],
            "has_step_bounds": false
        }
    });
    let sc_path = work.join("spec-surface.golden.json");
    fs::write(&sc_path, serde_json::to_vec_pretty(&golden).unwrap()).unwrap();

    let art_dir = work.join("artifacts");
    let (out, receipt) = run_verify(
        work,
        &[
            OsStr::new("--artifacts"),
            art_dir.as_os_str(),
            OsStr::new("rustc"),
            rust_path.as_os_str(),
            OsStr::new("--crate-name"),
            OsStr::new("demo_ext_stub"),
            OsStr::new("--assume-stub"),
            OsStr::new("ext_noop"),
            OsStr::new("--spec-file"),
            OsStr::new("Spec=Spec.lean"),
            OsStr::new("--proof-file"),
            OsStr::new("Proof=Proof.lean"),
            OsStr::new("--spec-closure"),
            sc_path.as_os_str(),
        ],
    );
    assert_eq!(
        out.status.code(),
        Some(0),
        "verify failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let VerifyReceipt::Verified(verified) = receipt else {
        panic!("expected verified receipt, got {receipt:?}");
    };
    assert_eq!(verified.status, "crate_verified");
    assert_eq!(verified.audit["canonicalRoot"], "Trusted.Framework.CrateMirEnvelopeTheorem");

    let raw_receipt: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(raw_receipt.get("ffi_exports_manifest_sha256").is_none());
    assert!(raw_receipt.get("foreign_entry_contracts").is_none());
    assert_eq!(raw_receipt["configuration"]["assumed_stubs"], json!(["ext_noop"]));
    assert!(
        !art_dir.join("capture/ffi_exports.json").exists(),
        "outgoing extern \"C\" --assume-stub must not emit ffi_exports.json"
    );
    let cap_json: Value =
        serde_json::from_slice(&fs::read(art_dir.join("capture/capture.json")).unwrap()).unwrap();
    let stub_body = cap_json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .find(|b| b["identity"] == "rust-path-v1::ext_noop")
        .expect("captured external C stub body");
    assert_eq!(stub_body["is_external"], json!(true));
    assert_eq!(stub_body["abi"], json!({"kind": "c", "unwind": false}));

    let receipt_path = work.join("receipt.json");
    fs::write(&receipt_path, &out.stdout).unwrap();
    let insp = run_cli(
        work,
        &[
            OsStr::new("inspect"),
            OsStr::new(ALLOW_CANDIDATE_CARTRIDGES),
            receipt_path.as_os_str(),
            OsStr::new("--verify-artifacts"),
            art_dir.as_os_str(),
            OsStr::new("--require-exact-artifacts"),
            OsStr::new("--check"),
            OsStr::new("--unknown-fields"),
            OsStr::new("deny"),
            OsStr::new("--format"),
            OsStr::new("json"),
        ],
    );
    assert_eq!(
        insp.status.code(),
        Some(0),
        "inspect failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&insp.stdout),
        String::from_utf8_lossy(&insp.stderr)
    );
}
