// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verbatim `zerocopy/src/byte_slice.rs` Profile v2 verification regressions.

use std::{fs, path::Path};

use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{MIXED_REFS_AND_RAW_PTRS, run_request};

const ZEROCOPY_SPEC: &str = include_str!("../fixtures/profile_v2_zerocopy/Spec.lean");
const ZEROCOPY_PROOF: &str = include_str!("../fixtures/profile_v2_zerocopy/Proof.lean");

const ZEROCOPY_SOURCE_FILES: &[&str] = &[
    "anneal_hints.rs",
    "byte_slice.rs",
    "byteorder.rs",
    "deprecated.rs",
    "error.rs",
    "impls.rs",
    "layout.rs",
    "lib.rs",
    "macros.rs",
    "pointer/inner.rs",
    "pointer/invariant.rs",
    "pointer/mod.rs",
    "pointer/ptr.rs",
    "pointer/transmute.rs",
    "ref.rs",
    "split_at.rs",
    "util/macro_util.rs",
    "util/macros.rs",
    "util/mod.rs",
    "wrappers.rs",
];

fn zerocopy_request(lean_dir: &Path, root: &str) -> Value {
    let zc_src = fs::canonicalize(
        std::env::var_os("ANNEAL_ZEROCOPY_ROOT")
            .map(|r| std::path::PathBuf::from(r).join("src"))
            .filter(|p| p.is_dir())
            .or_else(|| {
                let opt = std::path::PathBuf::from("/opt/zerocopy-dogfood/zerocopy/src");
                opt.is_dir().then_some(opt)
            })
            .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../zerocopy/src")),
    )
    .expect("locate unmodified zerocopy/src");
    json!({
        "schema_version": 1,
        "compilation": {
            "source_root": zc_src.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "zerocopy",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": ["no_zerocopy_allocator_api_1_100_0"],
            "env": {"CARGO_PKG_VERSION": "0.8.64"},
            "source_files": ZEROCOPY_SOURCE_FILES
        },
        "scope": {
            "kind": "selected_unit",
            "roots": [root]
        },
        "proof": {
            "source_root": lean_dir.to_str().unwrap(),
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                {"module": "Spec", "path": "Spec.lean",
                 "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    })
}

const ZEROCOPY_INTO_BYTE_SLICE_SPEC: &str = r#"prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def intoByteSliceIdentity : String :=
  "rust-path-v1::<&'a [u8] as byte_slice::IntoByteSlice<'a>>::into_byte_slice"

def safetyPre (identity : String) (_q : Query) : Prop :=
  identity = intoByteSliceIdentity

def intoByteSlicePost (p : Program) (defId : DefId) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies defId with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      ∃ v : Val,
        q.args = [v] ∧
        BehaviorV2 (entryProgForBody p defId) q (.returned ⟨v, q.callerMem⟩) ∧
        SatisfiesPostV2 (entryProgForBody p defId) q
          (fun o => o = .returned ⟨v, q.callerMem⟩)

def property (p : Program) : Prop :=
  intoByteSlicePost p 0

def specs : SpecsV2 := ⟨safetyPre, property⟩

end Spec
"#;

const ZEROCOPY_INTO_BYTE_SLICE_PROOF: &str = r#"prelude
import Expected
import Anneal.MirSymExec.V2

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirSymExec.V2

private theorem exec_and_obs :
    ∃ obs,
      (obs = [.checkVal (.arg 0) (.ref .shared (.slice (.int .i8 false)))] ∨
        obs =
          [ .refsValid (.arg 0) (.ref .shared (.slice (.int .i8 false))) .entry
          , .checkVal (.arg 0) (.ref .shared (.slice (.int .i8 false))) ]) ∧
      symExecTreeV2 Captured.body_0 SymCutConfigV2.empty 16
        (initSymFrameV2 0 Captured.body_0) [] =
        .ok (.ret (.ref .shared (.slice (.int .i8 false))) (.arg 0) obs .entry) := by
  first
    | exact ⟨_, .inl rfl, rfl⟩
    | exact ⟨_, .inr rfl, rfl⟩

theorem verify : Expected.claim := by
  let ⟨obs, hObs, hExec⟩ := exec_and_obs
  have hCore :=
    symExecV2_identity_verified
      (p := Captured.program) (defId := 0) (body := Captured.body_0)
      (t := .ref .shared (.slice (.int .i8 false))) (fuel := 16) (obs := obs)
      (hBody := rfl) (hAdm := by decide) (hParams := rfl)
      (hArgCnt := rfl) (hNoRaw := by decide)
      (hExec := hExec) (hObsForm := hObs)
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      change some Captured.body_0 = some body at hBody
      cases hBody
      exact ⟨hCore.1.1, hCore.1.2.1, fun q hValid _ => hCore.1.2.2 q hValid (fun _ => trivial)⟩
    | succ _ =>
      change none = some body at hBody
      cases hBody
  · exact hCore.2

end Proof
"#;

fn stage_zerocopy_case_with_proof(spec: &str, proof: &str, root: &str) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(lean_dir.join("Spec.lean"), spec).unwrap();
    fs::write(lean_dir.join("Proof.lean"), proof).unwrap();
    let request = zerocopy_request(&lean_dir, root);
    (dir, request)
}

fn stage_zerocopy_case(spec: &str, root: &str) -> (TempDir, Value) {
    stage_zerocopy_case_with_proof(spec, ZEROCOPY_PROOF, root)
}

/// Verifies the unmodified `zerocopy/src/byte_slice.rs` `split_at_unchecked`
/// implementation for `&[u8]` end-to-end under `UnitTheoremV2` (`["propext"]`,
/// zero taint).
pub(crate) fn verifies_verbatim_zerocopy_split_at_unchecked() {
    let (dir, request) = stage_zerocopy_case(
        ZEROCOPY_SPEC,
        "<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
    );
    let ok = run_request(dir.path(), "zerocopy-split-at-ok", &request);
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-zerocopy-split-at-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
}

/// Weakening `splitAtSafety` to omit `mid <= len` on verbatim `zerocopy`
/// must fail closed during audit.
pub(crate) fn rejects_verbatim_zerocopy_split_at_unchecked_missing_bounds() {
    let bad_spec = ZEROCOPY_SPEC.replace("mid.bits.toNat ≤ len.toNat", "True");
    assert_ne!(bad_spec, ZEROCOPY_SPEC);
    let (dir, request) =
        stage_zerocopy_case(&bad_spec, "<&[u8] as byte_slice::SplitByteSlice>::split_at_unchecked");
    run_request(dir.path(), "zerocopy-split-at-missing-bounds", &request).expect_proof_failed();
}

/// The `&mut [u8]` `split_at_unchecked` implementation mixes `&mut [u8]` and
/// `*mut u8` locals, so capture refuses it until Profile v2 models aliasing.
pub(crate) fn refuses_verbatim_zerocopy_split_at_unchecked_mut_slice() {
    let (dir, request) = stage_zerocopy_case(
        ZEROCOPY_SPEC,
        "<&mut [u8] as byte_slice::SplitByteSlice>::split_at_unchecked",
    );
    run_request(dir.path(), "zerocopy-split-at-mut-refused", &request)
        .expect_capture_refused(MIXED_REFS_AND_RAW_PTRS);
}

/// Verifies the unmodified `zerocopy/src/byte_slice.rs`
/// `<&'a [u8] as byte_slice::IntoByteSlice<'a>>::into_byte_slice`
/// implementation end-to-end through `Anneal.MirSymExec.V2`
/// (`symExecV2_identity_verified`) under `UnitTheoremV2` (`["propext"]`,
/// zero taint).
pub(crate) fn verifies_verbatim_zerocopy_into_byte_slice_via_v2_symexec() {
    let (dir, request) = stage_zerocopy_case_with_proof(
        ZEROCOPY_INTO_BYTE_SLICE_SPEC,
        ZEROCOPY_INTO_BYTE_SLICE_PROOF,
        "<&'a [u8] as byte_slice::IntoByteSlice<'a>>::into_byte_slice",
    );
    let ok = run_request(dir.path(), "zerocopy-into-byte-slice-symexec-ok", &request);
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(
            dir.path().join("artifacts-zerocopy-into-byte-slice-symexec-ok/capture/capture.json"),
        )
        .unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
}

/// Claiming a wrong return value (`.unit` instead of `v`) on verbatim
/// `zerocopy` `<&'a [u8] as IntoByteSlice<'a>>::into_byte_slice` must fail
/// closed during audit even when `Proof.lean` proves
/// `symExecV2_identity_verified`.
pub(crate) fn rejects_verbatim_zerocopy_into_byte_slice_wrong_return_via_v2_symexec() {
    let bad_spec = ZEROCOPY_INTO_BYTE_SLICE_SPEC
        .replace(".returned ⟨v, q.callerMem⟩", ".returned ⟨.unit, q.callerMem⟩");
    assert_ne!(bad_spec, ZEROCOPY_INTO_BYTE_SLICE_SPEC);
    let (dir, request) = stage_zerocopy_case_with_proof(
        &bad_spec,
        ZEROCOPY_INTO_BYTE_SLICE_PROOF,
        "<&'a [u8] as byte_slice::IntoByteSlice<'a>>::into_byte_slice",
    );
    run_request(dir.path(), "zerocopy-into-byte-slice-wrong-ret", &request).expect_proof_failed();
}
