// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! End-to-end `--stdlib-crate core` capture-and-verify canary tests.
//!
//! Exercises the real `cargo-anneal verify --allow-stdlib-crate` pipeline
//! (`anneal-rustc-capture --stdlib-crate core` + Lean elaboration + kernel
//! audit) on:
//! 1. A self-contained `#![no_core]` `core` crate defining real `core::str`
//!    UTF-8 continuation-byte classification (`utf8_is_cont_byte`), verified
//!    universally across all 256 `u8` inputs (`0..=255`), plus a fail-closed
//!    negative control rejecting a falsified specification.
//! 2. Verbatim sysroot `library/core/src/lib.rs`
//!    `str::validations::utf8_is_cont_byte` when the selected sysroot includes
//!    `rust-src` (matching `tests/rustc-capture/tests/stdlib_capture`).
//! 3. An untainted Profile v2 `#![no_std]` `zerocopy`-style byte-slice +
//!    `core::cmp::Ordering` canary exercising real sysroot
//!    `core::slice::<impl [T]>::is_empty` and `core::cmp::Ordering`, plus a
//!    fail-closed negative control rejecting a falsified specification.
//! 4. An untainted Profile v2 `#![no_std]` + `extern crate alloc` canary
//!    exercising real sysroot `core::mem::size_of::<u64>()` and
//!    `alloc::vec::Vec::<u8>::new()` together, plus a fail-closed negative
//!    control rejecting a falsified size specification.

use std::{ffi::OsStr, fs};

use anneal_testkit::{rust_src_required, stage_tree};
use serde_json::json;

use crate::helpers::{
    expect_failed, expect_verified, lean_module_source, new_workspace, run_verify_inv,
    stage_work_files, verify_invocation, workspace_tools,
};

// Self-contained `#![no_core]` crate reproducing `core::str::validations::
// utf8_is_cont_byte` (`128..=191`, equivalent to `(byte as i8) < -64`, written
// with a primitive range match so no `PartialOrd`/`Neg` lang items are needed).
const NO_CORE_STDLIB_SOURCE: &str = r#"#![feature(no_core, lang_items)]
#![no_core]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}

impl Copy for bool {}
impl Copy for u8 {}
impl Copy for i8 {}

pub mod str {
    pub mod validations {
        pub const fn utf8_is_cont_byte(byte: u8) -> bool {
            match byte {
                128..=191 => true,
                _ => false,
            }
        }
    }
}
"#;

const UTF8_CONT_SPEC_DECLS: &str = r#"namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Pure specification of `core::str::validations::utf8_is_cont_byte`:
returns `true` iff `128 ≤ b < 192` (`0b10xx_xxxx`). -/
def isUtf8ContByte (n : Nat) : Bool :=
  Nat.ble 128 n && Nat.blt n 192

noncomputable def expectedContOut (n : Nat) : TerminalOut :=
  .returned ⟨.bool (isUtf8ContByte n), ⟨[]⟩⟩

/-- Universal total-correctness specification over every `u8` (`0..=255`). -/
def utf8IsContByteSpec (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  ∀ n : Nat, n < 256 →
    let call : Query := { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩] }
    SatisfiesPost entry call (fun o => o = expectedContOut n) ∧
      (¬ Diverges entry call) ∧ Behavior entry call (expectedContOut n)

noncomputable def specs : Specs := ⟨fun _ _ => True, utf8IsContByteSpec⟩

end Spec"#;

// Negative control spec: flips the expected result on byte `0x80` (`128`),
// keeping the exact same `Spec` interface so `Proof.lean` must fail on the
// semantic mismatch itself rather than a missing declaration.
const UTF8_CONT_BAD_SPEC_DECLS: &str = r#"namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def isUtf8ContByte (n : Nat) : Bool :=
  !Nat.beq n 128 && Nat.ble 128 n && Nat.blt n 192

noncomputable def expectedContOut (n : Nat) : TerminalOut :=
  .returned ⟨.bool (isUtf8ContByte n), ⟨[]⟩⟩

def utf8IsContByteSpec (program : Program) : Prop :=
  let entry := entryProgForBody program 0
  ∀ n : Nat, n < 256 →
    let call : Query := { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩] }
    SatisfiesPost entry call (fun o => o = expectedContOut n) ∧
      (¬ Diverges entry call) ∧ Behavior entry call (expectedContOut n)

noncomputable def specs : Specs := ⟨fun _ _ => True, utf8IsContByteSpec⟩

end Spec"#;

const UTF8_CONT_PROOF_DECLS: &str = r#"namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp

private noncomputable def checkStateU8 (expected : Bool) :
    Nat → State → Bool
  | 0, _ => false
  | fuel + 1, s =>
    match evalStep (entryProgForBody Captured.program 0) 0 s with
    | .step s' => checkStateU8 expected fuel s'
    | .done (.returned ⟨.bool b, ⟨[]⟩⟩) => b == expected
    | .done _ => false
    | .fault _ => false

private theorem checkStateU8_sound {expected : Bool} :
    ∀ {fuel : Nat} {s : State},
      checkStateU8 expected fuel s = true →
      execState (entryProgForBody Captured.program 0) fuel s
        (fun o => o = .returned ⟨.bool expected, ⟨[]⟩⟩)
  | 0, _, h => by cases h
  | fuel + 1, s, h => by
    unfold checkStateU8 at h
    unfold execState execOutcomeState Anneal.Framework.StepWp.execStepOutcome
      Anneal.Framework.StepWp.execStepPred
    dsimp only
    cases hStep : evalStep (entryProgForBody Captured.program 0) 0 s with
    | step s' =>
      rw [hStep] at h
      exact checkStateU8_sound h
    | fault _ =>
      rw [hStep] at h; cases h
    | done out =>
      rw [hStep] at h
      cases out with
      | unwound _ => cases h
      | aborted _ => cases h
      | returned retOut =>
        cases retOut with
        | mk rv cm =>
          cases rv with
          | bool b =>
            cases cm with
            | mk allocs =>
              cases allocs with
              | nil =>
                have hEq : b = expected := eq_of_beq h
                rw [hEq]
              | cons _ _ => cases h
          | scalar _ | ptr _ | slicePtr _ _ | vec _ _ _ | boxPtr _ _
          | rangeTo _ | rangeFrom _ | range _ _ | optionVal _
          | char _ | ordering _ | unit | enumVal _ _
          | adtVal _ _ | dynPtr _ _ | dynMeta _ | tuple _ | array _ | bytes _ => cases h

private noncomputable def checkU8 (n : Nat) : Bool :=
  match initState (entryProgForBody Captured.program 0)
      { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩] } with
  | .error _ => false
  | .ok s₀ => checkStateU8 (Spec.isUtf8ContByte n) 20 s₀

private def pow2 : Nat → Nat
  | 0 => 1
  | d + 1 => pow2 d + pow2 d

private theorem lt_of_add_lt_add_left :
    ∀ {a b c : Nat}, a + b < a + c → b < c
  | 0, _, _, h => by
    rw [Nat.zero_add, Nat.zero_add] at h
    exact h
  | a + 1, _, _, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact lt_of_add_lt_add_left (Nat.lt_of_succ_lt_succ h)

/-- Depth-`d` binary tree verifying `checkU8` on `[lo, lo + pow2 d)`. Depth 8
covers all 256 `u8` inputs without hitting `maxRecDepth`. -/
private noncomputable def checkRange : Nat → Nat → Bool
  | 0, lo => checkU8 lo
  | d + 1, lo => checkRange d lo && checkRange d (lo + pow2 d)

private theorem checkRange_sound :
    ∀ {d lo n : Nat}, checkRange d lo = true → n < pow2 d →
      checkU8 (lo + n) = true
  | 0, lo, n, hAll, hlt => by
    cases n with
    | zero => exact hAll
    | succ k =>
      have hNot : ¬ (Nat.succ k < 1) := fun h => by
        have hle := Nat.le_of_lt_succ h
        cases hle
      exact False.elim (hNot hlt)
  | d + 1, lo, n, hAll, hlt => by
    unfold checkRange at hAll
    have hLeft := bool_and_left hAll
    have hRight := bool_and_right hAll
    cases hCmp : Nat.blt n (pow2 d) with
    | true =>
      exact checkRange_sound hLeft ((nat_blt_iff _ _).mp hCmp)
    | false =>
      have hGe : pow2 d ≤ n := (nat_blt_false_iff _ _).mp hCmp
      have hSubLt : n - pow2 d < pow2 d := by
        have hEq : pow2 d + (n - pow2 d) = n := Nat.add_sub_of_le hGe
        have hlt' : pow2 d + (n - pow2 d) < pow2 d + pow2 d := by
          rw [hEq]; exact hlt
        exact lt_of_add_lt_add_left hlt'
      have hRes := checkRange_sound hRight hSubLt
      have hAddr : lo + pow2 d + (n - pow2 d) = lo + n := by
        rw [Nat.add_assoc, Nat.add_sub_of_le hGe]
      rw [hAddr] at hRes
      exact hRes

private theorem all256_ok : checkRange 8 0 = true := rfl

private theorem exec_for_u8 {n : Nat} (hlt : n < 256) :
    execProg (entryProgForBody Captured.program 0) 20
      { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩] }
      (fun o => o = Spec.expectedContOut n) := by
  have hCheck : checkU8 n = true := by
    have h := checkRange_sound (d := 8) (lo := 0) all256_ok hlt
    rw [Nat.zero_add] at h
    exact h
  unfold checkU8 at hCheck
  unfold execProg
  cases hInit : initState (entryProgForBody Captured.program 0)
      { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩] } with
  | error _ => rw [hInit] at hCheck; cases hCheck
  | ok s₀ =>
    rw [hInit] at hCheck
    exact checkStateU8_sound hCheck

private theorem totalCorrectness : Spec.utf8IsContByteSpec Captured.program := by
  intro n hlt
  have ⟨post, terminates, out, returned, result⟩ :=
    wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
      { args := [.scalar ⟨.i8, false, BitVec.ofNat 128 n⟩] } 20
      (fun o => o = Spec.expectedContOut n)
      (wpProg_of_execProg (exec_for_u8 hlt))
  exact ⟨post, terminates, result ▸ returned⟩

private theorem bv128_eq_of_toNat_eq {a b : BitVec 128}
    (h : a.toNat = b.toNat) : a = b := by
  cases a with
  | ofFin fa =>
    cases b with
    | ofFin fb => exact congrArg BitVec.ofFin (Fin.eq_of_val_eq h)

private theorem u8_bits_lt_256 {bits : BitVec 128}
    (hTrunc : truncateBits .i8 bits = bits) : bits.toNat < 256 := by
  have hEq : (truncateBits .i8 bits).toNat = bits.toNat :=
    congrArg BitVec.toNat hTrunc
  rw [← hEq]
  unfold truncateBits bvZeroExtend bvExtractLsb bvExtractLsb'
  have hMod : Nat.mod (Nat.mod (Nat.shiftRight bits.toNat 0) 256)
      (Nat.pow 2 128) = Nat.mod (Nat.shiftRight bits.toNat 0) 256 :=
    nat_mod_eq_of_lt (Nat.lt_of_lt_of_le (nat_mod_lt _ (by decide)) (by decide))
  change Nat.mod (Nat.mod (Nat.shiftRight bits.toNat 0) 256)
      (Nat.pow 2 128) < 256
  rw [hMod]
  exact nat_mod_lt _ (by decide)

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, totalCorrectness⟩
  intro id body found
  cases id with
  | zero =>
    have same : Captured.program.bodies[0] = body := Option.some.inj found
    subst body
    refine ⟨found, rfl, ?_⟩
    intro args valid _
    unfold ValidEntryArgs at valid
    change checkArgsMatch args [.int .i8 false] = true at valid
    cases args with
    | nil => cases valid
    | cons v rest =>
      cases rest with
      | cons _ _ =>
        unfold checkArgsMatch at valid
        cases hChk : checkVal v (.int .i8 false) <;>
          rw [hChk] at valid <;> cases valid
      | nil =>
        unfold checkArgsMatch at valid
        have hV : checkVal v (.int .i8 false) = true := bool_and_left valid
        let ⟨bits, hvEq, hTrunc⟩ := checkVal_int_iff.mp hV
        subst hvEq
        have hlt : bits.toNat < 256 := u8_bits_lt_256 hTrunc
        have hOfNat : BitVec.ofNat 128 bits.toNat = bits := by
          apply bv128_eq_of_toNat_eq
          exact nat_mod_eq_of_lt (bv_toNat_lt bits)
        have hRes := totalCorrectness bits.toNat hlt
        rw [hOfNat] at hRes
        exact hRes.1.1
  | succ id => cases found

end Proof"#;

#[test]
fn stdlib_core_utf8_is_cont_byte_capture_and_verify_e2e() {
    let spec = lean_module_source(
        "public import Trusted.MirSemantics\n\n@[expose] public section",
        &format!("{UTF8_CONT_SPEC_DECLS}\n\nend"),
    );
    let proof = lean_module_source(
        "public import Expected\nimport Anneal.InitLemmas\nimport Anneal.MirWp",
        UTF8_CONT_PROOF_DECLS,
    );
    let staged = stage_work_files(
        "anneal-stdlib-core-canary-",
        &[
            ("lib.rs", NO_CORE_STDLIB_SOURCE.as_bytes()),
            ("Spec.lean", spec.as_bytes()),
            ("Proof.lean", proof.as_bytes()),
        ],
    );

    let inv = verify_invocation(&[
        OsStr::new("--allow-stdlib-crate"),
        OsStr::new("rustc"),
        OsStr::new("lib.rs"),
        OsStr::new("--crate-name"),
        OsStr::new("core"),
        OsStr::new("--edition"),
        OsStr::new("2024"),
        OsStr::new("--stdlib-crate"),
        OsStr::new("core"),
        OsStr::new("--select"),
        OsStr::new("str::validations::utf8_is_cont_byte"),
        OsStr::new("--spec-file"),
        OsStr::new("Spec=Spec.lean"),
        OsStr::new("--proof-file"),
        OsStr::new("Proof=Proof.lean"),
    ]);
    let run = run_verify_inv(&staged, &inv);
    let receipt = expect_verified(&run, "tainted_selected_unit_verified", true);
    assert!(
        receipt.taint_reasons.iter().any(|r| r == "unauthenticated_stdlib_crate"),
        "expected unauthenticated_stdlib_crate in taint_reasons: {receipt:?}"
    );
    assert_eq!(receipt.configuration["stdlib_crate"], json!("core"), "{receipt:?}");

    // Negative control: a falsified spec must fail closed (`rejected`).
    let bad_spec = lean_module_source(
        "public import Trusted.MirSemantics\n\n@[expose] public section",
        &format!("{UTF8_CONT_BAD_SPEC_DECLS}\n\nend"),
    );
    let bad_staged = stage_work_files(
        "anneal-stdlib-core-canary-neg-",
        &[
            ("lib.rs", NO_CORE_STDLIB_SOURCE.as_bytes()),
            ("Spec.lean", bad_spec.as_bytes()),
            ("Proof.lean", proof.as_bytes()),
        ],
    );
    let bad_run = run_verify_inv(&bad_staged, &inv);
    expect_failed(&bad_run, 1, "proof_failed", Some("audit"), "checkRange 8 0");
}

#[test]
fn verbatim_sysroot_core_utf8_is_cont_byte_verify_e2e() {
    let tools = workspace_tools();
    let library = tools.sysroot.join("lib/rustlib/src/rust/library");
    if !library.join("core/src/lib.rs").is_file() {
        assert!(
            !rust_src_required(),
            "sysroot {} lacks rust-src under ANNEAL_TEST_REQUIRE_RUST_SRC / ANNEAL_CI_STRICT",
            tools.sysroot.display()
        );
        eprintln!(
            "skipping verbatim sysroot core verify canary: {} lacks rust-src",
            tools.sysroot.display()
        );
        return;
    }

    let staged = new_workspace("anneal-verbatim-core-e2e-").stage().unwrap();
    let work = staged.work_dir();
    let staged_library = work.join("library");
    let mut sources = Vec::new();
    for tree in ["core", "stdarch/crates/core_arch", "portable-simd/crates/core_simd"] {
        stage_tree(&library.join(tree), &staged_library.join(tree), &mut sources);
    }

    let spec = lean_module_source(
        "public import Trusted.MirSemantics\n\n@[expose] public section",
        &format!("{UTF8_CONT_SPEC_DECLS}\n\nend"),
    );
    let proof = lean_module_source(
        "public import Expected\nimport Anneal.InitLemmas\nimport Anneal.MirWp",
        UTF8_CONT_PROOF_DECLS,
    );
    fs::write(work.join("Spec.lean"), spec).unwrap();
    fs::write(work.join("Proof.lean"), proof).unwrap();

    let rel_sources: Vec<String> = sources
        .iter()
        .map(|p| p.strip_prefix(work).unwrap().to_str().unwrap().to_owned())
        .collect();
    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": ".",
            "crate_root": "library/core/src/lib.rs",
            "crate_name": "core",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu",
            "source_files": rel_sources,
            "stdlib_crate": "core"
        },
        "scope": {
            "kind": "selected_unit",
            "roots": ["str::validations::utf8_is_cont_byte"]
        },
        "proof": {
            "source_root": ".",
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "sources": [
                { "module": "Spec", "path": "Spec.lean", "role": "specification" },
                { "module": "Proof", "path": "Proof.lean", "role": "proof" }
            ]
        }
    });
    fs::write(work.join("request.json"), serde_json::to_vec_pretty(&request).unwrap()).unwrap();

    let inv = verify_invocation(&[
        OsStr::new("--allow-stdlib-crate"),
        OsStr::new("--request"),
        OsStr::new("request.json"),
    ]);
    let run = run_verify_inv(&staged, &inv);
    let receipt = expect_verified(&run, "tainted_selected_unit_verified", true);
    assert!(
        receipt.taint_reasons.iter().any(|r| r == "unauthenticated_stdlib_crate"),
        "expected unauthenticated_stdlib_crate in taint_reasons: {receipt:?}"
    );
    assert_eq!(receipt.configuration["stdlib_crate"], json!("core"), "{receipt:?}");
}

// Synthetic `zerocopy`-style `#![no_std]` byte-slice canary (not a verbatim
// `google/zerocopy` item) linking sysroot `core` and verifying
// `core::slice::<impl [T]>::is_empty` (via trusted `CoreCallOp.sliceIsEmpty`)
// alongside `core::cmp::Ordering::{Equal, Greater}` in Profile v2, independent
// of the unbundled zero-`CoreCallOp` models in `Anneal.Stdlib.{Slice,Convert}`.
const ZEROCOPY_SLICE_ORD_SOURCE: &str = r#"#![no_std]

use core::cmp::Ordering;

pub fn cmp_slice_len_to_zero(bytes: &[u8]) -> Ordering {
    if bytes.is_empty() {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}
"#;

const ZEROCOPY_SLICE_ORD_SPEC_DECLS: &str = r#"namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def expectedOrd (len : UInt64) : OrderingVal :=
  if Nat.beq len.toNat 0 then .equal else .greater

def cmpSliceLenSpec (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.slicePtr _ len] =>
        let entry := entryProgForBody program 0
        let out := TerminalOut.returned ⟨.ordering (expectedOrd len), q.callerMem⟩
        WellFormedV2 entry q ∧ BehaviorV2 entry q out ∧ ¬ DivergesV2 entry q
      | _ => False

noncomputable def specs : SpecsV2 := ⟨fun _ _ => True, cmpSliceLenSpec⟩

end Spec"#;

// Negative control: swaps `Equal` and `Greater` so the proof must fail on the
// semantic mismatch itself during kernel audit.
const ZEROCOPY_SLICE_ORD_BAD_SPEC_DECLS: &str = r#"namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def expectedOrd (len : UInt64) : OrderingVal :=
  if Nat.beq len.toNat 0 then .greater else .equal

def cmpSliceLenSpec (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [.slicePtr _ len] =>
        let entry := entryProgForBody program 0
        let out := TerminalOut.returned ⟨.ordering (expectedOrd len), q.callerMem⟩
        WellFormedV2 entry q ∧ BehaviorV2 entry q out ∧ ¬ DivergesV2 entry q
      | _ => False

noncomputable def specs : SpecsV2 := ⟨fun _ _ => True, cmpSliceLenSpec⟩

end Spec"#;

const ZEROCOPY_SLICE_ORD_PROOF_DECLS: &str = r#"namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem cmp_slice_exec (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    match q.args with
    | [.slicePtr _ len] =>
      let entry := entryProgForBody Captured.program 0
      let out := TerminalOut.returned ⟨.ordering (Spec.expectedOrd len), q.callerMem⟩
      WellFormedV2 entry q ∧ BehaviorV2 entry q out ∧ ¬ DivergesV2 entry q
    | _ => False := by
  let ⟨ptrAid, ptrOff, sLen, hArgs, hCM, hSliceValid⟩ :=
    validEntryArgsV2_slice_u8_inv (reqMut := .shared) rfl hValid
  let sPtr : PtrVal := ⟨ptrAid, ptrOff, .isize⟩
  rw [hArgs]
  dsimp only
  let m := entryMemoryWithCaller q.callerMem
  have hInit :
      initStateV2 (entryProgForBody Captured.program 0) q =
        .ok (stateV2 (frameV2 0 0 0 [.immediate none,
          .immediate (some (.slicePtr sPtr sLen)), .dead, .dead])
          q.callerMem m) := by
    have h0 := initStateV2_ok_of_admitted
      (p := entryProgForBody Captured.program 0) (body := Captured.body_0)
      rfl (by decide) hValid
    rw [h0, hArgs]
    rfl
  have hIsEmptyCall :
      execCoreCallOpWithMemOutcome m (.sliceIsEmpty (.int .i8 false))
        [(.ref .shared (.slice (.int .i8 false)), .slicePtr sPtr sLen)]
        .bool = .ok (.bool (Nat.beq sLen.toNat 0)) m := by
    unfold execCoreCallOpWithMemOutcome execAllocCoreCallOutcome
      execCoreCallWithMemOutcome execCoreContractOpOutcome
      execCoreContractOpInfallible
    dsimp only
    rw [hSliceValid]
    rfl
  have hExec :
      execProgV2 (entryProgForBody Captured.program 0) 20 q
        (fun o => o = .returned ⟨.ordering (Spec.expectedOrd sLen), q.callerMem⟩) := by
    unfold execProgV2
    rw [hInit]
    dsimp only
    -- bb0: StorageLive _2, StorageLive _3, _3 = &(*_1),
    -- _2 = sliceIsEmpty(move _3)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (evalStepV2_assign_local rfl rfl rfl rfl
      (evalRvalueV2_ref_deref_ok rfl rfl rfl hSliceValid) rfl)
    apply execOutcomeStateV2_step (evalStepV2_coreCall_ok (callers := []) rfl
      rfl rfl rfl rfl rfl rfl rfl hIsEmptyCall rfl)
    dsimp only [stackStateV2, frameV2]
    -- bb1: switchInt(move _2) -> bb2 (true / Equal) or bb3 (false / Greater)
    unfold Spec.expectedOrd
    cases hEmp : Nat.beq sLen.toNat 0 with
    | true =>
      -- bb1 -> bb2: StorageDead _3, _0 = Ordering::Equal, goto bb4,
      -- StorageDead _2, return
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      rfl
    | false =>
      -- bb1 -> bb3: StorageDead _3, _0 = Ordering::Greater, goto bb4,
      -- StorageDead _2, return
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_step (by rfl)
      apply execOutcomeStateV2_done
        (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      rfl
  let ⟨hWf, hBeh, hNdiv, _⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hBeh, hNdiv⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q hValid _ => ?_⟩
      have hRes := cmp_slice_exec q hValid
      let ⟨_, _, _, hArgs, _, _⟩ :=
        validEntryArgsV2_slice_u8_inv (reqMut := .shared) rfl hValid
      rw [hArgs] at hRes
      exact hRes.1
    | succ _ => cases hBody
  · intro q hValid
    exact cmp_slice_exec q hValid

end Proof"#;

#[test]
fn zerocopy_style_slice_and_ordering_verify_e2e() {
    let spec = lean_module_source(
        "public import Trusted.MirSemantics\n\n@[expose] public section",
        &format!("{ZEROCOPY_SLICE_ORD_SPEC_DECLS}\n\nend"),
    );
    let proof = lean_module_source(
        "public import Expected\nimport Anneal.MirWp.V2Memory\nimport Anneal.MirWp.V2ReturnMem\nimport Anneal.MirWp.V2StepShield",
        ZEROCOPY_SLICE_ORD_PROOF_DECLS,
    );
    let staged = stage_work_files(
        "anneal-zc-slice-ord-canary-",
        &[
            ("lib.rs", ZEROCOPY_SLICE_ORD_SOURCE.as_bytes()),
            ("Spec.lean", spec.as_bytes()),
            ("Proof.lean", proof.as_bytes()),
        ],
    );

    let inv = verify_invocation(&[
        OsStr::new("rustc"),
        OsStr::new("lib.rs"),
        OsStr::new("--crate-name"),
        OsStr::new("zc_slice_ord_canary"),
        OsStr::new("--edition"),
        OsStr::new("2024"),
        OsStr::new("--select"),
        OsStr::new("cmp_slice_len_to_zero"),
        OsStr::new("--spec-file"),
        OsStr::new("Spec=Spec.lean"),
        OsStr::new("--proof-file"),
        OsStr::new("Proof=Proof.lean"),
    ]);
    let run = run_verify_inv(&staged, &inv);
    let receipt = expect_verified(&run, "selected_unit_verified", true);
    assert!(
        receipt.taint_reasons.is_empty(),
        "expected untainted Profile v2 verification: {receipt:?}"
    );

    // Negative control: falsifying `expectedOrd` must fail closed (`audit`).
    let bad_spec = lean_module_source(
        "public import Trusted.MirSemantics\n\n@[expose] public section",
        &format!("{ZEROCOPY_SLICE_ORD_BAD_SPEC_DECLS}\n\nend"),
    );
    let bad_staged = stage_work_files(
        "anneal-zc-slice-ord-canary-neg-",
        &[
            ("lib.rs", ZEROCOPY_SLICE_ORD_SOURCE.as_bytes()),
            ("Spec.lean", bad_spec.as_bytes()),
            ("Proof.lean", proof.as_bytes()),
        ],
    );
    let bad_run = run_verify_inv(&bad_staged, &inv);
    expect_failed(&bad_run, 1, "proof_failed", Some("audit"), "OrderingVal");
}

// Synthetic `zerocopy`-style `#![no_std]` + `extern crate alloc` canary (not a
// verbatim `google/zerocopy` item) linking sysroot `core` and `alloc` and
// verifying `core::mem::size_of::<u64>()` (via trusted `CoreCallOp.memSizeOf`)
// alongside `alloc::vec::Vec::<u8>::new()` (via trusted `CoreCallOp.vecNew`) in
// Profile v2, independent of the unbundled modules `Anneal.Stdlib.{Mem,Alloc}`.
const ZEROCOPY_MEM_ALLOC_SOURCE: &str = r#"#![no_std]
extern crate alloc;

use alloc::vec::Vec;

pub fn mem_size_of_u64_and_empty_vec() -> (usize, Vec<u8>) {
    (core::mem::size_of::<u64>(), Vec::new())
}
"#;

const ZEROCOPY_MEM_ALLOC_SPEC_DECLS: &str = r#"namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def expectedSize : BitVec 128 := BitVec.ofNat 128 8

def memAllocSpec (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [] =>
        let entry := entryProgForBody program 0
        let out := TerminalOut.returned
          ⟨.tuple [.scalar ⟨.isize, false, expectedSize⟩,
            .vec ⟨none, 1, .isize⟩ 0 0], q.callerMem⟩
        WellFormedV2 entry q ∧ BehaviorV2 entry q out ∧ ¬ DivergesV2 entry q
      | _ => False

noncomputable def specs : SpecsV2 := ⟨fun _ _ => True, memAllocSpec⟩

end Spec"#;

// Negative control: falsifies `expectedSize` from `8` to `4` so the proof must
// fail on the semantic mismatch itself during kernel audit.
const ZEROCOPY_MEM_ALLOC_BAD_SPEC_DECLS: &str = r#"namespace Spec

open Trusted.MirAst Trusted.MirSemantics

def expectedSize : BitVec 128 := BitVec.ofNat 128 4

def memAllocSpec (program : Program) : Prop :=
  match Trusted.MirSemantics.getElem? program.bodies 0 with
  | none => False
  | some body =>
    ∀ q : Query, ValidEntryArgsV2 body q →
      match q.args with
      | [] =>
        let entry := entryProgForBody program 0
        let out := TerminalOut.returned
          ⟨.tuple [.scalar ⟨.isize, false, expectedSize⟩,
            .vec ⟨none, 1, .isize⟩ 0 0], q.callerMem⟩
        WellFormedV2 entry q ∧ BehaviorV2 entry q out ∧ ¬ DivergesV2 entry q
      | _ => False

noncomputable def specs : SpecsV2 := ⟨fun _ _ => True, memAllocSpec⟩

end Spec"#;

const ZEROCOPY_MEM_ALLOC_PROOF_DECLS: &str = r#"namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem mem_alloc_exec (q : Query)
    (hValid : ValidEntryArgsV2 Captured.body_0 q) :
    match q.args with
    | [] =>
      let entry := entryProgForBody Captured.program 0
      let out := TerminalOut.returned
        ⟨.tuple [.scalar ⟨.isize, false, Spec.expectedSize⟩,
          .vec ⟨none, 1, .isize⟩ 0 0], q.callerMem⟩
      WellFormedV2 entry q ∧ BehaviorV2 entry q out ∧ ¬ DivergesV2 entry q
    | _ => False := by
  have hArgs : q.args = [] := by
    have hChk := hValid.2.1
    cases hA : q.args with
    | nil => rfl
    | cons _ _ => rw [hA] at hChk; cases hChk
  have hCM : validCallerMemory q.callerMem = true := hValid.1
  rw [hArgs]
  dsimp only
  let m := entryMemoryWithCaller q.callerMem
  have hInit :
      initStateV2 (entryProgForBody Captured.program 0) q =
        .ok (stateV2 (frameV2 0 0 0 [.immediate none, .dead, .dead])
          q.callerMem m) := by
    have h0 := initStateV2_ok_of_admitted
      (p := entryProgForBody Captured.program 0) (body := Captured.body_0)
      rfl (by decide) hValid
    rw [h0, hArgs]
    rfl
  have hSizeOfCall :
      execCoreCallOpWithMemOutcome m (.memSizeOf (.int .i64 false)) []
        (.int .isize false) = .ok (.scalar ⟨.isize, false, 8⟩) m := rfl
  have hVecNewCall :
      execCoreCallOpWithMemOutcome m (.vecNew (.int .i8 false)) []
        (.vec (.int .i8 false)) = .ok (.vec ⟨none, 1, .isize⟩ 0 0) m := rfl
  have hExec :
      execProgV2 (entryProgForBody Captured.program 0) 20 q
        (fun o => o = .returned
          ⟨.tuple [.scalar ⟨.isize, false, Spec.expectedSize⟩,
            .vec ⟨none, 1, .isize⟩ 0 0], q.callerMem⟩) := by
    unfold execProgV2
    rw [hInit]
    dsimp only
    -- bb0: StorageLive _1; _1 = core::mem::size_of::<u64>() -> bb1
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (evalStepV2_coreCall_ok (callers := []) rfl
      rfl rfl rfl rfl rfl rfl rfl hSizeOfCall rfl)
    dsimp only [stackStateV2, frameV2]
    -- bb1: StorageLive _2; _2 = alloc::vec::Vec::<u8>::new() -> bb2
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (evalStepV2_coreCall_ok (callers := []) rfl
      rfl rfl rfl rfl rfl rfl rfl hVecNewCall rfl)
    dsimp only [stackStateV2, frameV2]
    -- bb2: _0 = (move _1, move _2); StorageDead _2; StorageDead _1; return
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_step (by rfl)
    apply execOutcomeStateV2_done
      (evalStepV2_return_entry_ok hCM rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    rfl
  let ⟨hWf, hBeh, hNdiv, _⟩ := spec_and_behaviorV2_of_exec_eq hExec
  exact ⟨hWf, hBeh, hNdiv⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q hValid _ => ?_⟩
      have hRes := mem_alloc_exec q hValid
      have hArgs : q.args = [] := by
        have hChk := hValid.2.1
        cases hA : q.args with
        | nil => rfl
        | cons _ _ => rw [hA] at hChk; cases hChk
      rw [hArgs] at hRes
      exact hRes.1
    | succ _ => cases hBody
  · intro q hValid
    exact mem_alloc_exec q hValid

end Proof"#;

#[test]
fn zerocopy_style_mem_alloc_verify_e2e() {
    let spec = lean_module_source(
        "public import Trusted.MirSemantics\n\n@[expose] public section",
        &format!("{ZEROCOPY_MEM_ALLOC_SPEC_DECLS}\n\nend"),
    );
    let proof = lean_module_source(
        "public import Expected\nimport Anneal.MirWp.V2Memory\nimport Anneal.MirWp.V2ReturnMem\nimport Anneal.MirWp.V2StepShield",
        ZEROCOPY_MEM_ALLOC_PROOF_DECLS,
    );
    let staged = stage_work_files(
        "anneal-zc-mem-alloc-canary-",
        &[
            ("lib.rs", ZEROCOPY_MEM_ALLOC_SOURCE.as_bytes()),
            ("Spec.lean", spec.as_bytes()),
            ("Proof.lean", proof.as_bytes()),
        ],
    );

    let inv = verify_invocation(&[
        OsStr::new("rustc"),
        OsStr::new("lib.rs"),
        OsStr::new("--crate-name"),
        OsStr::new("zc_mem_alloc_canary"),
        OsStr::new("--edition"),
        OsStr::new("2024"),
        OsStr::new("--select"),
        OsStr::new("mem_size_of_u64_and_empty_vec"),
        OsStr::new("--spec-file"),
        OsStr::new("Spec=Spec.lean"),
        OsStr::new("--proof-file"),
        OsStr::new("Proof=Proof.lean"),
    ]);
    let run = run_verify_inv(&staged, &inv);
    let receipt = expect_verified(&run, "selected_unit_verified", true);
    assert!(
        receipt.taint_reasons.is_empty(),
        "expected untainted Profile v2 verification: {receipt:?}"
    );

    // Negative control: falsifying `expectedSize` must fail closed (`audit`).
    let bad_spec = lean_module_source(
        "public import Trusted.MirSemantics\n\n@[expose] public section",
        &format!("{ZEROCOPY_MEM_ALLOC_BAD_SPEC_DECLS}\n\nend"),
    );
    let bad_staged = stage_work_files(
        "anneal-zc-mem-alloc-canary-neg-",
        &[
            ("lib.rs", ZEROCOPY_MEM_ALLOC_SOURCE.as_bytes()),
            ("Spec.lean", bad_spec.as_bytes()),
            ("Proof.lean", proof.as_bytes()),
        ],
    );
    let bad_run = run_verify_inv(&bad_staged, &inv);
    expect_failed(&bad_run, 1, "proof_failed", Some("audit"), "expectedSize");
}
