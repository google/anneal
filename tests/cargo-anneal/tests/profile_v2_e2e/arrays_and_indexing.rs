// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Fixed-size arrays, slice/array range indexing, `Vec` indexing panic twins,
//! and slice-bearing struct copy regressions.

use std::{fs, path::Path};

use anneal_testkit::VerifyReceipt;
use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{run_request, structs_request};

const ARRAYS_LIB: &str = include_str!("../fixtures/profile_v2_arrays/lib.rs");
const ARRAYS_SPEC: &str = include_str!("../fixtures/profile_v2_arrays/Spec.lean");
const ARRAYS_PROOF: &str = include_str!("../fixtures/profile_v2_arrays/Proof.lean");

fn stage_arrays_case(spec: &str) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), ARRAYS_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), spec).unwrap();
    fs::write(lean_dir.join("Proof.lean"), ARRAYS_PROOF).unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "profile_v2_arrays",
            "edition": "2021",
            "target": "x86_64-unknown-linux-gnu",
            "cfg": [],
            "source_files": ["lib.rs"]
        },
        "scope": {
            "kind": "selected_unit",
            "roots": [
                "pack_le_rev",
                "repeat_unsize_len",
                "tag_eq",
                "matches_pattern"
            ]
        },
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

/// Verifies fixed-size arrays `[T; N]`, `Repeat`, `ConstantIndex`, `Unsize`
/// (`&[u8; 3] -> &[u8]`), `.rodata` array constants, projected
/// `Rvalue::Discriminant` (`discriminant(*a)`), `int::to_le_bytes`, and
/// `<[u8; 4] as PartialEq>::eq` under `UnitTheoremV2` (`["propext"]`, zero
/// taint).
pub(crate) fn verifies_profile_v2_arrays() {
    let (dir, request) = stage_arrays_case(ARRAYS_SPEC);
    let ok = run_request(dir.path(), "arrays-ok", &request);
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-arrays-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
}

/// Wrong byte order in `pack_le_rev` spec must fail closed.
pub(crate) fn rejects_profile_v2_arrays_wrong_le_order() {
    let bad_pack = ARRAYS_SPEC.replace(
        "⟨.array [.scalar ⟨.i8, false, hi⟩, .scalar ⟨.i8, false, lo⟩], q.callerMem⟩",
        "⟨.array [.scalar ⟨.i8, false, lo⟩, .scalar ⟨.i8, false, hi⟩], q.callerMem⟩",
    );
    assert_ne!(bad_pack, ARRAYS_SPEC);
    let (dir, request) = stage_arrays_case(&bad_pack);
    run_request(dir.path(), "arrays-wrong-le-order", &request).expect_proof_failed();
}

/// Wrong slice length in `repeat_unsize_len` spec must fail closed.
pub(crate) fn rejects_profile_v2_arrays_wrong_repeat_len() {
    let bad_len = ARRAYS_SPEC.replace(
        "⟨.scalar ⟨.isize, false, BitVec.ofNat 128 3⟩, q.callerMem⟩",
        "⟨.scalar ⟨.isize, false, BitVec.ofNat 128 4⟩, q.callerMem⟩",
    );
    assert_ne!(bad_len, ARRAYS_SPEC);
    let (dir, request) = stage_arrays_case(&bad_len);
    run_request(dir.path(), "arrays-wrong-repeat-len", &request).expect_proof_failed();
}

/// Inverted boolean result in `tag_eq` spec must fail closed.
pub(crate) fn rejects_profile_v2_arrays_wrong_tag_eq() {
    let bad_tag = ARRAYS_SPEC.replace(
        "⟨.bool (Nat.beq ba.toNat bb.toNat), q.callerMem⟩",
        "⟨.bool (!(Nat.beq ba.toNat bb.toNat)), q.callerMem⟩",
    );
    assert_ne!(bad_tag, ARRAYS_SPEC);
    let (dir, request) = stage_arrays_case(&bad_tag);
    run_request(dir.path(), "arrays-wrong-tag-eq", &request).expect_proof_failed();
}

/// Wrong `.rodata` pattern byte in `matches_pattern` spec must fail closed.
pub(crate) fn rejects_profile_v2_arrays_wrong_rodata_pattern() {
    let bad_pat = ARRAYS_SPEC.replace("Nat.beq b3.toNat 4", "Nat.beq b3.toNat 5");
    assert_ne!(bad_pat, ARRAYS_SPEC);
    let (dir, request) = stage_arrays_case(&bad_pat);
    run_request(dir.path(), "arrays-wrong-rodata-pattern", &request).expect_proof_failed();
}

pub(crate) fn verifies_array_index_range_and_range_from_twins() {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("arr_idx_rust");
    let lean_dir = dir.path().join("arr_idx_lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(
        rust_dir.join("lib.rs"),
        "pub unsafe fn arr_sub_mut<'a>(a: &'a mut [u8; 4], s: usize, e: usize) -> &'a mut [u8] {\n\
             &mut a[s..e]\n\
         }\n\
         pub unsafe fn arr_tail<'a>(a: &'a [u8; 4], s: usize) -> &'a [u8] {\n\
             &a[s..]\n\
         }\n",
    )
    .unwrap();

    const ARR_IDX_SPEC: &str = "\
prelude
import Trusted.MirSemantics
namespace Spec
open Trusted.MirAst Trusted.MirSemantics
def mutMem : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 0, mutability := .mut,
      bytes := [AllocByte.init 10 none, AllocByte.init 20 none,
                AllocByte.init 30 none, AllocByte.init 40 none],
      live := true }]⟩
def subOkQuery : Query :=
  { args := [.ptr ⟨some 2, 0, .isize⟩,
             .scalar ⟨.isize, false, BitVec.ofNat 128 1⟩,
             .scalar ⟨.isize, false, BitVec.ofNat 128 3⟩],
    callerMem := mutMem }
def subOkOut : TerminalOut :=
  TerminalOut.returned ⟨.slicePtr ⟨some 2, 1, .isize⟩ 2, mutMem⟩
def tailOkQuery : Query :=
  { args := [.ptr ⟨some 2, 0, .isize⟩,
             .scalar ⟨.isize, false, BitVec.ofNat 128 2⟩],
    callerMem := mutMem }
def tailOkOut : TerminalOut :=
  TerminalOut.returned ⟨.slicePtr ⟨some 2, 2, .isize⟩ 2, mutMem⟩
def testTailQuery : Query := __TAIL_QUERY__
def safetyPre (ident : String) (q : Query) : Prop :=
  if ident == \"rust-path-v1::arr_sub_mut\" then q = subOkQuery
  else q = tailOkQuery
def property (p : Program) : Prop :=
  (∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = \"rust-path-v1::arr_sub_mut\" ∧
    BehaviorV2 (entryProgForBody p defId) subOkQuery subOkOut) ∧
  (∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = \"rust-path-v1::arr_tail\" ∧
    BehaviorV2 (entryProgForBody p defId) testTailQuery tailOkOut)
def specs : SpecsV2 := ⟨safetyPre, property⟩
end Spec
";

    const ARR_IDX_PROOF: &str = "\
prelude
import Spec
import Expected
import Anneal.MirWp
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
theorem verify : Expected.claim := by
  have hSub :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 0)
      (q := Spec.subOkQuery)
      (out := Spec.subOkOut)
      (fuel := 32) rfl
  have hTail :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 1)
      (q := Spec.tailOkQuery)
      (out := Spec.tailOkOut)
      (fuel := 32) rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      have hEq : q = Spec.subOkQuery := hSafe rfl
      subst hEq
      exact hSub.1
    | succ n =>
      cases n with
      | zero =>
        cases hBody
        refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
        have hEq : q = Spec.tailOkQuery := hSafe rfl
        subst hEq
        exact hTail.1
      | succ _ => cases hBody
  · refine ⟨⟨0, Captured.body_0, rfl, rfl, hSub.2.1⟩,
            ⟨1, Captured.body_1, rfl, rfl,
              (spec_and_behaviorV2_of_exec_eq
                (p := entryProgForBody Captured.program 1)
                (q := Spec.testTailQuery)
                (out := Spec.tailOkOut)
                (fuel := 32) rfl).2.1⟩⟩
end Proof
";

    let mk_req = |spec_path: &Path| {
        json!({
            "schema_version": 1,
            "compilation": {
                "source_root": rust_dir.to_str().unwrap(),
                "crate_root": "lib.rs",
                "crate_name": "arr_idx_twin",
                "edition": "2021",
                "target": "x86_64-unknown-linux-gnu",
                "cfg": [],
                "source_files": ["lib.rs"]
            },
            "scope": {"kind": "crate"},
            "proof": {
                "source_root": lean_dir.to_str().unwrap(),
                "specification": "Spec.specs",
                "theorem": "Proof.verify",
                "sources": [
                    {"module": "Spec", "path": spec_path.file_name().unwrap().to_str().unwrap(), "role": "specification"},
                    {"module": "Proof", "path": "Proof.lean", "role": "proof"}
                ]
            }
        })
    };

    fs::write(lean_dir.join("Proof.lean"), ARR_IDX_PROOF).unwrap();

    // Positive: `&mut a[1..3]` and `&a[2..]` verify end-to-end.
    let ok_spec = lean_dir.join("SpecOk.lean");
    fs::write(&ok_spec, ARR_IDX_SPEC.replace("__TAIL_QUERY__", "tailOkQuery")).unwrap();
    run_request(dir.path(), "arr-idx-ok", &mk_req(&ok_spec)).expect_ok("crate_verified");

    // Negative twin: OOB `&a[5..]` panics (`CoreCallOutcome.panicked`,
    // faulting fail-closed under the default unwind strategy), so claiming
    // `tailOkOut` fails closed.
    let oob_spec = lean_dir.join("SpecOob.lean");
    fs::write(
        &oob_spec,
        ARR_IDX_SPEC.replace(
            "__TAIL_QUERY__",
            "{ args := [.ptr ⟨some 2, 0, .isize⟩, \
             .scalar ⟨.isize, false, BitVec.ofNat 128 5⟩], callerMem := mutMem }",
        ),
    )
    .unwrap();
    let neg = run_request(dir.path(), "arr-idx-oob-fails", &mk_req(&oob_spec));
    neg.expect_proof_failed();
    let detail = match &neg.receipt {
        VerifyReceipt::Failed(failure) => failure.detail.as_str(),
        VerifyReceipt::Verified(_) => "",
    };
    assert!(
        detail.contains("Spec.testTailQuery")
            && detail.contains("execProgV2")
            && (detail.contains("Application type mismatch")
                || detail.contains("not definitionally equal")
                || detail.contains("Type mismatch")),
        "expected OOB rfl failure on Spec.testTailQuery in execProgV2, got:\n{detail}"
    );
}

/// Safe unconditional `core`/`alloc` contract panics terminate as
/// `TerminalOut.aborted` under `--panic abort` and stay `.fault .unsupported`
/// under `--panic unwind`, for both `&s[a..b]` (`sliceIndexRange`) and `v[i]`
/// on `&Vec<u8>` (`vecIndex`). Each crate proves an in-bounds return and an
/// out-of-bounds abort; the same proof must fail under `--panic unwind`.
pub(crate) fn verifies_slice_and_vec_index_panic_twins() {
    const PROOF: &str = r#"prelude
import Spec
import Expected
import Anneal.MirWp
namespace Proof
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp
theorem verify : Expected.claim := by
  have hOk :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 0)
      (q := Spec.okQuery)
      (out := Spec.okOut)
      (fuel := 32) rfl
  have hOob :=
    spec_and_behaviorV2_of_exec_eq
      (p := entryProgForBody Captured.program 0)
      (q := Spec.oobQuery)
      (out := Spec.oobOut)
      (fuel := 32) rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      cases hBody
      refine ⟨rfl, rfl, fun q _ hSafe => ?_⟩
      cases hSafe rfl with
      | inl hEq => subst hEq; exact hOk.1
      | inr hEq => subst hEq; exact hOob.1
    | succ _ => cases hBody
  · refine ⟨0, Captured.body_0, rfl, rfl, hOk.2.1, hOob.2.1⟩
end Proof
"#;
    const SUB_LIB: &str = r#"pub unsafe fn sub<'a>(s: &'a [u8], a: usize, b: usize) -> &'a [u8] {
    &s[a..b]
}
"#;
    const SUB_SPEC: &str = r#"prelude
import Trusted.MirSemantics
namespace Spec
open Trusted.MirAst Trusted.MirSemantics
def mem : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 0, mutability := .shared,
      bytes := [AllocByte.init 10 none, AllocByte.init 20 none,
                AllocByte.init 30 none],
      live := true }]⟩
def usize (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
def okQuery : Query :=
  { args := [.slicePtr ⟨some 2, 0, .isize⟩ 3, usize 1, usize 3],
    callerMem := mem }
def oobQuery : Query :=
  { args := [.slicePtr ⟨some 2, 0, .isize⟩ 3, usize 2, usize 4],
    callerMem := mem }
def okOut : TerminalOut :=
  TerminalOut.returned ⟨.slicePtr ⟨some 2, 1, .isize⟩ 2, mem⟩
def oobOut : TerminalOut := TerminalOut.aborted mem
def safetyPre (_ : String) (q : Query) : Prop := q = okQuery ∨ q = oobQuery
def property (p : Program) : Prop :=
  ∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = "rust-path-v1::sub" ∧
    BehaviorV2 (entryProgForBody p defId) okQuery okOut ∧
    BehaviorV2 (entryProgForBody p defId) oobQuery oobOut
def specs : SpecsV2 := ⟨safetyPre, property⟩
end Spec
"#;
    const VIDX_LIB: &str = r#"pub unsafe fn vidx(v: &Vec<u8>, i: usize) -> u8 {
    v[i]
}
"#;
    // The `Vec<u8>` handle in allocation `2` uses `rustc`'s word order:
    // `cap = 2`, then the buffer pointer (into allocation `3`), then `len = 2`,
    // as little-endian `usize` words.
    const VIDX_SPEC: &str = r#"prelude
import Trusted.MirSemantics
namespace Spec
open Trusted.MirAst Trusted.MirSemantics
def word (b : Nat) : List AllocByte :=
  AllocByte.init (UInt8.ofNat b) none ::
    List.replicate 7 (AllocByte.init 0 none)
def mem : CallerMemory :=
  ⟨[{ allocId := 2, alignLog2 := 3, mutability := .shared,
      bytes := word 2 ++ List.replicate 8 (AllocByte.init 0 (some 3)) ++
        word 2,
      live := true },
    { allocId := 3, alignLog2 := 0, mutability := .mut,
      bytes := [AllocByte.init 7 none, AllocByte.init 9 none],
      live := true }]⟩
def usize (n : Nat) : Val := .scalar ⟨.isize, false, BitVec.ofNat 128 n⟩
def okQuery : Query :=
  { args := [.ptr ⟨some 2, 0, .isize⟩, usize 1], callerMem := mem }
def oobQuery : Query :=
  { args := [.ptr ⟨some 2, 0, .isize⟩, usize 2], callerMem := mem }
def okOut : TerminalOut :=
  TerminalOut.returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩, mem⟩
def oobOut : TerminalOut := TerminalOut.aborted mem
def safetyPre (_ : String) (q : Query) : Prop := q = okQuery ∨ q = oobQuery
def property (p : Program) : Prop :=
  ∃ (defId : DefId) (body : Body),
    Trusted.MirSemantics.getElem? p.bodies defId = some body ∧
    body.identity = "rust-path-v1::vidx" ∧
    BehaviorV2 (entryProgForBody p defId) okQuery okOut ∧
    BehaviorV2 (entryProgForBody p defId) oobQuery oobOut
def specs : SpecsV2 := ⟨safetyPre, property⟩
end Spec
"#;
    let cases = [("panic_twin_sub", SUB_LIB, SUB_SPEC), ("panic_twin_vidx", VIDX_LIB, VIDX_SPEC)];
    for (crate_name, lib, spec) in cases {
        let dir = TempDir::new().unwrap();
        let rust_dir = dir.path().join("rust");
        let lean_dir = dir.path().join("lean");
        fs::create_dir_all(&rust_dir).unwrap();
        fs::create_dir_all(&lean_dir).unwrap();
        fs::write(rust_dir.join("lib.rs"), lib).unwrap();
        fs::write(lean_dir.join("Spec.lean"), spec).unwrap();
        fs::write(lean_dir.join("Proof.lean"), PROOF).unwrap();
        let mk_req = |panic: &str| {
            json!({
                "schema_version": 1,
                "compilation": {
                    "source_root": rust_dir.to_str().unwrap(),
                    "crate_root": "lib.rs",
                    "crate_name": crate_name,
                    "edition": "2021",
                    "target": "x86_64-unknown-linux-gnu",
                    "panic": panic,
                    "cfg": [],
                    "source_files": ["lib.rs"]
                },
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
            })
        };
        // Positive: under `--panic abort`, the in-bounds query returns and the
        // out-of-bounds query terminates as `TerminalOut.aborted`.
        let ok = run_request(dir.path(), &format!("{crate_name}-abort-ok"), &mk_req("abort"));
        ok.expect_ok("crate_verified");
        let VerifyReceipt::Verified(verified) = &ok.receipt else {
            panic!("expected verified receipt, got {:?}", ok.receipt);
        };
        assert!(
            verified.assumptions.iter().any(|a| {
                a.starts_with(
                    "--panic abort models failed non-optional safe assertions, admitted \
                     core::panicking calls, and safe panics of admitted core/alloc contracts \
                     as .aborted",
                ) && a.contains("only caller-memory effects before the panic are modeled")
            }),
            "{crate_name}: expected --panic abort receipt assumption covering admitted \
             core/alloc contract panics, got {:?}",
            verified.assumptions
        );
        // Negative twin: under `--panic unwind`, the out-of-bounds panic stays
        // `.fault .unsupported`, so claiming `TerminalOut.aborted` fails.
        let unwind =
            run_request(dir.path(), &format!("{crate_name}-unwind-fails"), &mk_req("unwind"));
        unwind.expect_proof_failed();
        let unwind_detail = match &unwind.receipt {
            VerifyReceipt::Failed(failure) => failure.detail.as_str(),
            VerifyReceipt::Verified(_) => "",
        };
        assert!(
            unwind_detail.contains("oobQuery"),
            "{crate_name}: expected the unwind failure on oobQuery, got:\n{unwind_detail}"
        );
    }
}

/// Verifies Profile v2 copying a `BackendRepr::Memory` struct
/// (`isMemoryCopyReprTyV2 = true`) out of a slice reference at a runtime index
/// (`_7 = copy (*_1)[_8]`): `srcPlaceCopySpanV2` must resolve runtime `.index`
/// projections and compute the `.slicePtr` byte span so
/// `checkAssignCopyHazardV2` admits the copy instead of faulting
/// `.unsupported`. The negative case rejects a spec claiming `load_imm` returns
/// `1` on out-of-bounds indices.
pub(crate) fn verifies_profile_v2_slice_struct_copy_and_rejects_wrong_oob() {
    const SLICE_COPY_LIB: &str = include_str!("../fixtures/profile_v2_slice_struct_copy/lib.rs");
    const SLICE_COPY_SPEC: &str =
        include_str!("../fixtures/profile_v2_slice_struct_copy/Spec.lean");
    const SLICE_COPY_PROOF: &str =
        include_str!("../fixtures/profile_v2_slice_struct_copy/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), SLICE_COPY_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), SLICE_COPY_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), SLICE_COPY_PROOF).unwrap();
    let mut request =
        structs_request(&rust_dir, &lean_dir, "slice_struct_copy_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "slice-struct-copy-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-slice-struct-copy-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    let identities: Vec<&str> = capture_json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap())
        .collect();
    assert_eq!(
        identities,
        vec!["rust-path-v1::load_imm", "rust-path-v1::<Insn as core::clone::Clone>::clone"],
        "{capture_json}"
    );
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-slice-struct-copy-ok/capture/Captured.lean"))
            .unwrap();
    for needle in [
        "Trusted.MirAst.ProjectionElem.deref",
        "Trusted.MirAst.ProjectionElem.index",
        "Trusted.MirAst.MirTy.slice",
        "Trusted.MirAst.MirTy.struct_",
        "Trusted.MirAst.Operand.copy",
    ] {
        assert!(captured_lean.contains(needle), "missing {needle} in:\n{captured_lean}");
    }

    // Negative: claim `load_imm` returns `1` when `idx >= code.len()`.
    let bad_spec = SLICE_COPY_SPEC.replacen("BitVec.ofNat 128 0", "BitVec.ofNat 128 1", 1);
    assert_ne!(bad_spec, SLICE_COPY_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "slice-struct-copy-wrong-oob", &request).expect_proof_failed();
}
