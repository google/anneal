// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Concrete structs, reordered field layouts, unit and recursive aggregates,
//! recursive memory-ID accessors, and no-drop-glue `Drop` terminators.

use std::fs;

use anneal_testkit::VerifyReceipt;
use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{run_request, structs_request};

const STRUCTS_LIB: &str = include_str!("../fixtures/profile_v2_structs_index_drop/lib.rs");
const STRUCTS_SPEC: &str = include_str!("../fixtures/profile_v2_structs_index_drop/Spec.lean");
const STRUCTS_PROOF: &str = include_str!("../fixtures/profile_v2_structs_index_drop/Proof.lean");
const DROP_LIB: &str = include_str!("../fixtures/profile_v2_structs_index_drop/drop.rs");
const DROP_SPEC: &str = include_str!("../fixtures/profile_v2_structs_index_drop/DropSpec.lean");
const DROP_PROOF: &str = include_str!("../fixtures/profile_v2_structs_index_drop/DropProof.lean");
const UNIT_AGG_LIB: &str = include_str!("../fixtures/profile_v2_unit_aggregate/lib.rs");
const UNIT_AGG_SPEC: &str = include_str!("../fixtures/profile_v2_unit_aggregate/Spec.lean");
const UNIT_AGG_PROOF: &str = include_str!("../fixtures/profile_v2_unit_aggregate/Proof.lean");

fn stage_structs_case(lib_src: &str, spec: &str) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), lib_src).unwrap();
    fs::write(lean_dir.join("Spec.lean"), spec).unwrap();
    fs::write(lean_dir.join("Proof.lean"), STRUCTS_PROOF).unwrap();
    let request =
        structs_request(&rust_dir, &lean_dir, "profile_v2_structs", json!({"kind": "crate"}));
    (dir, request)
}

/// Verifies concrete structs (`StructLayout` with `rustc`'s reordered field
/// offsets, `Rvalue::Aggregate` construction, and field reads through
/// references), chained dynamic `PlaceElem::Index` (`(*_1).0[_3]`), and
/// multi-frame intra-crate calls through the provided `PartialEq::ne`
/// (`<Digest as PartialEq>::ne` calling the derived `eq`, which calls
/// `<[u8; 4] as PartialEq>::eq`) under `CrateTheoremV2` in `--scope crate`
/// (which also admits the `Struct` items).
pub(crate) fn verifies_profile_v2_structs_index_and_calls() {
    let (dir, request) = stage_structs_case(STRUCTS_LIB, STRUCTS_SPEC);
    let ok = run_request(dir.path(), "structs-ok", &request);
    ok.expect_ok("crate_verified");
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-structs-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
}

/// Reading `Pair.tag` at its declaration-order offset 0 instead of the offset 4
/// that `rustc` assigns after reordering the fields must fail closed.
pub(crate) fn rejects_profile_v2_structs_declaration_order_offset() {
    let bad_offset = STRUCTS_SPEC.replace("pv.offsetBytes.toNat + 4", "pv.offsetBytes.toNat + 0");
    assert_ne!(bad_offset, STRUCTS_SPEC);
    let (dir, request) = stage_structs_case(STRUCTS_LIB, &bad_offset);
    run_request(dir.path(), "structs-declaration-order-offset", &request).expect_proof_failed();
}

/// Claiming `digests_differ` returns the `eq` result must fail closed.
pub(crate) fn rejects_profile_v2_structs_inverted_ne() {
    let bad_ne = STRUCTS_SPEC.replace("(!(arrayBytesEq a b))", "(arrayBytesEq a b)");
    assert_ne!(bad_ne, STRUCTS_SPEC);
    let (dir, request) = stage_structs_case(STRUCTS_LIB, &bad_ne);
    run_request(dir.path(), "structs-inverted-ne", &request).expect_proof_failed();
}

/// Capture admits a concrete struct with a custom `Drop` impl under
/// `-Cpanic=unwind` (`T2-20c` live unwind cleanup) — reaching Lean proof
/// checking as Profile v2 instead of refusing `"cleanup block"` — and still
/// refuses a generic struct in crate scope.
pub(crate) fn refuses_profile_v2_structs_custom_drop_and_generic() {
    let (dir, request) = stage_structs_case(
        "pub struct Guard(pub u8);\n\
         impl Drop for Guard {\n    fn drop(&mut self) {}\n}\n\
         pub fn drop_guard(_g: Guard) {}\n",
        STRUCTS_SPEC,
    );
    // `T2-20c` admits custom `Drop` unwind cleanup blocks in Rust-ABI bodies
    // under `-Cpanic=unwind`: capture succeeds as Profile v2 and reaches Lean
    // proof checking (which rejects the unrelated `STRUCTS_PROOF`).
    run_request(dir.path(), "structs-custom-drop-captured", &request).expect_proof_failed();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-structs-custom-drop-captured/capture/capture.json"))
            .unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    let bodies = capture_json["program"]["bodies"].as_array().unwrap();
    assert!(
        bodies.iter().any(|b| b["identity"].as_str().is_some_and(|s| s.ends_with("drop_guard"))),
        "expected drop_guard body in capture.json: {capture_json}"
    );
    assert!(
        bodies.iter().any(|b| b["identity"]
            .as_str()
            .is_some_and(|s| s.contains("Guard") && s.ends_with("::drop"))),
        "expected Guard::drop body in capture.json: {capture_json}"
    );

    fs::write(dir.path().join("rust/lib.rs"), "pub struct Wrap<T>(pub T);\n").unwrap();
    run_request(dir.path(), "structs-generic-refused", &request).expect_capture_refused("Wrap");
}

/// Verifies that a no-drop-glue `TerminatorKind::Drop` in the monomorphized
/// `first::<u8>` elides to `Goto` under `panic = "abort"` and verifies under
/// `UnitTheorem` (Profile v1).
pub(crate) fn verifies_profile_v2_no_drop_glue_drop() {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), DROP_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), DROP_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), DROP_PROOF).unwrap();
    // Under `panic = "unwind"` the drop has a cleanup edge, which capture
    // refuses, so this crate is compiled with `panic = "abort"`.
    let mut drop_request = structs_request(
        &rust_dir,
        &lean_dir,
        "profile_v2_drop",
        json!({
            "kind": "selected_unit",
            "roots": [],
            "instantiations": [{"path": "first", "args": ["u8"]}]
        }),
    );
    drop_request["compilation"]["panic"] = json!("abort");
    run_request(dir.path(), "drop-ok", &drop_request).expect_ok("selected_unit_verified");
}

/// Verifies `Rvalue::Aggregate(AggregateKind::Tuple, [])` (the ZST unit value
/// `()`) across direct return, `&mut ()` deref store (zero-byte encoding), and
/// compound tuple `(u32, ())` construction under `CrateTheoremV2`
/// (`["propext"]`, zero taint), and confirms a contradictory postcondition is
/// rejected.
pub(crate) fn verifies_profile_v2_unit_aggregate() {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), UNIT_AGG_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), UNIT_AGG_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), UNIT_AGG_PROOF).unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "unit_agg_demo",
            "panic": "abort",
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
                {"module": "Spec", "path": "Spec.lean", "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });

    let ok = run_request(dir.path(), "unit-agg-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-unit-agg-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-unit-agg-ok/capture/Captured.lean")).unwrap();
    assert!(captured_lean.contains("(Trusted.MirAst.Rvalue.aggregateTuple [])"), "{captured_lean}");

    // Negative: strengthen `make_unit`'s postcondition to require a `bool`
    // return instead of `()` and confirm fail-closed proof rejection.
    let bad_spec = UNIT_AGG_SPEC.replacen(
        "TerminalOut.returned ⟨.unit, q.callerMem⟩",
        "TerminalOut.returned ⟨.bool true, q.callerMem⟩",
        1,
    );
    assert_ne!(bad_spec, UNIT_AGG_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "unit-agg-wrong-ret", &request).expect_proof_failed();
}

/// Verifies the verbatim Starnix eBPF `MemoryId::id(&self) -> u64` (`self.id`)
/// under `UnitTheoremV2`. `MemoryId` is a self-recursive struct
/// (`parent: Option<Box<MemoryId>>`), which capture models as `MirTy.recAdt`
/// with a `MirTy.recSelf` back edge. The negative case rejects a spec that
/// reads the `parent` field's offset 8 instead of `id`'s offset 0.
pub(crate) fn verifies_profile_v2_recursive_memory_id_and_rejects_wrong_field() {
    const MEMORY_ID_LIB: &str = include_str!("../fixtures/profile_v2_memory_id/lib.rs");
    const MEMORY_ID_SPEC: &str = include_str!("../fixtures/profile_v2_memory_id/Spec.lean");
    const MEMORY_ID_PROOF: &str = include_str!("../fixtures/profile_v2_memory_id/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), MEMORY_ID_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), MEMORY_ID_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), MEMORY_ID_PROOF).unwrap();
    let mut request = structs_request(
        &rust_dir,
        &lean_dir,
        "memory_id_demo",
        json!({"kind": "selected_unit", "roots": ["MemoryId::id"]}),
    );
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "memory-id-ok", &request);
    ok.expect_ok("selected_unit_verified");
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected verified receipt, got {:?}", ok.receipt);
    };
    assert_eq!(verified.configuration["panic"], "abort", "{:?}", verified.configuration);
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-memory-id-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    let identities: Vec<&str> = capture_json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap())
        .collect();
    assert_eq!(identities, vec!["rust-path-v1::MemoryId::id"], "{capture_json}");
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-memory-id-ok/capture/Captured.lean"))
            .unwrap();
    assert!(captured_lean.contains("MirTy.recAdt"), "{captured_lean}");
    assert!(captured_lean.contains("MirTy.recSelf"), "{captured_lean}");

    // Negative: `id` read at the `parent` field's offset 8 instead of the
    // offset 0 that `rustc` assigns to `id` after reordering the fields.
    let bad_offset = MEMORY_ID_SPEC.replace("pv.offsetBytes.toNat + 0", "pv.offsetBytes.toNat + 8");
    assert_ne!(bad_offset, MEMORY_ID_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_offset).unwrap();
    run_request(dir.path(), "memory-id-parent-offset", &request).expect_proof_failed();
}

/// Verifies Profile v2 construction of a self-recursive struct (an
/// `Rvalue.aggregateStruct` at its `MirTy.recAdt` type): `root` returns
/// `Node { id: 7, parent: None }`, whose `parent: Option<Box<Node>>` is the
/// closed back edge. The negative case rejects a spec that claims `id` is 8.
pub(crate) fn verifies_profile_v2_recursive_struct_aggregate_and_rejects_wrong_field() {
    const REC_STRUCT_LIB: &str = include_str!("../fixtures/profile_v2_rec_struct_aggregate/lib.rs");
    const REC_STRUCT_SPEC: &str =
        include_str!("../fixtures/profile_v2_rec_struct_aggregate/Spec.lean");
    const REC_STRUCT_PROOF: &str =
        include_str!("../fixtures/profile_v2_rec_struct_aggregate/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), REC_STRUCT_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), REC_STRUCT_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), REC_STRUCT_PROOF).unwrap();
    let mut request =
        structs_request(&rust_dir, &lean_dir, "rec_struct_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "rec-struct-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-rec-struct-ok/capture/Captured.lean"))
            .unwrap();
    // The recursive type is rendered once, as an `abbrev ty_<k>`, which the
    // aggregate names.
    for needle in [
        ": Trusted.MirAst.MirTy :=\n  (Trusted.MirAst.MirTy.recAdt",
        "Trusted.MirAst.Rvalue.aggregateStruct ty_",
        "Trusted.MirAst.MirTy.recSelf",
    ] {
        assert!(captured_lean.contains(needle), "missing {needle} in:\n{captured_lean}");
    }

    // Negative: claim `root` returns `id: 8`.
    let bad_spec = REC_STRUCT_SPEC.replacen("BitVec.ofNat 128 7", "BitVec.ofNat 128 8", 1);
    assert_ne!(bad_spec, REC_STRUCT_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "rec-struct-id-8", &request).expect_proof_failed();
}
