// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `Vec` and `Box` allocation contracts, drop glue, heap-field structs,
//! padded-enum `Vec` deref, and `<Box<[u8]> as Clone>::clone`.

use std::fs;

use anneal_testkit::VerifyReceipt;
use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{MIXED_REFS_AND_RAW_PTRS, run_request, structs_request};

const ALLOC_LIB: &str = include_str!("../fixtures/profile_v2_alloc/lib.rs");
const ALLOC_SPEC: &str = include_str!("../fixtures/profile_v2_alloc/Spec.lean");
const ALLOC_PROOF: &str = include_str!("../fixtures/profile_v2_alloc/Proof.lean");
const DROP_GLUE_LIB: &str = include_str!("../fixtures/profile_v2_drop_glue/lib.rs");
const DROP_GLUE_SPEC: &str = include_str!("../fixtures/profile_v2_drop_glue/Spec.lean");
const DROP_GLUE_PROOF: &str = include_str!("../fixtures/profile_v2_drop_glue/Proof.lean");

/// Verifies `Vec<u8>`, `Box<[u8]>`, and `Box<u64>` allocation contracts under
/// `CrateTheoremV2` with `"panic": "abort"` (`["propext"]`, zero taint),
/// including the heap buffers visible to `post` on return and
/// `push_one(&mut Vec<u8>)` over every valid caller `Vec` that cannot
/// overflow its capacity, and
/// confirms fail-closed rejections for both weakening `Vec::with_capacity`'s
/// `isize::MAX` bound and omitting `"panic": "abort"` (`--panic unwind`).
pub(crate) fn verifies_profile_v2_vec_and_box_contracts_and_rejects_missing_cap_bound() {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), ALLOC_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), ALLOC_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), ALLOC_PROOF).unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "alloc_demo",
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

    let ok = run_request(dir.path(), "alloc-ok", &request);
    ok.expect_ok("crate_verified");
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("alloc-ok: expected verified receipt, got {:?}", ok.receipt);
    };
    assert_eq!(verified.configuration["panic"], "abort", "{:?}", verified.configuration);
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-alloc-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    assert_eq!(capture_json["configuration"]["panic"], "abort", "{capture_json}");
    let identities: Vec<&str> = capture_json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap())
        .collect();
    assert_eq!(
        identities,
        vec![
            "rust-path-v1::vec_and_box_slice",
            "rust-path-v1::box_new_and_deref",
            "rust-path-v1::vec_with_cap_arg",
            "rust-path-v1::read_slice_and_box_len",
            "rust-path-v1::push_one",
        ],
        "{capture_json}"
    );
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-alloc-ok/capture/Captured.lean")).unwrap();
    assert!(captured_lean.contains("CastKind.boxAsRef"), "{captured_lean}");

    // Negative 7: weaken `vecWithCapSafety` to omit `< isizeMaxBytes`.
    // Because `vecWithCapPost` requires normal return
    // (`∃ out, BehaviorV2 ... (.returned out)`), an overflowing capacity
    // aborts under `--panic abort` instead of returning, so the weakened
    // specification is false under Profile v2.
    let bad_spec = ALLOC_SPEC.replace("capSv.bits.toNat < isizeMaxBytes", "True");
    assert_ne!(bad_spec, ALLOC_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "alloc-missing-cap-bound", &request).expect_proof_failed();

    // Negative 8: restore valid `Spec.lean`, omit `"panic": "abort"`
    // (`--panic unwind` default), and confirm fail-closed capture rejection.
    fs::write(lean_dir.join("Spec.lean"), ALLOC_SPEC).unwrap();
    let mut unwind_request = request.clone();
    unwind_request["compilation"].as_object_mut().unwrap().remove("panic");
    let unwind = run_request(dir.path(), "alloc-unwind-rejected", &unwind_request);
    assert!(
        !unwind.output.status.success(),
        "alloc-unwind-rejected must fail closed:\n{:?}\nstderr:\n{}",
        unwind.receipt,
        String::from_utf8_lossy(&unwind.output.stderr)
    );
    let VerifyReceipt::Failed(failure) = &unwind.receipt else {
        panic!("alloc-unwind-rejected must fail closed: {:?}", unwind.receipt);
    };
    assert_eq!(failure.schema_version, 3, "{failure:?}");
    assert_ne!(failure.status, "crate_verified", "{failure:?}");
    assert_eq!(failure.phase, "capture", "{failure:?}");

    // Negative 9: a function mixing `&[u8]` / `&Box<u64>` with a genuine
    // `*const u64` raw pointer still fails closed in capture.
    fs::write(
        rust_dir.join("lib.rs"),
        "pub fn mixed(s: &[u8], b: &Box<u64>) -> (usize, *const u64) {\n\
             (s.len(), &**b as *const u64)\n\
         }\n",
    )
    .unwrap();
    run_request(dir.path(), "alloc-mixed-raw-ptr-rejected", &request)
        .expect_capture_refused(MIXED_REFS_AND_RAW_PTRS);
}

/// Verifies heap-owning `Drop` glue: `vec_build_and_drop` allocates a `Vec<u8>`
/// buffer with `with_capacity(1)`, pushes into it, and drops it, so it returns
/// `1` with the caller's memory unchanged (the dropped buffer is freed and no
/// longer caller-visible). Negative cases reject a spec claiming the buffer
/// stays live after the drop, and capture refuses dropping a `Vec` whose
/// element type has a user `Drop` impl (`Vec` drop glue does not run
/// per-element user `Drop::drop`).
pub(crate) fn verifies_profile_v2_vec_drop_glue_and_rejects_live_buffer() {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), DROP_GLUE_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), DROP_GLUE_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), DROP_GLUE_PROOF).unwrap();
    let mut request =
        structs_request(&rust_dir, &lean_dir, "drop_glue_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "drop-glue-ok", &request);
    ok.expect_ok("crate_verified");
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-drop-glue-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    let body = &capture_json["program"]["bodies"][0];
    assert_eq!(body["identity"], "rust-path-v1::vec_build_and_drop", "{capture_json}");
    assert!(
        body["blocks"].as_array().unwrap().iter().any(|block| {
            block["terminator"]["kind"] == "drop"
                && block["terminator"]["place"] == json!({"local": 1, "projection": []})
        }),
        "{capture_json}"
    );

    // Negative 1: claim the heap buffer is still live and caller-visible after
    // the drop.
    let live_buffer = DROP_GLUE_SPEC.replace(
        "q.callerMem⟩)",
        "⟨q.callerMem.allocations ++ [⟨(entryMemoryWithCaller q.callerMem).nextAllocId, \
         0, .mut, [.init 9 none], true⟩]⟩⟩)",
    );
    assert_ne!(live_buffer, DROP_GLUE_SPEC);
    fs::write(lean_dir.join("Spec.lean"), live_buffer).unwrap();
    run_request(dir.path(), "drop-glue-live-buffer", &request).expect_proof_failed();
    fs::write(lean_dir.join("Spec.lean"), DROP_GLUE_SPEC).unwrap();

    // Negative 2: dropping a `Vec` whose element type has a user `Drop` impl
    // is refused in capture (`Vec` drop glue does not run per-element user
    // `Drop::drop`).
    fs::write(
        rust_dir.join("lib.rs"),
        "pub struct S(pub u8);\n\
         impl Drop for S { fn drop(&mut self) {} }\n\
         pub fn drop_vec_s(_v: Vec<S>) -> usize {\n    0\n}\n",
    )
    .unwrap();
    run_request(dir.path(), "drop-glue-drop-impl-refused", &request)
        .expect_capture_refused("Drop impl");
}

/// Verifies owned heap-field structs modeled on a Merkle-tree verifier's
/// `MerkleVerifier`, whose `Box<[Hash]>` field owns 32-byte data structs,
/// under `CrateTheoremV2` with `"panic": "abort"` (`["propext"]`, zero taint):
/// `hash_count` returns the boxed slice's length, `hashes` returns its data
/// pointer and length, `read_size` reads the field `rustc` reorders to offset
/// 16, and the derived `Hash::clone` copies the referenced `Hash`. Capture
/// promotes each projected box field's deref temporary to `CastKind.boxAsRef`.
/// Negative cases reject a spec claiming one more element than the box holds
/// and one reading `read_size` at its declaration-order offset 0.
pub(crate) fn verifies_profile_v2_heap_field_structs_and_rejects_wrong_len() {
    const HEAP_STRUCT_LIB: &str = include_str!("../fixtures/profile_v2_heap_struct/lib.rs");
    const HEAP_STRUCT_SPEC: &str = include_str!("../fixtures/profile_v2_heap_struct/Spec.lean");
    const HEAP_STRUCT_PROOF: &str = include_str!("../fixtures/profile_v2_heap_struct/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), HEAP_STRUCT_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), HEAP_STRUCT_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), HEAP_STRUCT_PROOF).unwrap();
    let mut request =
        structs_request(&rust_dir, &lean_dir, "heap_struct_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "heap-struct-ok", &request);
    ok.expect_ok("crate_verified");
    let VerifyReceipt::Verified(verified) = &ok.receipt else {
        panic!("expected verified receipt, got {:?}", ok.receipt);
    };
    assert_eq!(verified.configuration["panic"], "abort", "{:?}", verified.configuration);
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-heap-struct-ok/capture/capture.json")).unwrap(),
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
        vec![
            "rust-path-v1::Verifier::hash_count",
            "rust-path-v1::Verifier::hashes",
            "rust-path-v1::ReadSized::read_size",
            "rust-path-v1::ReadSized::hash_count",
            "rust-path-v1::<Hash as core::clone::Clone>::clone",
        ],
        "{capture_json}"
    );
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-heap-struct-ok/capture/Captured.lean"))
            .unwrap();
    assert!(captured_lean.contains("CastKind.boxAsRef"), "{captured_lean}");

    // Negative 1: `hash_count` claimed to return one more than the boxed
    // slice's length.
    let bad_len = HEAP_STRUCT_SPEC.replace("usizeVal len.toNat", "usizeVal (len.toNat + 1)");
    assert_ne!(bad_len, HEAP_STRUCT_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_len).unwrap();
    run_request(dir.path(), "heap-struct-wrong-len", &request).expect_proof_failed();

    // Negative 2: `read_size` read at its declaration-order offset 0 instead
    // of the offset 16 that `rustc` assigns after reordering the fields.
    let bad_offset =
        HEAP_STRUCT_SPEC.replace("self.offsetBytes.toNat + 16", "self.offsetBytes.toNat + 0");
    assert_ne!(bad_offset, HEAP_STRUCT_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_offset).unwrap();
    run_request(dir.path(), "heap-struct-declaration-order-offset", &request).expect_proof_failed();
}

/// Verifies `Vec::deref` (`CoreCallOp.vecDeref`) of a `&Vec<E>` whose payload
/// enum elements leave padding bytes (`enum E { A(u32), B(u16) }`) under
/// `CrateTheoremV2`: `count` returns the `Vec`'s length for every valid
/// argument, because a valid heap buffer of `E`s is a valid `&[E]` even when
/// the padding of its elements is uninitialized. The negative case rejects a
/// spec that claims `count` returns one more than the length.
pub(crate) fn verifies_profile_v2_vec_of_padded_enum_deref_and_rejects_wrong_len() {
    const VEC_ENUM_LIB: &str = include_str!("../fixtures/profile_v2_vec_enum/lib.rs");
    const VEC_ENUM_SPEC: &str = include_str!("../fixtures/profile_v2_vec_enum/Spec.lean");
    const VEC_ENUM_PROOF: &str = include_str!("../fixtures/profile_v2_vec_enum/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), VEC_ENUM_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), VEC_ENUM_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), VEC_ENUM_PROOF).unwrap();
    let mut request =
        structs_request(&rust_dir, &lean_dir, "vec_enum_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "vec-enum-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-vec-enum-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    let identities: Vec<&str> = capture_json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap())
        .collect();
    assert_eq!(identities, vec!["rust-path-v1::count"], "{capture_json}");
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-vec-enum-ok/capture/Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.MirTy.adtEnum",
        "Trusted.MirAst.CoreCallOp.vecDeref",
        "Trusted.MirAst.CoreCallOp.sliceLen",
    ] {
        assert!(captured_lean.contains(needle), "missing {needle} in:\n{captured_lean}");
    }

    // Negative: `count` claimed to return one more than the `Vec`'s length.
    let bad_len = VEC_ENUM_SPEC.replace("usizeVal len.toNat", "usizeVal (len.toNat + 1)");
    assert_ne!(bad_len, VEC_ENUM_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_len).unwrap();
    run_request(dir.path(), "vec-enum-wrong-len", &request).expect_proof_failed();
}

/// Verifies `<Box<W> as Clone>::clone` for a hand-written `Clone` on `W`
/// under `CrateTheoremV2`: the call is captured as a `callVia` (`boxClone`) of
/// `<W as Clone>::clone`, whose step allocates the box, runs `W::clone` on
/// the boxed value, and writes the result into the box, so `dup` returns a
/// fresh box holding a copy of the source bytes. The negative case rejects a
/// spec that claims the copy swaps two bytes.
pub(crate) fn verifies_profile_v2_box_clone_and_rejects_wrong_bytes() {
    const BOX_CLONE_LIB: &str = include_str!("../fixtures/profile_v2_box_clone/lib.rs");
    const BOX_CLONE_SPEC: &str = include_str!("../fixtures/profile_v2_box_clone/Spec.lean");
    const BOX_CLONE_PROOF: &str = include_str!("../fixtures/profile_v2_box_clone/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), BOX_CLONE_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), BOX_CLONE_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), BOX_CLONE_PROOF).unwrap();
    let request = structs_request(&rust_dir, &lean_dir, "box_clone_demo", json!({"kind": "crate"}));

    let ok = run_request(dir.path(), "box-clone-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-box-clone-ok/capture/Captured.lean"))
            .unwrap();
    assert!(captured_lean.contains("(Trusted.MirAst.CallVia.boxClone "), "{captured_lean}");

    // Negative: claim the copy swaps its first two bytes.
    let bad_spec = BOX_CLONE_SPEC.replacen(
        "[ .init x0 none, .init x1 none, .init x2 none",
        "[ .init x1 none, .init x0 none, .init x2 none",
        1,
    );
    assert_ne!(bad_spec, BOX_CLONE_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "box-clone-wrong-bytes", &request).expect_proof_failed();
}
