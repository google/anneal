// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Sharded `callNe`, `Default`/`PartialEq`/`Ordering`, payload and fieldless
//! enums, `?` (`Try::branch`), reference `PartialEq`, and moved-enum
//! discriminants.

use std::fs;

use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{run_request, structs_request};

const CALLNE_LIB: &str = include_str!("../fixtures/profile_v2_callne_shard/lib.rs");
const CALLNE_SPEC: &str = include_str!("../fixtures/profile_v2_callne_shard/Spec.lean");
const CALLNE_PROOF: &str = include_str!("../fixtures/profile_v2_callne_shard/Proof.lean");
const EQ_ORDERING_LIB: &str = include_str!("../fixtures/profile_v2_eq_ordering/lib.rs");
const EQ_ORDERING_SPEC: &str = include_str!("../fixtures/profile_v2_eq_ordering/Spec.lean");
const EQ_ORDERING_PROOF: &str = include_str!("../fixtures/profile_v2_eq_ordering/Proof.lean");

/// Verifies `tag_ne` (`x != y`, a `callNe` into `<Tag as PartialEq>::eq`) under
/// `CrateTheoremV2` in a crate whose 21 bodies exceed `shard_min_bodies`, so
/// capture shards it and reorders the bodies. The reorder must remap
/// `CallNe::eq_callee` as it remaps `Call::callee`. Otherwise `tag_ne` keeps
/// its pre-reorder callee index, which after the reorder names
/// `<Tag as AaaFake>::fake_eq` (always `false`), and `tag_ne(Tag::A, Tag::A)`
/// evaluates to `true`. A spec claiming that `tag_ne` returns variant equality
/// is rejected.
pub(crate) fn verifies_sharded_call_ne_binds_partial_eq_eq() {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), CALLNE_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), CALLNE_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), CALLNE_PROOF).unwrap();
    let request =
        structs_request(&rust_dir, &lean_dir, "profile_v2_callne_shard", json!({"kind": "crate"}));

    let ok = run_request(dir.path(), "callne-ok", &request);
    ok.expect_ok("crate_verified");
    let shards: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-callne-ok/capture/capture_shards.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(shards["total_bodies"], 21, "{shards}");
    assert!(shards["total_shards"].as_u64().is_some_and(|n| n > 1), "{shards}");

    // Negative: `tag_ne` claimed to return variant equality.
    let bad_eq = CALLNE_SPEC.replace("(!(Nat.beq x y))", "(Nat.beq x y)");
    assert_ne!(bad_eq, CALLNE_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_eq).unwrap();
    run_request(dir.path(), "callne-equality-claim", &request).expect_proof_failed();
}

/// Verifies `Default::default` (`u32`, `bool`), `<&u32 as PartialEq>::{eq,ne}`,
/// `<() as PartialEq>::{eq,ne}`, and `core::cmp::Ordering` aggregates under
/// `CrateTheoremV2` (`["propext"]`, zero taint), and confirms that mutating
/// the `cmp_u8` postcondition fails closed at audit.
pub(crate) fn verifies_profile_v2_default_partial_eq_and_ordering() {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), EQ_ORDERING_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), EQ_ORDERING_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), EQ_ORDERING_PROOF).unwrap();

    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "default_eq_ordering_demo",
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

    let ok = run_request(dir.path(), "default-eq-ordering-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let captured_lean = fs::read_to_string(
        dir.path().join("artifacts-default-eq-ordering-ok/capture/Captured.lean"),
    )
    .unwrap();
    for needle in [
        "CoreCallOp.defaultVal",
        "CoreCallOp.refIntPartialEq",
        "CoreCallOp.unitPartialEq",
        "Rvalue.aggregateOrdering",
    ] {
        assert!(captured_lean.contains(needle), "missing {needle:?} in:\n{captured_lean}");
    }

    // Negative: swap `.less` and `.greater` in `cmpU8Post`; proof must fail.
    let bad_spec = EQ_ORDERING_SPEC.replace("then .less", "then .greater");
    assert_ne!(bad_spec, EQ_ORDERING_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "default-eq-ordering-wrong-ordering", &request).expect_proof_failed();
}

/// Verifies Profile v2 payload enums (`MirTy.adtEnum`) under `CrateTheoremV2`
/// (`["propext"]`, zero taint): `checked` builds `Result<u32, E>` values with
/// `Rvalue::Aggregate` (`Err(E::Zero)`, `Err(E::TooBig(x))`, and `Ok(x + 1)`),
/// and `payload` reads them back through `Rvalue::Discriminant` and
/// `.downcast`/`.field` projections, where `Result<u32, E>` takes `rustc`'s
/// niche layout in `E`'s tag. The negative case rejects a spec that claims
/// `checked(0)` returns `Ok(1)`.
pub(crate) fn verifies_profile_v2_payload_enum_and_rejects_wrong_variant() {
    const PAYLOAD_ENUM_LIB: &str = include_str!("../fixtures/profile_v2_payload_enum/lib.rs");
    const PAYLOAD_ENUM_SPEC: &str = include_str!("../fixtures/profile_v2_payload_enum/Spec.lean");
    const PAYLOAD_ENUM_PROOF: &str = include_str!("../fixtures/profile_v2_payload_enum/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), PAYLOAD_ENUM_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), PAYLOAD_ENUM_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), PAYLOAD_ENUM_PROOF).unwrap();
    let mut request =
        structs_request(&rust_dir, &lean_dir, "payload_enum_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "payload-enum-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-payload-enum-ok/capture/capture.json")).unwrap(),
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
        vec!["rust-path-v1::checked", "rust-path-v1::payload"],
        "{capture_json}"
    );
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-payload-enum-ok/capture/Captured.lean"))
            .unwrap();
    for needle in [
        "Trusted.MirAst.MirTy.adtEnum",
        "Trusted.MirAst.AdtTagEncoding.direct",
        "Trusted.MirAst.AdtTagEncoding.niche",
        "Trusted.MirAst.Rvalue.aggregateAdtEnum",
        "Trusted.MirAst.Rvalue.discriminant",
        "Trusted.MirAst.ProjectionElem.downcast",
    ] {
        assert!(captured_lean.contains(needle), "missing {needle} in:\n{captured_lean}");
    }

    // Negative: claim `checked(0)` returns `Ok(1)` instead of `Err(E::Zero)`.
    let bad_spec = PAYLOAD_ENUM_SPEC.replacen(
        "-- `Err(E::Zero)`\n    .adtVal 1 (.tuple [.adtVal 0 (.tuple [])])",
        "-- `Err(E::Zero)`\n    .adtVal 0 (.tuple [u32Val (n + 1)])",
        1,
    );
    assert_ne!(bad_spec, PAYLOAD_ENUM_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "payload-enum-zero-ok", &request).expect_proof_failed();
}

/// Verifies `?` on `Result` and `Option` (`Try::branch` into a `ControlFlow`
/// and `FromResidual::from_residual` of the residual) under `CrateTheoremV2`:
/// `res` returns its `Result<u32, E>` argument, whether it continues on `Ok`
/// or breaks on either `Err` variant, and `opt` returns its `Option<u32>`
/// argument. The negative cases reject a spec that claims `res(Err(E::Zero))`
/// returns `Ok(0)`, and capture refuses `?` that converts the error type with
/// `From`.
pub(crate) fn verifies_profile_v2_question_mark_and_rejects_wrong_break() {
    const TRY_LIB: &str = include_str!("../fixtures/profile_v2_try/lib.rs");
    const TRY_SPEC: &str = include_str!("../fixtures/profile_v2_try/Spec.lean");
    const TRY_PROOF: &str = include_str!("../fixtures/profile_v2_try/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), TRY_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), TRY_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), TRY_PROOF).unwrap();
    let mut request = structs_request(&rust_dir, &lean_dir, "try_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "try-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-try-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    let identities: Vec<&str> = capture_json["program"]["bodies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|b| b["identity"].as_str().unwrap())
        .collect();
    assert_eq!(identities, vec!["rust-path-v1::res", "rust-path-v1::opt"], "{capture_json}");
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-try-ok/capture/Captured.lean")).unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.tryBranchResult",
        "Trusted.MirAst.CoreCallOp.fromResidualResult",
        "Trusted.MirAst.CoreCallOp.tryBranchOption",
        "Trusted.MirAst.CoreCallOp.fromResidualOption",
        "Trusted.MirAst.AdtTagEncoding.single",
        "Trusted.MirAst.MirTy.never",
    ] {
        assert!(captured_lean.contains(needle), "missing {needle} in:\n{captured_lean}");
    }

    // Negative: claim `res(Err(E::Zero))` returns `Ok(0)` instead of
    // `Err(E::Zero)`.
    let bad_spec = TRY_SPEC.replacen(
        "⟨.adtVal 1 (.tuple [.adtVal 0 (.tuple [])]), q.callerMem⟩",
        "⟨.adtVal 0 (.tuple [u32Val 0]), q.callerMem⟩",
        1,
    );
    assert_ne!(bad_spec, TRY_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "try-wrong-break", &request).expect_proof_failed();

    // Negative: `?` converting `u8` into `u16` with `From` is refused.
    fs::write(lean_dir.join("Spec.lean"), TRY_SPEC).unwrap();
    fs::write(
        rust_dir.join("lib.rs"),
        "#![no_std]\npub fn widen(r: Result<u8, u8>) -> Result<u8, u16> { Ok(r?) }\n",
    )
    .unwrap();
    run_request(dir.path(), "try-from", &request)
        .expect_capture_refused("with `From` is unsupported");
}

/// Verifies `a == b` on `&Digest` under `CrateTheoremV2`: the call of `core`'s
/// forwarding `impl PartialEq<&B> for &A` is captured as a `callVia`
/// (`refPartialEq`) of the derived `<Digest as PartialEq>::eq`, whose step
/// reads the borrowed arguments back out of the memory they were promoted to
/// and calls `eq` with them. The negative cases reject a spec that claims the
/// comparison is negated, and capture refuses comparing `&A` against `&B` for
/// distinct crate-local types.
pub(crate) fn verifies_profile_v2_reference_partial_eq_and_rejects_negation() {
    const REF_EQ_LIB: &str = include_str!("../fixtures/profile_v2_ref_eq/lib.rs");
    const REF_EQ_SPEC: &str = include_str!("../fixtures/profile_v2_ref_eq/Spec.lean");
    const REF_EQ_PROOF: &str = include_str!("../fixtures/profile_v2_ref_eq/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), REF_EQ_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), REF_EQ_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), REF_EQ_PROOF).unwrap();
    let request = structs_request(&rust_dir, &lean_dir, "ref_eq_demo", json!({"kind": "crate"}));

    let ok = run_request(dir.path(), "ref-eq-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-ref-eq-ok/capture/capture.json")).unwrap(),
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
        vec!["rust-path-v1::digests_same", "rust-path-v1::<Digest as core::cmp::PartialEq>::eq"],
        "{capture_json}"
    );
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-ref-eq-ok/capture/Captured.lean")).unwrap();
    assert!(
        captured_lean.contains("(Trusted.MirAst.CallVia.refPartialEq false)"),
        "{captured_lean}"
    );

    // Negative: claim `digests_same` returns whether the digests differ.
    let bad_spec = REF_EQ_SPEC.replacen(
        "(TerminalOut.returned ⟨.bool (arrayBytesEq a b), q.callerMem⟩)",
        "(TerminalOut.returned ⟨.bool (!(arrayBytesEq a b)), q.callerMem⟩)",
        1,
    );
    assert_ne!(bad_spec, REF_EQ_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "ref-eq-negated", &request).expect_proof_failed();

    // Negative: comparing `&A` against `&B` is refused.
    fs::write(lean_dir.join("Spec.lean"), REF_EQ_SPEC).unwrap();
    fs::write(
        rust_dir.join("lib.rs"),
        "pub struct A(pub u8);\n\
         pub struct B(pub u8);\n\
         impl PartialEq<B> for A { fn eq(&self, o: &B) -> bool { self.0 == o.0 } }\n\
         pub fn cross(a: &A, b: &B) -> bool { a == b }\n",
    )
    .unwrap();
    run_request(dir.path(), "ref-eq-cross", &request)
        .expect_capture_refused("PartialEq::eq on &A against &B is unsupported");
}

/// Verifies Profile v2 construction of crate-local fieldless enum variants
/// (`Rvalue.aggregateAdtEnum` at a `.enum` type): `make_bad` returns variant
/// `1` of a `#[repr(u8)]` enum with discriminants `[3, 7]`, and `make_only`
/// returns the only variant of a zero-sized enum. The negative case rejects a
/// spec that claims `make_bad` returns variant `0`.
pub(crate) fn verifies_profile_v2_fieldless_enum_and_rejects_wrong_variant() {
    const FIELDLESS_ENUM_LIB: &str = include_str!("../fixtures/profile_v2_fieldless_enum/lib.rs");
    const FIELDLESS_ENUM_SPEC: &str =
        include_str!("../fixtures/profile_v2_fieldless_enum/Spec.lean");
    const FIELDLESS_ENUM_PROOF: &str =
        include_str!("../fixtures/profile_v2_fieldless_enum/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), FIELDLESS_ENUM_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), FIELDLESS_ENUM_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), FIELDLESS_ENUM_PROOF).unwrap();
    let mut request =
        structs_request(&rust_dir, &lean_dir, "fieldless_enum_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "fieldless-enum-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-fieldless-enum-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-fieldless-enum-ok/capture/Captured.lean"))
            .unwrap();
    for needle in [
        // The enum type is named once (`abbrev ty_<k>`).
        "Trusted.MirAst.Rvalue.aggregateAdtEnum ty_",
        ": Trusted.MirAst.MirTy :=\n  (Trusted.MirAst.MirTy.enum {",
        "Trusted.MirAst.EnumTagRepr.zeroSized",
        "discriminants := [3, 7]",
    ] {
        assert!(captured_lean.contains(needle), "missing {needle} in:\n{captured_lean}");
    }

    // Negative: claim `make_bad` returns `Status::Good` (variant `0`).
    let bad_spec = FIELDLESS_ENUM_SPEC.replacen(
        "(TerminalOut.returned ⟨.enumVal ety 1, q.callerMem⟩)",
        "(TerminalOut.returned ⟨.enumVal ety 0, q.callerMem⟩)",
        1,
    );
    assert_ne!(bad_spec, FIELDLESS_ENUM_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "fieldless-enum-variant-0", &request).expect_proof_failed();
}

/// Verifies Profile v2 drop-elaboration `Rvalue.discriminant` on an immediate
/// `Option` or payload-enum local whose payload was already moved out via
/// `move ((_k as V).0)` (`LocalSlot.movedEnumDiscr`): `opt_box_unwrap` moves
/// `Box<u32>` out of `Option::Some` and then runs drop-elaboration
/// `discriminant(_1)`, and `res_box_try` runs `?` (`Try::branch`) on
/// `Result<Box<u32>, u8>`, moves the `Box<u32>` out of `ControlFlow::Continue`,
/// and then runs drop-elaboration `discriminant(_4)`. The negative case rejects
/// a spec claiming `opt_box_unwrap` returns `43`.
pub(crate) fn verifies_profile_v2_moved_enum_discr_and_rejects_wrong_return() {
    const MOVED_DISCR_LIB: &str = include_str!("../fixtures/profile_v2_moved_enum_discr/lib.rs");
    const MOVED_DISCR_SPEC: &str =
        include_str!("../fixtures/profile_v2_moved_enum_discr/Spec.lean");
    const MOVED_DISCR_PROOF: &str =
        include_str!("../fixtures/profile_v2_moved_enum_discr/Proof.lean");

    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();

    fs::write(rust_dir.join("lib.rs"), MOVED_DISCR_LIB).unwrap();
    fs::write(lean_dir.join("Spec.lean"), MOVED_DISCR_SPEC).unwrap();
    fs::write(lean_dir.join("Proof.lean"), MOVED_DISCR_PROOF).unwrap();
    let mut request =
        structs_request(&rust_dir, &lean_dir, "moved_enum_discr_demo", json!({"kind": "crate"}));
    request["compilation"]["panic"] = json!("abort");

    let ok = run_request(dir.path(), "moved-enum-discr-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-moved-enum-discr-ok/capture/capture.json")).unwrap(),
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
        vec!["rust-path-v1::opt_box_unwrap", "rust-path-v1::res_box_try"],
        "{capture_json}"
    );
    let captured_lean =
        fs::read_to_string(dir.path().join("artifacts-moved-enum-discr-ok/capture/Captured.lean"))
            .unwrap();
    for needle in [
        "Trusted.MirAst.CoreCallOp.boxNew",
        "Trusted.MirAst.CoreCallOp.tryBranchResult",
        "Trusted.MirAst.ProjectionElem.downcast",
        "Trusted.MirAst.Rvalue.discriminant",
    ] {
        assert!(captured_lean.contains(needle), "missing {needle} in:\n{captured_lean}");
    }

    // Negative: claim `opt_box_unwrap` returns `43`.
    let bad_spec = MOVED_DISCR_SPEC.replacen("BitVec.ofNat 128 42", "BitVec.ofNat 128 43", 1);
    assert_ne!(bad_spec, MOVED_DISCR_SPEC);
    fs::write(lean_dir.join("Spec.lean"), bad_spec).unwrap();
    run_request(dir.path(), "moved-enum-discr-wrong-ret", &request).expect_proof_failed();
}
