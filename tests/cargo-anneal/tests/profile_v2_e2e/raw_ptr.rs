// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Raw-pointer load/store verification, ref/raw-pointer mixing refusals, and
//! the bundled Profile v2 example asset.

use std::{fs, process::Command};

use serde_json::{Value, json};
use tempfile::TempDir;

use crate::common::{MIXED_REFS_AND_RAW_PTRS, run_request, shared_cache, tools};

const RAW_PTR_LIB: &str = include_str!("../fixtures/profile_v2_raw_ptr/lib.rs");
const RAW_PTR_SPEC: &str = include_str!("../fixtures/profile_v2_raw_ptr/Spec.lean");
const RAW_PTR_PROOF: &str = include_str!("../fixtures/profile_v2_raw_ptr/Proof.lean");

fn stage_raw_ptr_case(lib_src: &str, spec: &str) -> (TempDir, Value) {
    let dir = TempDir::new().unwrap();
    let rust_dir = dir.path().join("rust");
    let lean_dir = dir.path().join("lean");
    fs::create_dir_all(&rust_dir).unwrap();
    fs::create_dir_all(&lean_dir).unwrap();
    fs::write(rust_dir.join("lib.rs"), lib_src).unwrap();
    fs::write(lean_dir.join("Spec.lean"), spec).unwrap();
    fs::write(lean_dir.join("Proof.lean"), RAW_PTR_PROOF).unwrap();
    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": rust_dir.to_str().unwrap(),
            "crate_root": "lib.rs",
            "crate_name": "raw_ptr_demo",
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
                {"module": "Spec", "path": "Spec.lean",
                 "role": "specification"},
                {"module": "Proof", "path": "Proof.lean", "role": "proof"}
            ]
        }
    });
    (dir, request)
}

/// Verifies raw pointer `*const u32` load and `*mut u8` store updating
/// `out.callerMem` under `CrateTheoremV2`.
pub(crate) fn verifies_raw_pointer_load_and_store() {
    let (dir, request) = stage_raw_ptr_case(RAW_PTR_LIB, RAW_PTR_SPEC);
    let ok = run_request(dir.path(), "raw-ptr-ok", &request);
    ok.expect_ok("crate_verified");
    ok.expect_profile_v2_assumptions();
    let capture_json: Value = serde_json::from_slice(
        &fs::read(dir.path().join("artifacts-raw-ptr-ok/capture/capture.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(capture_json["program"]["mir_profile_version"], 2, "{capture_json}");

    // Default `--format human` (without `-v`) must disclose Profile v2's
    // entry-validity narrowing verbatim rather than collapsing it into a
    // baseline assumption count.
    let tools = tools();
    let cache = shared_cache();
    let mut human_cmd = Command::new(tools.cli.as_deref().expect("resolved cargo-anneal binary"));
    human_cmd
        .current_dir(dir.path())
        .env("HOME", cache.home_dir())
        .env("XDG_CACHE_HOME", cache.xdg_cache_home())
        .args(["verify", "--request"])
        .arg(dir.path().join("raw-ptr-ok.json"))
        .arg("--capture")
        .arg(tools.capture.as_deref().expect("resolved anneal-rustc-capture binary"))
        .arg("--lean")
        .arg(&tools.lean)
        .arg("--sysroot")
        .arg(&tools.sysroot);
    if let Some(pb) = &tools.prebuilt_dir {
        human_cmd.arg("--prebuilt-dir").arg(pb);
    }
    let human_out = human_cmd.output().expect("run default human-format Profile v2 verify");
    assert_eq!(
        human_out.status.code(),
        Some(0),
        "default human verify failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&human_out.stdout),
        String::from_utf8_lossy(&human_out.stderr),
    );
    let human_card = String::from_utf8_lossy(&human_out.stdout);
    assert!(human_card.contains("[STAGE 0 ALPHA -- EXPERIMENTAL]"), "{human_card}");
    assert!(
        human_card.contains("! CAVEAT   : experimental Profile v2 MIR semantics:")
            && human_card.contains(
                "results say nothing about calls that pass references to \
                 uninitialized, invalid, or dangling memory, or aliased owners"
            ),
        "default human card must disclose Profile v2 narrowing:\n{human_card}"
    );
}

/// Missing alignment precondition on `*const u32` must fail closed.
pub(crate) fn rejects_raw_pointer_load_missing_alignment() {
    let no_align = RAW_PTR_SPEC.replace("isAligned a pv.offsetBytes.toNat 2 = true ∧", "True ∧");
    assert_ne!(no_align, RAW_PTR_SPEC);
    let (dir, request) = stage_raw_ptr_case(RAW_PTR_LIB, &no_align);
    run_request(dir.path(), "raw-ptr-missing-align", &request).expect_proof_failed();
}

/// Missing non-null / live allocation precondition on `*const u32` must fail
/// closed.
pub(crate) fn rejects_raw_pointer_load_allowing_null() {
    let allow_null = RAW_PTR_SPEC.replacen("| none => False", "| none => True", 1);
    assert_ne!(allow_null, RAW_PTR_SPEC);
    let (dir, request) = stage_raw_ptr_case(RAW_PTR_LIB, &allow_null);
    run_request(dir.path(), "raw-ptr-allow-null", &request).expect_proof_failed();
}

/// Missing `.mut` precondition on `*mut u8` write must fail closed.
pub(crate) fn rejects_raw_pointer_store_without_mutability() {
    let no_mut = RAW_PTR_SPEC.replace("a.mutability = .mut ∧", "True ∧");
    assert_ne!(no_mut, RAW_PTR_SPEC);
    let (dir, request) = stage_raw_ptr_case(RAW_PTR_LIB, &no_mut);
    run_request(dir.path(), "raw-ptr-readonly-write", &request).expect_proof_failed();
}

/// `from_raw_parts` turns a `*const u8` into a `&[u8]`, so the body mixes
/// reference and raw-pointer locals and capture refuses it.
pub(crate) fn refuses_slice_from_raw_parts_mixing_refs_and_raw_ptrs() {
    let (dir, request) = stage_raw_ptr_case(
        "pub unsafe fn make_slice<'a>(p: *const u8, len: usize) -> &'a [u8] {\n\
             unsafe { core::slice::from_raw_parts(p, len) }\n\
         }\n",
        RAW_PTR_SPEC,
    );
    run_request(dir.path(), "slice-from-raw-parts-refused", &request)
        .expect_capture_refused(MIXED_REFS_AND_RAW_PTRS);
}

/// Returning a dangling stack reference `&*(&raw const x)` mixes reference
/// and raw-pointer locals and capture refuses it.
pub(crate) fn refuses_dangling_stack_ref_mixing_refs_and_raw_ptrs() {
    let (dir, request) = stage_raw_ptr_case(
        "pub unsafe fn dangling<'a>(x: u8) -> &'a u8 {\n\
             unsafe { &*(&raw const x) }\n\
         }\n",
        RAW_PTR_SPEC,
    );
    run_request(dir.path(), "dangling-stack-ref-refused", &request)
        .expect_capture_refused(MIXED_REFS_AND_RAW_PTRS);
}

/// Casting `&raw const x as *mut u32` would let the body write to the
/// immutable binding `x`, which Profile v2 cannot detect, so capture refuses
/// the cast.
pub(crate) fn refuses_const_to_mut_raw_ptr_cast() {
    let (dir, request) = stage_raw_ptr_case(
        "pub fn write_via_const() -> u32 {\n\
             let x: u32 = 1;\n\
             let p = &raw const x as *mut u32;\n\
             unsafe { *p = 2 };\n\
             x\n\
         }\n",
        RAW_PTR_SPEC,
    );
    run_request(dir.path(), "write-via-const-refused", &request)
        .expect_capture_refused("`*const T` to `*mut T`");
}

/// Verifies the bundled `cargo anneal skill --example --profile v2` assets
/// (`assets/profile_v2/*`) end-to-end through `cargo-anneal verify`.
pub(crate) fn verifies_bundled_profile_v2_example() {
    const BUNDLED_LIB: &str =
        include_str!("../../../../trusted/cargo-anneal/assets/profile_v2/lib.rs");
    const BUNDLED_REQ: &str =
        include_str!("../../../../trusted/cargo-anneal/assets/profile_v2/request.json");
    const BUNDLED_SPEC: &str =
        include_str!("../../../../trusted/cargo-anneal/assets/profile_v2/Spec.lean");
    const BUNDLED_PROOF: &str =
        include_str!("../../../../trusted/cargo-anneal/assets/profile_v2/Proof.lean");

    let dir = TempDir::new().unwrap();
    fs::write(dir.path().join("lib.rs"), BUNDLED_LIB).unwrap();
    fs::write(dir.path().join("Spec.lean"), BUNDLED_SPEC).unwrap();
    fs::write(dir.path().join("Proof.lean"), BUNDLED_PROOF).unwrap();
    let request: Value = serde_json::from_str(BUNDLED_REQ).unwrap();
    let ok = run_request(dir.path(), "bundled-profile-v2", &request);
    ok.expect_ok("selected_unit_verified");
    ok.expect_profile_v2_assumptions();
}
