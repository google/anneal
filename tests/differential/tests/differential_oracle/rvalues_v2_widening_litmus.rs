// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live three-way Miri / Lean `decide +kernel` / `anneal-mir-eval` differential
//! probes covering:
//! 1. `CastKind::PtrToPtr` across distinct admitted sized slice element types
//!    (`*const [u8] as *const [u16]`, `*mut [u16] as *const [u8]`,
//!    `*mut [u8] as *mut [u16]`), verifying raw slice length metadata `len` is
//!    preserved verbatim without rescaling by element size ratio.
//! 2. `BinOp::Offset` with unsigned `usize` RHS (`core::intrinsics::offset`),
//!    covering in-bounds, one-past-the-end, zero-sized `usize::MAX`, OOB UB,
//!    and `count * elem_size >= 2^63` overflow UB.
//! 3. `BinOp::ShlUnchecked` and `BinOp::ShrUnchecked` captured in Profile v1,
//!    covering valid shifts (including mixed widths and signed arithmetic
//!    right shifts), `rhs >= BITS` UB, and signed negative `rhs` UB.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery, LeanScalarVal,
        LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    mir_eval_runner::parse_mir_eval_output,
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::{Value, json};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, DEFAULT_FUEL, LiveV2Env, canonical_mir_value, le_bytes_with_prov,
    mk_miri_case, observed_to_leg, ptr_arg, render_lean_query_literal, scalar_val, width_str,
};

const SLICE_CAST_V2_SRC: &str = r#"
pub unsafe fn slice_u8_to_u16_read_idx(p: *const [u8], idx: usize) -> u16 {
    let q = p as *const [u16];
    unsafe { (*q)[idx] }
}
pub unsafe fn slice_mut_u16_to_const_u8_read_idx(p: *mut [u16], idx: usize) -> u8 {
    let q = p as *const [u8];
    unsafe { (*q)[idx] }
}
pub unsafe fn slice_mut_u8_to_mut_u16_write_read(p: *mut [u8], val: u16) -> u16 {
    let q = p as *mut [u16];
    unsafe {
        (*q)[1] = val;
        (*q)[1]
    }
}
pub unsafe fn slice_u8_to_u16_to_thin_u8(p: *const [u8]) -> u8 {
    let q = p as *const [u16];
    let r = q as *const u8;
    unsafe { *r }
}
pub fn slice_u8_to_u16_ret(p: *const [u8]) -> *const [u16] {
    p as *const [u16]
}
pub fn slice_mut_u16_to_const_u8_ret(p: *mut [u16]) -> *const [u8] {
    p as *const [u8]
}
"#;

// `core::intrinsics::offset` requires `#![feature(intrinsics)]`, while
// `--stdlib-crate=core` admits only Profile v1 bodies; end-to-end `rustc` MIR
// extraction and `ir::Program::try_new` admission of
// `BinOp::Offset(..., usize)` up to that policy gate is covered in
// `typed_capture.rs`, and the three-way runtime semantics below compare live
// Miri `core::intrinsics::offset` against the matching Profile v2 Lean and
// `anneal-mir-eval` MIR bodies.
const OFFSET_USIZE_ENTRIES_LEAN: &str = r#"
import Trusted.MirAst
import Trusted.MirModel

open Trusted.MirAst

private def offU8Ty : MirTy := .int .i8 false
private def offU16Ty : MirTy := .int .i16 false
private def offUsizeTy : MirTy := .int .isize false
private def offPtrU16Ty : MirTy := .rawPtr .shared offU16Ty
private def offPtrUnitTy : MirTy := .rawPtr .shared .unit

private def body_offset_usize_u16_read : Body := {
  argumentCount := 2
  locals := [offU16Ty, offPtrU16Ty, offUsizeTy, offPtrU16Ty]
  isUnsafe := true
  identity := "rust-path-v1::offset_usize_u16_read"
  basicBlocks := [{
    statements := [
      .storageLive 3,
      .assign ⟨3, []⟩ (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
      .assign ⟨0, []⟩ (.use (.copy ⟨3, [.deref]⟩)),
      .storageDead 3
    ]
    terminator := .return_
    cleanup := false
  }]
}

private def body_offset_usize_u16_only : Body := {
  argumentCount := 2
  locals := [offU8Ty, offPtrU16Ty, offUsizeTy, offPtrU16Ty]
  isUnsafe := true
  identity := "rust-path-v1::offset_usize_u16_only"
  basicBlocks := [{
    statements := [
      .storageLive 3,
      .assign ⟨3, []⟩ (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
      .assign ⟨0, []⟩ (.use (.constant ⟨offU8Ty, .scalar (BitVec.ofNat 128 1)⟩)),
      .storageDead 3
    ]
    terminator := .return_
    cleanup := false
  }]
}

private def body_offset_usize_zst_max : Body := {
  argumentCount := 2
  locals := [offU8Ty, offPtrUnitTy, offUsizeTy, offPtrUnitTy]
  isUnsafe := true
  identity := "rust-path-v1::offset_usize_zst_max"
  basicBlocks := [{
    statements := [
      .storageLive 3,
      .assign ⟨3, []⟩ (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨2, []⟩)),
      .assign ⟨0, []⟩ (.use (.constant ⟨offU8Ty, .scalar (BitVec.ofNat 128 1)⟩)),
      .storageDead 3
    ]
    terminator := .return_
    cleanup := false
  }]
}

private def offsetProgramBase : Program := {
  scope := .unit
  pointerWidthBits := 64
  mirProfileVersion := 2
  bodies := [
    body_offset_usize_u16_read,
    body_offset_usize_u16_only,
    body_offset_usize_zst_max
  ]
}

def prog_offset_usize_u16_read : Program := { offsetProgramBase with entryDefId := 0 }
def prog_offset_usize_u16_only : Program := { offsetProgramBase with entryDefId := 1 }
def prog_offset_usize_zst_max : Program := { offsetProgramBase with entryDefId := 2 }
"#;

const OFFSET_USIZE_CAPTURE_JSON: &str = r#"{
  "scope": { "kind": "selected_unit", "roots": [] },
  "pointer_width_bits": 64,
  "mir_profile_version": 2,
  "bodies": [
    {
      "arg_count": 2,
      "is_unsafe": true,
      "identity": "rust-path-v1::offset_usize_u16_read",
      "local_tys": [
        { "kind": "int", "width": "i16", "signed": false },
        { "kind": "raw_ptr", "mutability": "shared", "pointee": { "kind": "int", "width": "i16", "signed": false } },
        { "kind": "int", "width": "isize", "signed": false },
        { "kind": "raw_ptr", "mutability": "shared", "pointee": { "kind": "int", "width": "i16", "signed": false } }
      ],
      "blocks": [
        {
          "statements": [
            { "kind": "storage_live", "local": 3 },
            {
              "kind": "assign",
              "local": 3,
              "value": {
                "kind": "binary",
                "op": "offset",
                "left": { "kind": "copy", "local": 1 },
                "right": { "kind": "copy", "local": 2 }
              }
            },
            {
              "kind": "assign",
              "local": 0,
              "value": {
                "kind": "use",
                "operand": {
                  "kind": "copy_place",
                  "place": { "local": 3, "projection": [{ "kind": "deref" }] }
                },
                "with_retag": false
              }
            },
            { "kind": "storage_dead", "local": 3 }
          ],
          "terminator": { "kind": "ret" }
        }
      ]
    },
    {
      "arg_count": 2,
      "is_unsafe": true,
      "identity": "rust-path-v1::offset_usize_u16_only",
      "local_tys": [
        { "kind": "int", "width": "i8", "signed": false },
        { "kind": "raw_ptr", "mutability": "shared", "pointee": { "kind": "int", "width": "i16", "signed": false } },
        { "kind": "int", "width": "isize", "signed": false },
        { "kind": "raw_ptr", "mutability": "shared", "pointee": { "kind": "int", "width": "i16", "signed": false } }
      ],
      "blocks": [
        {
          "statements": [
            { "kind": "storage_live", "local": 3 },
            {
              "kind": "assign",
              "local": 3,
              "value": {
                "kind": "binary",
                "op": "offset",
                "left": { "kind": "copy", "local": 1 },
                "right": { "kind": "copy", "local": 2 }
              }
            },
            {
              "kind": "assign",
              "local": 0,
              "value": {
                "kind": "use",
                "operand": {
                  "kind": "constant",
                  "ty": { "kind": "int", "width": "i8", "signed": false },
                  "lit": { "kind": "scalar", "bits": "1" }
                },
                "with_retag": false
              }
            },
            { "kind": "storage_dead", "local": 3 }
          ],
          "terminator": { "kind": "ret" }
        }
      ]
    },
    {
      "arg_count": 2,
      "is_unsafe": true,
      "identity": "rust-path-v1::offset_usize_zst_max",
      "local_tys": [
        { "kind": "int", "width": "i8", "signed": false },
        { "kind": "raw_ptr", "mutability": "shared", "pointee": { "kind": "unit" } },
        { "kind": "int", "width": "isize", "signed": false },
        { "kind": "raw_ptr", "mutability": "shared", "pointee": { "kind": "unit" } }
      ],
      "blocks": [
        {
          "statements": [
            { "kind": "storage_live", "local": 3 },
            {
              "kind": "assign",
              "local": 3,
              "value": {
                "kind": "binary",
                "op": "offset",
                "left": { "kind": "copy", "local": 1 },
                "right": { "kind": "copy", "local": 2 }
              }
            },
            {
              "kind": "assign",
              "local": 0,
              "value": {
                "kind": "use",
                "operand": {
                  "kind": "constant",
                  "ty": { "kind": "int", "width": "i8", "signed": false },
                  "lit": { "kind": "scalar", "bits": "1" }
                },
                "with_retag": false
              }
            },
            { "kind": "storage_dead", "local": 3 }
          ],
          "terminator": { "kind": "ret" }
        }
      ]
    }
  ]
}"#;

const UNCHECKED_SHIFTS_CORE_SRC: &str = r#"
#![feature(no_core, lang_items, intrinsics)]
#![allow(internal_features)]
#![no_core]

#[lang = "pointee_sized"]
pub trait PointeeSized {}
#[lang = "meta_sized"]
pub trait MetaSized: PointeeSized {}
#[lang = "sized"]
pub trait Sized: MetaSized {}
#[lang = "copy"]
pub trait Copy {}

impl Copy for u8 {}
impl Copy for i8 {}
impl Copy for u32 {}
impl Copy for i32 {}

#[rustc_intrinsic]
pub unsafe fn unchecked_shl<T: Copy, U: Copy>(x: T, y: U) -> T;
#[rustc_intrinsic]
pub unsafe fn unchecked_shr<T: Copy, U: Copy>(x: T, y: U) -> T;

pub unsafe fn shl_u32_u32(a: u32, b: u32) -> u32 {
    unsafe { unchecked_shl(a, b) }
}
pub unsafe fn shl_u32_i8(a: u32, b: i8) -> u32 {
    unsafe { unchecked_shl(a, b) }
}
pub unsafe fn shr_i32_u8(a: i32, b: u8) -> i32 {
    unsafe { unchecked_shr(a, b) }
}
pub unsafe fn shr_u32_i8(a: u32, b: i8) -> u32 {
    unsafe { unchecked_shr(a, b) }
}
"#;

const WIDENING_MIRI_SRC: &str = r#"
#![feature(core_intrinsics)]
#![allow(internal_features)]

#[repr(align(2))]
struct Aligned4([u8; 4]);

pub fn miri_slice_u8_to_u16_idx0_ok() -> u16 {
    let buf = Aligned4([0x11, 0x22, 0x33, 0x44]);
    let p: *const [u8] = &raw const buf.0 as *const [u8];
    let q = p as *const [u16];
    unsafe { (*q)[0] }
}
pub fn miri_slice_u8_to_u16_idx1_ok() -> u16 {
    let buf = Aligned4([0x11, 0x22, 0x33, 0x44]);
    let p: *const [u8] = &raw const buf.0 as *const [u8];
    let q = p as *const [u16];
    unsafe { (*q)[1] }
}
pub fn miri_slice_u8_to_u16_idx2_oob_ub() -> u16 {
    let buf = Aligned4([0x11, 0x22, 0x33, 0x44]);
    let p: *const [u8] = &raw const buf.0 as *const [u8];
    let q = p as *const [u16];
    // Raw `len` stays 4 (not rescaled to 2), so `2 < 4` passes bounds check
    // and dereferencing element 2 reads out of bounds (UB).
    unsafe { (*q)[2] }
}
pub fn miri_slice_u8_to_u16_preserves_raw_len() -> usize {
    let buf = Aligned4([0x11, 0x22, 0x33, 0x44]);
    let p: *const [u8] = &raw const buf.0 as *const [u8];
    let q = p as *const [u16];
    q.len()
}
pub fn miri_slice_mut_u16_to_const_u8_idx1_ok() -> u8 {
    let mut buf: [u16; 2] = [0x2211, 0x4433];
    let p: *mut [u16] = &raw mut buf as *mut [u16];
    let q = p as *const [u8];
    unsafe { (*q)[1] }
}
pub fn miri_slice_mut_u16_to_const_u8_preserves_raw_len() -> usize {
    let mut buf: [u16; 2] = [0x2211, 0x4433];
    let p: *mut [u16] = &raw mut buf as *mut [u16];
    let q = p as *const [u8];
    q.len()
}
pub fn miri_slice_mut_u8_to_mut_u16_write_read_ok() -> u16 {
    let mut buf: [u16; 2] = [0, 0];
    let p: *mut [u8] = (&raw mut buf as *mut [u16]) as *mut [u8];
    let q = p as *mut [u16];
    unsafe {
        (*q)[1] = 0xCAFE;
        (*q)[1]
    }
}
pub fn miri_slice_u8_to_u16_to_thin_u8_ok() -> u8 {
    let buf = Aligned4([0x11, 0x22, 0x33, 0x44]);
    let p: *const [u8] = &raw const buf.0 as *const [u8];
    let q = p as *const [u16];
    let r = q as *const u8;
    unsafe { *r }
}

pub fn miri_offset_usize_inbounds_ok() -> u16 {
    let arr: [u16; 2] = [0x2211, 0x4433];
    let q = unsafe { core::intrinsics::offset(arr.as_ptr(), 1usize) };
    unsafe { *q }
}
pub fn miri_offset_usize_one_past_end_ok() -> u8 {
    let arr: [u16; 2] = [0x2211, 0x4433];
    let p = unsafe { core::intrinsics::offset(arr.as_ptr(), 2usize) };
    core::hint::black_box(p);
    1
}
pub fn miri_offset_usize_oob_ub() -> u8 {
    let arr: [u16; 2] = [0x2211, 0x4433];
    let p = unsafe { core::intrinsics::offset(arr.as_ptr(), 3usize) };
    core::hint::black_box(p);
    1
}
pub fn miri_offset_usize_overflow_isize_max_ub() -> u8 {
    let arr: [u16; 2] = [0x2211, 0x4433];
    let p = unsafe { core::intrinsics::offset(arr.as_ptr(), 1usize << 62) };
    core::hint::black_box(p);
    1
}
pub fn miri_offset_usize_zst_max_ok() -> u8 {
    let unit = ();
    let p: *const () = &raw const unit;
    let q = unsafe { core::intrinsics::offset(p, usize::MAX) };
    core::hint::black_box(q);
    1
}

pub fn miri_shl_u32_u32_valid_ok() -> u32 {
    unsafe { core::intrinsics::unchecked_shl(1u32, 31u32) }
}
pub fn miri_shl_u32_u32_ge_bits_ub() -> u32 {
    unsafe { core::intrinsics::unchecked_shl(1u32, 32u32) }
}
pub fn miri_shl_u32_i8_valid_ok() -> u32 {
    unsafe { core::intrinsics::unchecked_shl(3u32, 4i8) }
}
pub fn miri_shl_u32_i8_neg_ub() -> u32 {
    unsafe { core::intrinsics::unchecked_shl(3u32, -1i8) }
}
pub fn miri_shr_i32_u8_arith_ok() -> i32 {
    unsafe { core::intrinsics::unchecked_shr(-16i32, 2u8) }
}
pub fn miri_shr_i32_u8_ge_bits_ub() -> i32 {
    unsafe { core::intrinsics::unchecked_shr(-16i32, 32u8) }
}
pub fn miri_shr_u32_i8_valid_ok() -> u32 {
    unsafe { core::intrinsics::unchecked_shr(0x8000_0000u32, 31i8) }
}
pub fn miri_shr_u32_i8_neg_ub() -> u32 {
    unsafe { core::intrinsics::unchecked_shr(0x8000_0000u32, -1i8) }
}
"#;

const EXTRA_LEAN_HELPERS: &str = "\
private noncomputable def isSignedScalar (w : IntWidth) (bits : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isSlicePtr (aid off len : Nat) :
    Option (StepResult State TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .slicePtr p l =>
      (match p.allocId with | some a => Nat.beq a aid | none => false) &&
        Nat.beq p.offsetBytes.toNat off && Nat.beq l.toNat len
    | _ => false
  | _ => false

private noncomputable def execProgV1 :
    Nat → Program → State → Option (StepResult State TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStep p 0 s with
    | .step s' => execProgV1 n p s'
    | other => some other

private noncomputable def runCaseV1 (p : Program) (q : Query) :
    Option (StepResult State TerminalOut) :=
  match Trusted.MirSemantics.getElem? p.bodies p.entryDefId with
  | none => some (.fault .unsupported)
  | some body =>
    if !BodyStaticAdmitted p body then some (.fault .unsupported)
    else match initState p { args := q.args } with
    | .error k => some (.fault k)
    | .ok s0 => execProgV1 256 p s0
";

struct CompiledCoreCapture {
    capture_json: PathBuf,
    lean_path: String,
    body_ids_by_fn: BTreeMap<String, usize>,
}

fn capture_and_compile_stdlib_core(
    env: &LiveV2Env,
    work_dir: &Path,
    tag: &str,
    source_abs: &Path,
    selected_fns: &[&str],
    expected_profile_version: u64,
) -> CompiledCoreCapture {
    let out_dir = work_dir.join(format!("cap_{tag}"));
    let mut cmd = Command::new(&env.lean_session.capture_bin);
    cmd.arg("capture")
        .arg("--crate-root")
        .arg(source_abs)
        .arg("--crate-name")
        .arg("core")
        .arg("--stdlib-crate=core")
        .arg("--target")
        .arg("x86_64-unknown-linux-gnu")
        .arg("--panic")
        .arg("abort")
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("--sysroot")
        .arg(&env.lean_session.rust_sysroot)
        .arg("--source-file")
        .arg(source_abs)
        .env("PATH", &env.lean_session.child_path);
    if !env.lean_session.ld_library_path.is_empty() {
        cmd.env("LD_LIBRARY_PATH", &env.lean_session.ld_library_path);
    }
    for func in selected_fns {
        cmd.arg("--select").arg(func);
    }
    let out = cmd.current_dir(work_dir).output().expect("spawn anneal-rustc-capture");
    assert!(
        out.status.success(),
        "stdlib-core capture {tag} failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let status_json: Value = serde_json::from_slice(&out.stdout).expect("parse capture JSON");
    assert_eq!(status_json["status"], "captured", "{status_json}");

    let capture_json = PathBuf::from(status_json["capture"].as_str().expect("capture JSON path"));
    let captured_lean = PathBuf::from(status_json["lean"].as_str().expect("captured Lean path"));
    let cap_out_dir = captured_lean.parent().expect("captured Lean parent").to_path_buf();

    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    assert_eq!(
        cap_doc["program"]["mir_profile_version"], expected_profile_version,
        "unexpected mir_profile_version for {tag}"
    );

    let mut body_ids_by_fn = BTreeMap::new();
    for (idx, body) in
        cap_doc["program"]["bodies"].as_array().expect("bodies array").iter().enumerate()
    {
        let ident = body["identity"].as_str().expect("body identity");
        if let Some(short) = ident.rsplit("::").next() {
            body_ids_by_fn.insert(short.to_owned(), idx);
        }
    }
    for func in selected_fns {
        assert!(body_ids_by_fn.contains_key(*func), "missing {func}: {body_ids_by_fn:?}");
    }

    let olean_dir = work_dir.join(format!("olean_{tag}"));
    fs::create_dir_all(&olean_dir).expect("create olean dir");
    let lean_path = self_lean_path(env, &olean_dir);

    let shard_dir = cap_out_dir.join("Captured");
    if shard_dir.is_dir() {
        let mut shards: Vec<PathBuf> = fs::read_dir(&shard_dir)
            .expect("read Captured shard dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("lean"))
            .collect();
        shards.sort();
        for shard in shards {
            let stem = shard.file_stem().expect("shard stem").to_string_lossy();
            let shard_olean = olean_dir.join("Captured").join(format!("{stem}.olean"));
            env.compile_lean_to_olean(work_dir, &cap_out_dir, &lean_path, &shard, &shard_olean);
        }
    }
    env.compile_lean_to_olean(
        work_dir,
        &cap_out_dir,
        &lean_path,
        &captured_lean,
        &olean_dir.join("Captured.olean"),
    );

    let entries_lean = cap_out_dir.join("Entries.lean");
    let mut entries_src = String::from("import Captured\n\n");
    for (name, body_id) in &body_ids_by_fn {
        entries_src.push_str(&format!(
            "def prog_{name} : Trusted.MirAst.Program :=\n\
             \x20 {{ Captured.program with entryDefId := {body_id} }}\n\n"
        ));
    }
    fs::write(&entries_lean, entries_src).expect("write Entries.lean");
    env.compile_lean_to_olean(
        work_dir,
        &cap_out_dir,
        &lean_path,
        &entries_lean,
        &olean_dir.join("Entries.olean"),
    );

    CompiledCoreCapture { capture_json, lean_path, body_ids_by_fn }
}

fn self_lean_path(env: &LiveV2Env, olean_dir: &Path) -> String {
    env.lean_session.lean_path_with(Some(olean_dir)).expect("build LEAN_PATH")
}

fn q(args: Vec<LeanVal>, caller_mem: Vec<LeanAllocation>) -> LeanQuery {
    LeanQuery { args, caller_mem }
}

fn slice_arg(alloc_id: Option<u64>, offset_bytes: u64, len: u64) -> LeanVal {
    LeanVal::SlicePtr {
        ptr: LeanPtrVal { alloc_id, offset_bytes, width: LeanIntWidth::Isize },
        len,
    }
}

fn signed_scalar(width: LeanIntWidth, bits: u128) -> LeanVal {
    LeanVal::Scalar(LeanScalarVal { width, signed: true, bits })
}

fn plain_alloc(
    id: u64,
    align_log2: u32,
    mutability: LeanMutability,
    bytes: &[u8],
) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2,
        mutability,
        bytes: le_bytes_with_prov(bytes, None),
        live: true,
    }
}

fn run_mir_eval_query_v1(
    env: &LiveV2Env,
    work_dir: &Path,
    capture_json: &Path,
    body_id: usize,
    query: &LeanQuery,
) -> Option<LegOutcome> {
    let eval_bin = env.mir_eval.as_ref()?;
    let args: Vec<Value> = query
        .args
        .iter()
        .map(|v| match v {
            LeanVal::Scalar(s) => json!({
                "kind": "scalar",
                "value": {
                    "width": width_str(s.width).1,
                    "signed": s.signed,
                    "bits": s.bits.to_string(),
                }
            }),
            other => panic!("unexpected non-scalar arg for Profile v1 query: {other:?}"),
        })
        .collect();
    let query_file = work_dir.join(format!("query_v1_b{body_id}.json"));
    fs::write(
        &query_file,
        serde_json::to_vec_pretty(&json!({ "args": args, "caller_mem": { "allocations": [] } }))
            .expect("serialize v1 mir-eval query"),
    )
    .expect("write v1 mir-eval query JSON");

    let out = Command::new(&eval_bin.path)
        .args(["eval"])
        .arg(capture_json)
        .args(["--body", &body_id.to_string(), "--query"])
        .arg(&query_file)
        .args(["--fuel", &DEFAULT_FUEL.to_string(), "--panic", "abort", "--json"])
        .output()
        .expect("run anneal-mir-eval (Profile v1)");
    let obs = parse_mir_eval_output(
        out.status.code(),
        &String::from_utf8_lossy(&out.stdout),
        &String::from_utf8_lossy(&out.stderr),
    );
    Some(observed_to_leg(&obs))
}

#[derive(Clone, Copy)]
enum ExpKind {
    Unsigned(LeanIntWidth, IntKind, u128),
    Signed(LeanIntWidth, IntKind, u128),
    Ub,
}

pub(super) fn rvalues_v2_widening_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-rvalues-v2-widening-")
        .tempdir()
        .expect("create rvalues_v2_widening differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    let slice_dir = work_dir.join("slice_cast");
    let offset_dir = work_dir.join("offset_usize");
    let shift_dir = work_dir.join("unchecked_shifts");
    for d in [&slice_dir, &offset_dir, &shift_dir] {
        fs::create_dir_all(d).expect("create probe dir");
    }

    let slice_src = slice_dir.join("slice_cast.rs");
    fs::write(&slice_src, SLICE_CAST_V2_SRC).expect("write slice_cast.rs");
    let slice_fns = [
        "slice_u8_to_u16_read_idx",
        "slice_mut_u16_to_const_u8_read_idx",
        "slice_mut_u8_to_mut_u16_write_read",
        "slice_u8_to_u16_to_thin_u8",
        "slice_u8_to_u16_ret",
        "slice_mut_u16_to_const_u8_ret",
    ];
    let compiled_slice =
        env.capture_and_compile_v2(&slice_dir, "slice_cast_v2", &slice_src, &slice_fns);

    let offset_entries_lean = offset_dir.join("Entries.lean");
    fs::write(&offset_entries_lean, OFFSET_USIZE_ENTRIES_LEAN).expect("write offset Entries.lean");
    let offset_olean_dir = offset_dir.join("olean_offset_usize");
    fs::create_dir_all(&offset_olean_dir).expect("create offset olean dir");
    let offset_lean_path = self_lean_path(&env, &offset_olean_dir);
    env.compile_lean_to_olean(
        &offset_dir,
        &offset_dir,
        &offset_lean_path,
        &offset_entries_lean,
        &offset_olean_dir.join("Entries.olean"),
    );
    let offset_capture_json = offset_dir.join("capture_offset.json");
    fs::write(&offset_capture_json, OFFSET_USIZE_CAPTURE_JSON).expect("write capture_offset.json");
    let offset_body_ids: BTreeMap<String, usize> = BTreeMap::from([
        ("offset_usize_u16_read".to_owned(), 0),
        ("offset_usize_u16_only".to_owned(), 1),
        ("offset_usize_zst_max".to_owned(), 2),
    ]);
    let compiled_offset = CompiledCoreCapture {
        capture_json: offset_capture_json,
        lean_path: offset_lean_path,
        body_ids_by_fn: offset_body_ids,
    };

    let shift_src = shift_dir.join("unchecked_shifts.rs");
    fs::write(&shift_src, UNCHECKED_SHIFTS_CORE_SRC).expect("write unchecked_shifts.rs");
    let compiled_shifts = capture_and_compile_stdlib_core(
        &env,
        &shift_dir,
        "unchecked_shifts",
        &shift_src,
        &["shl_u32_u32", "shl_u32_i8", "shr_i32_u8", "shr_u32_i8"],
        1,
    );

    let s_u8 = |v: u8| scalar_val(LeanIntWidth::I8, u128::from(v));
    let s_u16 = |v: u16| scalar_val(LeanIntWidth::I16, u128::from(v));
    let s_u32 = |v: u32| scalar_val(LeanIntWidth::I32, u128::from(v));
    let s_usz = |v: u64| scalar_val(LeanIntWidth::Isize, u128::from(v));
    let s_i8 = |v: i8| signed_scalar(LeanIntWidth::I8, u128::from(v as u8));
    let s_i32 = |v: i32| signed_scalar(LeanIntWidth::I32, u128::from(v as u32));

    let bytes4 = [0x11u8, 0x22, 0x33, 0x44];
    let sh_alloc4 = plain_alloc(2, 1, LeanMutability::Shared, &bytes4);
    let mt_alloc4 = plain_alloc(2, 1, LeanMutability::Mut, &bytes4);
    let zero_alloc4 = plain_alloc(2, 1, LeanMutability::Mut, &[0, 0, 0, 0]);
    let unit_alloc = plain_alloc(2, 0, LeanMutability::Shared, &[]);

    // Part 1: distinct slice-element `PtrToPtr` queries.
    let q_u8_to_u16_0 = q(vec![slice_arg(Some(2), 0, 4), s_usz(0)], vec![sh_alloc4.clone()]);
    let q_u8_to_u16_1 = q(vec![slice_arg(Some(2), 0, 4), s_usz(1)], vec![sh_alloc4.clone()]);
    let q_u8_to_u16_2_oob = q(vec![slice_arg(Some(2), 0, 4), s_usz(2)], vec![sh_alloc4.clone()]);
    let q_u8_to_u16_ret = q(vec![slice_arg(Some(2), 0, 4)], vec![sh_alloc4.clone()]);
    let q_u16_to_u8_1 = q(vec![slice_arg(Some(2), 0, 2), s_usz(1)], vec![mt_alloc4.clone()]);
    let q_u16_to_u8_ret = q(vec![slice_arg(Some(2), 0, 2)], vec![mt_alloc4.clone()]);
    let q_mut_write_read = q(vec![slice_arg(Some(2), 0, 4), s_u16(0xCAFE)], vec![zero_alloc4]);
    let q_wide_to_thin = q(vec![slice_arg(Some(2), 0, 4)], vec![sh_alloc4.clone()]);

    let slice_probes: [(&str, &str, &LeanQuery, ExpKind); 6] = [
        (
            "slice_u8_to_u16_idx0_ok",
            "slice_u8_to_u16_read_idx",
            &q_u8_to_u16_0,
            ExpKind::Unsigned(LeanIntWidth::I16, IntKind::U16, 0x2211),
        ),
        (
            "slice_u8_to_u16_idx1_ok",
            "slice_u8_to_u16_read_idx",
            &q_u8_to_u16_1,
            ExpKind::Unsigned(LeanIntWidth::I16, IntKind::U16, 0x4433),
        ),
        (
            "slice_u8_to_u16_idx2_oob_ub",
            "slice_u8_to_u16_read_idx",
            &q_u8_to_u16_2_oob,
            ExpKind::Ub,
        ),
        (
            "slice_mut_u16_to_const_u8_idx1_ok",
            "slice_mut_u16_to_const_u8_read_idx",
            &q_u16_to_u8_1,
            ExpKind::Unsigned(LeanIntWidth::I8, IntKind::U8, 0x22),
        ),
        (
            "slice_mut_u8_to_mut_u16_write_read_ok",
            "slice_mut_u8_to_mut_u16_write_read",
            &q_mut_write_read,
            ExpKind::Unsigned(LeanIntWidth::I16, IntKind::U16, 0xCAFE),
        ),
        (
            "slice_u8_to_u16_to_thin_u8_ok",
            "slice_u8_to_u16_to_thin_u8",
            &q_wide_to_thin,
            ExpKind::Unsigned(LeanIntWidth::I8, IntKind::U8, 0x11),
        ),
    ];

    let mut slice_lean = format!("{BATCH_LEAN_PREAMBLE}\n{EXTRA_LEAN_HELPERS}\n");
    for (id, func, query, kind) in &slice_probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ExpKind::Unsigned(w, _, bits) => {
                format!("isScalar {} {bits} (runCase prog_{func} {q_lit})", width_str(w).0)
            }
            ExpKind::Signed(w, _, bits) => {
                format!("isSignedScalar {} {bits} (runCase prog_{func} {q_lit})", width_str(w).0)
            }
            ExpKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        slice_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    slice_lean.push_str(&format!(
        "theorem case_slice_u8_to_u16_preserves_raw_len : \
         isSlicePtr 2 0 4 (runCase prog_slice_u8_to_u16_ret {}) = true := by decide +kernel\n\
         theorem case_slice_mut_u16_to_const_u8_preserves_raw_len : \
         isSlicePtr 2 0 2 (runCase prog_slice_mut_u16_to_const_u8_ret {}) = true := \
         by decide +kernel\n",
        render_lean_query_literal(&q_u8_to_u16_ret),
        render_lean_query_literal(&q_u16_to_u8_ret),
    ));
    env.check_lean_file(&slice_dir, &compiled_slice.lean_path, "SliceCastMatrix.lean", &slice_lean);

    // Part 2: `BinOp::Offset` with `usize` RHS queries.
    let q_off_inbounds = q(vec![ptr_arg(Some(2), 0), s_usz(1)], vec![sh_alloc4.clone()]);
    let q_off_one_past = q(vec![ptr_arg(Some(2), 0), s_usz(2)], vec![sh_alloc4.clone()]);
    let q_off_oob = q(vec![ptr_arg(Some(2), 0), s_usz(3)], vec![sh_alloc4.clone()]);
    let q_off_overflow = q(vec![ptr_arg(Some(2), 0), s_usz(1u64 << 62)], vec![sh_alloc4]);
    let q_off_zst = q(vec![ptr_arg(Some(2), 0), s_usz(u64::MAX)], vec![unit_alloc]);

    let offset_probes: [(&str, &str, &LeanQuery, ExpKind); 5] = [
        (
            "offset_usize_inbounds_ok",
            "offset_usize_u16_read",
            &q_off_inbounds,
            ExpKind::Unsigned(LeanIntWidth::I16, IntKind::U16, 0x4433),
        ),
        (
            "offset_usize_one_past_end_ok",
            "offset_usize_u16_only",
            &q_off_one_past,
            ExpKind::Unsigned(LeanIntWidth::I8, IntKind::U8, 1),
        ),
        ("offset_usize_oob_ub", "offset_usize_u16_only", &q_off_oob, ExpKind::Ub),
        (
            "offset_usize_overflow_isize_max_ub",
            "offset_usize_u16_only",
            &q_off_overflow,
            ExpKind::Ub,
        ),
        (
            "offset_usize_zst_max_ok",
            "offset_usize_zst_max",
            &q_off_zst,
            ExpKind::Unsigned(LeanIntWidth::I8, IntKind::U8, 1),
        ),
    ];

    let mut offset_lean = format!("{BATCH_LEAN_PREAMBLE}\n{EXTRA_LEAN_HELPERS}\n");
    for (id, func, query, kind) in &offset_probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ExpKind::Unsigned(w, _, bits) => {
                format!("isScalar {} {bits} (runCase prog_{func} {q_lit})", width_str(w).0)
            }
            ExpKind::Signed(w, _, bits) => {
                format!("isSignedScalar {} {bits} (runCase prog_{func} {q_lit})", width_str(w).0)
            }
            ExpKind::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        offset_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(
        &offset_dir,
        &compiled_offset.lean_path,
        "OffsetUsizeMatrix.lean",
        &offset_lean,
    );

    // Part 3: `BinOp::ShlUnchecked` and `BinOp::ShrUnchecked` queries
    // (verified under Profile v1 `runCaseV1` as well as live Miri & mir-eval).
    let q_shl_ok = q(vec![s_u32(1), s_u32(31)], vec![]);
    let q_shl_oob = q(vec![s_u32(1), s_u32(32)], vec![]);
    let q_shl_i8_ok = q(vec![s_u32(3), s_i8(4)], vec![]);
    let q_shl_i8_neg = q(vec![s_u32(3), s_i8(-1)], vec![]);
    let q_shr_i32_ok = q(vec![s_i32(-16), s_u8(2)], vec![]);
    let q_shr_i32_oob = q(vec![s_i32(-16), s_u8(32)], vec![]);
    let q_shr_u32_ok = q(vec![s_u32(0x8000_0000), s_i8(31)], vec![]);
    let q_shr_u32_neg = q(vec![s_u32(0x8000_0000), s_i8(-1)], vec![]);

    let shift_probes: [(&str, &str, &LeanQuery, ExpKind); 8] = [
        (
            "shl_u32_u32_valid_ok",
            "shl_u32_u32",
            &q_shl_ok,
            ExpKind::Unsigned(LeanIntWidth::I32, IntKind::U32, 0x8000_0000),
        ),
        ("shl_u32_u32_ge_bits_ub", "shl_u32_u32", &q_shl_oob, ExpKind::Ub),
        (
            "shl_u32_i8_valid_ok",
            "shl_u32_i8",
            &q_shl_i8_ok,
            ExpKind::Unsigned(LeanIntWidth::I32, IntKind::U32, 48),
        ),
        ("shl_u32_i8_neg_ub", "shl_u32_i8", &q_shl_i8_neg, ExpKind::Ub),
        (
            "shr_i32_u8_arith_ok",
            "shr_i32_u8",
            &q_shr_i32_ok,
            ExpKind::Signed(LeanIntWidth::I32, IntKind::I32, u128::from((-4i32) as u32)),
        ),
        ("shr_i32_u8_ge_bits_ub", "shr_i32_u8", &q_shr_i32_oob, ExpKind::Ub),
        (
            "shr_u32_i8_valid_ok",
            "shr_u32_i8",
            &q_shr_u32_ok,
            ExpKind::Unsigned(LeanIntWidth::I32, IntKind::U32, 1),
        ),
        ("shr_u32_i8_neg_ub", "shr_u32_i8", &q_shr_u32_neg, ExpKind::Ub),
    ];

    let mut shift_lean = format!("{BATCH_LEAN_PREAMBLE}\n{EXTRA_LEAN_HELPERS}\n");
    for (id, func, query, kind) in &shift_probes {
        let q_lit = render_lean_query_literal(query);
        let check_v1 = match *kind {
            ExpKind::Unsigned(w, _, bits) => {
                format!("isScalar {} {bits} (runCaseV1 prog_{func} {q_lit})", width_str(w).0)
            }
            ExpKind::Signed(w, _, bits) => {
                format!("isSignedScalar {} {bits} (runCaseV1 prog_{func} {q_lit})", width_str(w).0)
            }
            ExpKind::Ub => format!("isUb (runCaseV1 prog_{func} {q_lit})"),
        };
        shift_lean
            .push_str(&format!("theorem case_v1_{id} : {check_v1} = true := by decide +kernel\n"));
    }
    env.check_lean_file(
        &shift_dir,
        &compiled_shifts.lean_path,
        "UncheckedShiftsMatrix.lean",
        &shift_lean,
    );

    // Run live Miri batch over all 21 cases (19 three-way scalar/UB cases +
    // 2 direct slice-length preservation checks).
    let miri_src_path = work_dir.join("rvalues_v2_widening_miri.rs");
    fs::write(&miri_src_path, WIDENING_MIRI_SRC).expect("write rvalues_v2_widening_miri.rs");
    let mut miri_cases = Vec::new();
    for &(id, _, _, kind) in
        slice_probes.iter().chain(offset_probes.iter()).chain(shift_probes.iter())
    {
        let (exp, ret) = match kind {
            ExpKind::Unsigned(_, int_kind, bits) | ExpKind::Signed(_, int_kind, bits) => {
                (Expectation::Pass, Some(MirValue::Int { int_kind, bits }))
            }
            ExpKind::Ub => (Expectation::Ub, None),
        };
        miri_cases.push(mk_miri_case(id, &miri_src_path, &format!("miri_{id}"), exp, ret));
    }
    miri_cases.push(mk_miri_case(
        "slice_u8_to_u16_preserves_raw_len",
        &miri_src_path,
        "miri_slice_u8_to_u16_preserves_raw_len",
        Expectation::Pass,
        Some(MirValue::Int { int_kind: IntKind::Usize, bits: 4 }),
    ));
    miri_cases.push(mk_miri_case(
        "slice_mut_u16_to_const_u8_preserves_raw_len",
        &miri_src_path,
        "miri_slice_mut_u16_to_const_u8_preserves_raw_len",
        Expectation::Pass,
        Some(MirValue::Int { int_kind: IntKind::Usize, bits: 2 }),
    ));

    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for rvalues v2 widening probes");

    // Verify direct slice raw-length preservation in Miri matches Lean.
    assert_eq!(
        observed_to_leg(&miri_outcomes["slice_u8_to_u16_preserves_raw_len"]),
        LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind: IntKind::Usize, bits: 4 })),
    );
    assert_eq!(
        observed_to_leg(&miri_outcomes["slice_mut_u16_to_const_u8_preserves_raw_len"]),
        LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind: IntKind::Usize, bits: 2 })),
    );

    let check_group = |dir: &Path,
                       cap_json: &Path,
                       ids: &BTreeMap<String, usize>,
                       profile_v2: bool,
                       probes: &[(&str, &str, &LeanQuery, ExpKind)]| {
        for (id, func, query, kind) in probes {
            let lean_leg = match *kind {
                ExpKind::Unsigned(_, int_kind, bits) | ExpKind::Signed(_, int_kind, bits) => {
                    LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind, bits }))
                }
                ExpKind::Ub => LegOutcome::Ub("lean_kernel_ub".into()),
            };
            let miri_leg = observed_to_leg(&miri_outcomes[*id]);
            let body_id = ids[*func];
            let mirror_leg = if profile_v2 {
                env.run_mir_eval_query(dir, cap_json, body_id, query)
            } else {
                run_mir_eval_query_v1(&env, dir, cap_json, body_id, query)
            }
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
            let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
            assert!(
                !v.blocks_merge,
                "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?} verdict={v:?}"
            );
            let expected_disp = if env.mir_eval.is_some() {
                ThreeWayDisposition::Pass3Way
            } else {
                ThreeWayDisposition::MirrorLag
            };
            assert_eq!(
                v.disposition, expected_disp,
                "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
            );
        }
    };

    check_group(
        &slice_dir,
        &compiled_slice.capture_json,
        &compiled_slice.body_ids_by_fn,
        true,
        &slice_probes,
    );
    check_group(
        &offset_dir,
        &compiled_offset.capture_json,
        &compiled_offset.body_ids_by_fn,
        true,
        &offset_probes,
    );
    check_group(
        &shift_dir,
        &compiled_shifts.capture_json,
        &compiled_shifts.body_ids_by_fn,
        false,
        &shift_probes,
    );
}
