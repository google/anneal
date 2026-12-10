// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for
//! `core::cell::Ref::map_split` and `core::cell::RefMut::map_split` with
//! borrowing `FnOnce` closures (`&usize` upvar), `Fn` move-closure adapters,
//! crate-local `FnDef` callbacks, and `Ref<'_, str>` under Profile v3 Tree
//! Borrows (`--experimental-tree-borrows`, `--panic=abort`):
//!
//! 1. Verbatim `zerocopy`-style `Ref<'_, [u8]>` `split_at_unchecked` via
//!    `Ref::map_split` with a borrowing `&usize` closure: verifies returned
//!    `(Ref, Ref)` slice pointers/offsets/lengths, `Cell<isize>` increment
//!    `1 -> 2`, and post-drop return `2 -> 1 -> 0`.
//! 2. Verbatim `zerocopy`-style `RefMut<'_, [u8]>` `split_at_unchecked` via
//!    `RefMut::map_split` with a borrowing `&usize` closure: verifies returned
//!    `(RefMut, RefMut)` slice pointers/offsets/lengths, in-place mutation of
//!    both halves, `Cell<isize>` decrement `-1 -> -2`, and post-drop return
//!    `-2 -> -1 -> 0`.
//! 3. `Ref::map_split` panic on `borrow == isize::MAX` -> aborts in Lean
//!    `decide +kernel`.
//! 4. `RefMut::map_split` panic on `borrow == isize::MIN` -> aborts BEFORE
//!    invoking `f` (even when `f` calls `unreachable_unchecked()`), proving
//!    exact `RefMut::map_split` evaluation order.
//! 5. `Ref::map_split` with `borrow == isize::MAX` when `f` calls
//!    `unreachable_unchecked()` -> hits UB BEFORE `BorrowRef::clone` panics,
//!    proving exact `Ref::map_split` evaluation order.
//! 6. `Ref<'_, str>::map_split`, `Fn` move-closure adapter, and crate-local
//!    `FnDef` callback.

#![forbid(unsafe_code)]

use std::{collections::BTreeMap, fs, path::PathBuf, process::Command};

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery, LeanVal, LegOutcome,
        ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const TB_MAP_SPLIT_LEAN_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgTb :
    Nat → Program → TbProgramMeta → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _, _ => none
  | n + 1, p, pm, s =>
    match evalStepTbWith p pm 0 s with
    | .step s' => execProgTb n p pm s'
    | other => some other

private noncomputable def runCaseTb (p : Program) (q : Query) :
    Option (StepResult StateTb TerminalOut) :=
  match initStateTbWith p Captured.tbProgramMeta q with
  | .error k => some (.fault k)
  | .ok s0 => execProgTb 384 p Captured.tbProgramMeta s0

private noncomputable def allocBytesEq (cm : CallerMemory) (allocId : Nat)
    (exp : List Nat) : Bool :=
  match cm.allocations.find? (fun a => a.allocId == allocId) with
  | some a =>
    a.bytes.map (fun b =>
      match b with
      | .init byte _ => some byte.toNat
      | .uninit => none) == exp.map some
  | none => false

private noncomputable def isScalarAndMemTb (w : IntWidth) (bits : Nat)
    (memChecks : List (Nat × List Nat)) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    let retOk :=
      match out.ret with
      | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
      | _ => false
    retOk && memChecks.all (fun p => allocBytesEq out.callerMem p.1 p.2)
  | _ => false

private noncomputable def isSplitRefPairTb (allocId offA lenA offB lenB guardAlloc : Nat)
    (isMut : Bool) (memChecks : List (Nat × List Nat)) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    let checkGuard (g : Val) : Bool :=
      match g with
      | .tuple [.ptr p] => p.allocId == some guardAlloc && p.offsetBytes.toNat == 0
      | _ => false
    let checkRef (v : Val) (expOff expLen : Nat) : Bool :=
      if isMut then
        match v with
        | .tuple [.slicePtr p len, g, .unit] =>
          p.allocId == some allocId && p.offsetBytes.toNat == expOff && len.toNat == expLen
            && checkGuard g
        | _ => false
      else
        match v with
        | .tuple [.slicePtr p len, g] =>
          p.allocId == some allocId && p.offsetBytes.toNat == expOff && len.toNat == expLen
            && checkGuard g
        | _ => false
    let pairOk :=
      match out.ret with
      | .tuple [ra, rb] => checkRef ra offA lenA && checkRef rb offB lenB
      | _ => false
    pairOk && memChecks.all (fun p => allocBytesEq out.callerMem p.1 p.2)
  | _ => false

private noncomputable def isAbortedTb :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.aborted _)) => true
  | _ => false

private noncomputable def isUbTb :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false
";

const CELL_MAP_SPLIT_TB_SRC: &str = r#"
use core::cell::{Cell, Ref, RefMut};

unsafe fn slice_split_unchecked(s: &[u8], mid: usize) -> (&[u8], &[u8]) {
    let ptr = s.as_ptr();
    let len = s.len();
    unsafe {
        (
            core::slice::from_raw_parts(ptr, mid),
            core::slice::from_raw_parts(ptr.add(mid), len - mid),
        )
    }
}

unsafe fn slice_split_mut_unchecked(s: &mut [u8], mid: usize) -> (&mut [u8], &mut [u8]) {
    let ptr = s.as_mut_ptr();
    let len = s.len();
    unsafe {
        (
            core::slice::from_raw_parts_mut(ptr, mid),
            core::slice::from_raw_parts_mut(ptr.add(mid), len - mid),
        )
    }
}

pub unsafe fn ref_split_pair<'a>(r: Ref<'a, [u8]>, mid: usize) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(r, |slice| unsafe { slice_split_unchecked(slice, mid) })
}

pub unsafe fn ref_mut_split_pair<'a>(
    r: RefMut<'a, [u8]>,
    mid: usize,
) -> (RefMut<'a, [u8]>, RefMut<'a, [u8]>) {
    RefMut::map_split(r, |slice| unsafe { slice_split_mut_unchecked(slice, mid) })
}

pub fn ref_map_split_drop_counts<'a>(r: Ref<'a, [u8]>, borrow_cell: &'a Cell<isize>) -> u32 {
    let (a, b) = Ref::map_split(r, |slice| (slice, slice));
    core::mem::drop(a);
    let after_a = borrow_cell.get();
    core::mem::drop(b);
    if after_a == 1 {
        42
    } else {
        0
    }
}

pub unsafe fn ref_mut_map_split_mutate_pair<'a>(
    r: RefMut<'a, [u8]>,
    mid: usize,
) -> (RefMut<'a, [u8]>, RefMut<'a, [u8]>) {
    RefMut::map_split(r, |slice| {
        let (l, r) = unsafe { slice_split_mut_unchecked(slice, mid) };
        l[0] = l[0].wrapping_add(1);
        r[0] = r[0].wrapping_add(2);
        (l, r)
    })
}

pub fn ref_mut_map_split_drop_counts<'a>(
    r: RefMut<'a, [u8]>,
    borrow_cell: &'a Cell<isize>,
) -> u32 {
    let (a, b) = RefMut::map_split(r, |slice| {
        let ptr = slice.as_mut_ptr();
        let len = slice.len();
        unsafe {
            (
                core::slice::from_raw_parts_mut(ptr, 0),
                core::slice::from_raw_parts_mut(ptr, len),
            )
        }
    });
    core::mem::drop(a);
    let after_a = borrow_cell.get();
    core::mem::drop(b);
    if after_a == -1 {
        77
    } else {
        0
    }
}

pub fn ref_map_split_overflow_panics<'a>(r: Ref<'a, [u8]>, mid: usize) -> u32 {
    let (a, b) = Ref::map_split(r, |slice| slice.split_at(mid));
    core::mem::drop(a);
    core::mem::drop(b);
    1
}

pub fn ref_mut_map_split_underflow_before_cb<'a>(r: RefMut<'a, [u8]>) -> u32 {
    let (a, b): (RefMut<'_, [u8]>, RefMut<'_, [u8]>) =
        RefMut::map_split(r, |_slice| unsafe { core::hint::unreachable_unchecked() });
    core::mem::drop(a);
    core::mem::drop(b);
    1
}

pub fn ref_map_split_cb_ub_before_overflow<'a>(r: Ref<'a, [u8]>) -> u32 {
    let (a, b): (Ref<'_, [u8]>, Ref<'_, [u8]>) =
        Ref::map_split(r, |_slice| unsafe { core::hint::unreachable_unchecked() });
    core::mem::drop(a);
    core::mem::drop(b);
    1
}

fn split_at_two(s: &[u8]) -> (&[u8], &[u8]) {
    s.split_at(2)
}

fn split_via_fn<'a, F: Fn(&[u8]) -> (&[u8], &[u8])>(
    r: Ref<'a, [u8]>,
    f: F,
) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(r, f)
}

pub fn ref_map_split_str<'a>(rs: Ref<'a, str>) -> (Ref<'a, str>, Ref<'a, str>) {
    Ref::map_split(rs, |s| (s, s))
}

pub fn ref_map_split_fn_hof<'a>(
    rb: Ref<'a, [u8]>,
    mid: usize,
) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    split_via_fn(rb, move |s| s.split_at(mid))
}

pub fn ref_map_split_fndef<'a>(rb: Ref<'a, [u8]>) -> (Ref<'a, [u8]>, Ref<'a, [u8]>) {
    Ref::map_split(rb, split_at_two)
}
"#;

const CELL_MAP_SPLIT_MIRI_WRAPPERS: &str = r#"
pub fn miri_ref_map_split_drop_counts() -> u32 {
    let cell = core::cell::RefCell::new([3u8, 4, 5, 6]);
    let r = Ref::map(cell.borrow(), |a| &a[..]);
    let (a, b) = unsafe { ref_split_pair(r, 2) };
    assert_eq!(&*a, &[3u8, 4]);
    assert_eq!(&*b, &[5u8, 6]);
    drop(a);
    assert!(cell.try_borrow_mut().is_err());
    drop(b);
    assert!(cell.try_borrow_mut().is_ok());
    42
}

pub fn miri_ref_mut_map_split_drop_counts() -> u32 {
    let cell = core::cell::RefCell::new([3u8, 4, 5, 6]);
    let r = RefMut::map(cell.borrow_mut(), |a| &mut a[..]);
    let (a, b) = unsafe { ref_mut_map_split_mutate_pair(r, 2) };
    drop(a);
    assert!(cell.try_borrow().is_err());
    drop(b);
    assert!(cell.try_borrow().is_ok());
    assert_eq!(*cell.borrow(), [4u8, 4, 7, 6]);
    77
}

pub fn miri_ref_map_split_str_fn_and_fndef() -> u32 {
    let sc = core::cell::RefCell::new(*b"abcde");
    let bc = core::cell::RefCell::new([1u8, 2, 3, 4, 5]);
    let rs = Ref::map(sc.borrow(), |b| core::str::from_utf8(&b[..]).unwrap());
    let rb = Ref::map(bc.borrow(), |b| &b[..]);
    let (s1, s2) = ref_map_split_str(rs);
    let (b1, b2) = ref_map_split_fn_hof(rb, 2);
    let (b2l, b2r) = ref_map_split_fndef(b2);
    assert_eq!(&*s1, "abcde");
    assert_eq!(&*s2, "abcde");
    assert_eq!(&*b1, &[1u8, 2]);
    assert_eq!(&*b2l, &[3u8, 4]);
    assert_eq!(&*b2r, &[5u8]);
    drop((s1, s2, b1, b2l, b2r));
    assert!(sc.try_borrow_mut().is_ok());
    assert!(bc.try_borrow_mut().is_ok());
    99
}
"#;

fn ptr_alloc(id: u64) -> LeanVal {
    LeanVal::Ptr(LeanPtrVal { alloc_id: Some(id), offset_bytes: 0, width: LeanIntWidth::Isize })
}

fn slice_alloc(id: u64, len: u64) -> LeanVal {
    LeanVal::SlicePtr {
        ptr: LeanPtrVal { alloc_id: Some(id), offset_bytes: 0, width: LeanIntWidth::Isize },
        len,
    }
}

fn alloc_mut_bytes(alloc_id: u64, bytes: &[u8]) -> LeanAllocation {
    LeanAllocation {
        alloc_id,
        mutability: LeanMutability::Mut,
        align_log2: 0,
        bytes: le_bytes_with_prov(bytes, None),
        live: true,
    }
}

fn alloc_mut_isize(alloc_id: u64, val: isize) -> LeanAllocation {
    LeanAllocation {
        alloc_id,
        mutability: LeanMutability::Mut,
        align_log2: 3,
        bytes: le_bytes_with_prov(&(val as i64).to_le_bytes(), None),
        live: true,
    }
}

fn render_mem_checks(checks: &[(u64, Vec<u8>)]) -> String {
    let mut out = String::from("[");
    for (idx, (alloc_id, bytes)) in checks.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        let byte_lits: Vec<String> = bytes.iter().map(|b| b.to_string()).collect();
        out.push_str(&format!("({alloc_id}, [{}])", byte_lits.join(", ")));
    }
    out.push(']');
    out
}

fn isize_le_vec(val: isize) -> Vec<u8> {
    (val as i64).to_le_bytes().to_vec()
}

#[test]
fn cell_map_split_tb_v3_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work_tmp = tempfile::tempdir().expect("create cell_map_split work tempdir");
    let work_dir = work_tmp.path();
    let cap_dir = work_dir.join("cell_map_split_v3_cap");
    fs::create_dir_all(&cap_dir).expect("create map_split v3 capture subdir");
    let src_path = cap_dir.join("cell_map_split_v3.rs");
    fs::write(&src_path, CELL_MAP_SPLIT_TB_SRC).expect("write cell_map_split_v3.rs");

    let selected = [
        "ref_split_pair",
        "ref_mut_split_pair",
        "ref_mut_map_split_mutate_pair",
        "ref_map_split_drop_counts",
        "ref_mut_map_split_drop_counts",
        "ref_map_split_overflow_panics",
        "ref_mut_map_split_underflow_before_cb",
        "ref_map_split_cb_ub_before_overflow",
        "ref_map_split_str",
        "ref_map_split_fn_hof",
        "ref_map_split_fndef",
    ];
    let out_dir = cap_dir.join("out");
    let mut cmd = Command::new(&env.lean_session.capture_bin);
    cmd.arg("capture")
        .arg("--experimental-tree-borrows")
        .arg("--crate-root")
        .arg(&src_path)
        .arg("--crate-name")
        .arg("cell_map_split_v3")
        .arg("--target")
        .arg("x86_64-unknown-linux-gnu")
        .arg("--panic")
        .arg("abort")
        .arg("--out-dir")
        .arg(&out_dir)
        .arg("--sysroot")
        .arg(&env.lean_session.rust_sysroot)
        .arg("--source-file")
        .arg(&src_path)
        .env("PATH", &env.lean_session.child_path);
    if !env.lean_session.ld_library_path.is_empty() {
        cmd.env("LD_LIBRARY_PATH", &env.lean_session.ld_library_path);
    }
    for func in selected {
        cmd.arg("--select").arg(func);
    }
    let out = cmd.current_dir(&cap_dir).output().expect("run TB cell_map_split capture");
    assert!(
        out.status.success(),
        "TB cell_map_split capture failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let status_json: Value = serde_json::from_slice(&out.stdout).expect("parse TB status JSON");
    assert_eq!(status_json["status"], "captured", "{status_json}");

    let capture_json = PathBuf::from(status_json["capture"].as_str().expect("capture JSON path"));
    let captured_lean = PathBuf::from(status_json["lean"].as_str().expect("captured Lean path"));
    let lean_out_dir = captured_lean.parent().expect("captured Lean parent").to_path_buf();
    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&capture_json).expect("read TB capture.json"))
            .expect("parse TB capture.json");
    assert_eq!(cap_doc["program"]["mir_profile_version"], 3, "expected Profile v3 capture");

    let mut body_ids_by_fn = BTreeMap::new();
    for (idx, body) in
        cap_doc["program"]["bodies"].as_array().expect("bodies array").iter().enumerate()
    {
        let ident = body["identity"].as_str().expect("body identity");
        if let Some(short) = ident.rsplit("::").next() {
            body_ids_by_fn.insert(short.to_owned(), idx);
        }
    }

    let olean_dir = cap_dir.join("olean_cell_map_split_v3");
    fs::create_dir_all(&olean_dir).expect("create v3 olean dir");
    let lean_path = env.lean_session.lean_path_with(Some(&olean_dir)).expect("build LEAN_PATH");

    let shard_dir = lean_out_dir.join("Captured");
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
            env.compile_lean_to_olean(&cap_dir, &lean_out_dir, &lean_path, &shard, &shard_olean);
        }
    }
    env.compile_lean_to_olean(
        &cap_dir,
        &lean_out_dir,
        &lean_path,
        &captured_lean,
        &olean_dir.join("Captured.olean"),
    );

    let entries_lean = lean_out_dir.join("Entries.lean");
    let mut entries_src = String::from("import Captured\n\n");
    for func in selected {
        let body_id = body_ids_by_fn[func];
        entries_src.push_str(&format!(
            "def prog_{func} : Trusted.MirAst.Program :=\n\
             \x20 {{ Captured.program with entryDefId := {body_id} }}\n\n"
        ));
    }
    fs::write(&entries_lean, entries_src).expect("write v3 Entries.lean");
    env.compile_lean_to_olean(
        &cap_dir,
        &lean_out_dir,
        &lean_path,
        &entries_lean,
        &olean_dir.join("Entries.olean"),
    );

    let ref_slice4 = LeanVal::Tuple(vec![slice_alloc(1, 4), LeanVal::Tuple(vec![ptr_alloc(2)])]);
    let ref_mut_slice4 =
        LeanVal::Tuple(vec![slice_alloc(1, 4), LeanVal::Tuple(vec![ptr_alloc(2)]), LeanVal::Unit]);
    let ref_str5 = LeanVal::Tuple(vec![slice_alloc(1, 5), LeanVal::Tuple(vec![ptr_alloc(2)])]);
    let ref_slice5 = LeanVal::Tuple(vec![slice_alloc(1, 5), LeanVal::Tuple(vec![ptr_alloc(2)])]);

    enum ExpectKind {
        ScalarU32 {
            val: u32,
            mem: Vec<(u64, Vec<u8>)>,
        },
        SplitPair {
            alloc: u64,
            off_a: u64,
            len_a: u64,
            off_b: u64,
            len_b: u64,
            guard: u64,
            is_mut: bool,
            mem: Vec<(u64, Vec<u8>)>,
        },
        Abort,
        Ub,
    }

    let lean_probes: Vec<(&str, &str, LeanQuery, ExpectKind)> = vec![
        (
            "ref_split_pair",
            "ref_split_pair",
            LeanQuery {
                args: vec![ref_slice4.clone(), scalar_val(LeanIntWidth::Isize, 2)],
                caller_mem: vec![alloc_mut_bytes(1, &[3, 4, 5, 6]), alloc_mut_isize(2, 1)],
            },
            ExpectKind::SplitPair {
                alloc: 1,
                off_a: 0,
                len_a: 2,
                off_b: 2,
                len_b: 2,
                guard: 2,
                is_mut: false,
                mem: vec![(2, isize_le_vec(2))],
            },
        ),
        (
            "ref_mut_split_pair",
            "ref_mut_split_pair",
            LeanQuery {
                args: vec![ref_mut_slice4.clone(), scalar_val(LeanIntWidth::Isize, 2)],
                caller_mem: vec![alloc_mut_bytes(1, &[3, 4, 5, 6]), alloc_mut_isize(2, -1)],
            },
            ExpectKind::SplitPair {
                alloc: 1,
                off_a: 0,
                len_a: 2,
                off_b: 2,
                len_b: 2,
                guard: 2,
                is_mut: true,
                mem: vec![(2, isize_le_vec(-2))],
            },
        ),
        (
            "ref_mut_map_split_mutate_pair",
            "ref_mut_map_split_mutate_pair",
            LeanQuery {
                args: vec![ref_mut_slice4.clone(), scalar_val(LeanIntWidth::Isize, 2)],
                caller_mem: vec![alloc_mut_bytes(1, &[3, 4, 5, 6]), alloc_mut_isize(2, -1)],
            },
            ExpectKind::SplitPair {
                alloc: 1,
                off_a: 0,
                len_a: 2,
                off_b: 2,
                len_b: 2,
                guard: 2,
                is_mut: true,
                mem: vec![(1, vec![4, 4, 7, 6]), (2, isize_le_vec(-2))],
            },
        ),
        (
            "ref_map_split_drop_counts",
            "ref_map_split_drop_counts",
            LeanQuery {
                args: vec![ref_slice4.clone(), ptr_alloc(2)],
                caller_mem: vec![alloc_mut_bytes(1, &[3, 4, 5, 6]), alloc_mut_isize(2, 1)],
            },
            ExpectKind::ScalarU32 { val: 42, mem: vec![(2, isize_le_vec(0))] },
        ),
        (
            "ref_mut_map_split_drop_counts",
            "ref_mut_map_split_drop_counts",
            LeanQuery {
                args: vec![ref_mut_slice4.clone(), ptr_alloc(2)],
                caller_mem: vec![alloc_mut_bytes(1, &[3, 4, 5, 6]), alloc_mut_isize(2, -1)],
            },
            ExpectKind::ScalarU32 { val: 77, mem: vec![(2, isize_le_vec(0))] },
        ),
        (
            "ref_map_split_overflow_panics",
            "ref_map_split_overflow_panics",
            LeanQuery {
                args: vec![ref_slice4.clone(), scalar_val(LeanIntWidth::Isize, 2)],
                caller_mem: vec![alloc_mut_bytes(1, &[3, 4, 5, 6]), alloc_mut_isize(2, isize::MAX)],
            },
            ExpectKind::Abort,
        ),
        (
            "ref_mut_map_split_underflow_before_cb",
            "ref_mut_map_split_underflow_before_cb",
            LeanQuery {
                args: vec![ref_mut_slice4],
                caller_mem: vec![alloc_mut_bytes(1, &[3, 4, 5, 6]), alloc_mut_isize(2, isize::MIN)],
            },
            ExpectKind::Abort,
        ),
        (
            "ref_map_split_cb_ub_before_overflow",
            "ref_map_split_cb_ub_before_overflow",
            LeanQuery {
                args: vec![ref_slice4],
                caller_mem: vec![alloc_mut_bytes(1, &[3, 4, 5, 6]), alloc_mut_isize(2, isize::MAX)],
            },
            ExpectKind::Ub,
        ),
        (
            "ref_map_split_str",
            "ref_map_split_str",
            LeanQuery {
                args: vec![ref_str5],
                caller_mem: vec![alloc_mut_bytes(1, b"abcde"), alloc_mut_isize(2, 1)],
            },
            ExpectKind::SplitPair {
                alloc: 1,
                off_a: 0,
                len_a: 5,
                off_b: 0,
                len_b: 5,
                guard: 2,
                is_mut: false,
                mem: vec![(2, isize_le_vec(2))],
            },
        ),
        (
            "ref_map_split_fn_hof",
            "ref_map_split_fn_hof",
            LeanQuery {
                args: vec![ref_slice5.clone(), scalar_val(LeanIntWidth::Isize, 2)],
                caller_mem: vec![alloc_mut_bytes(1, &[1, 2, 3, 4, 5]), alloc_mut_isize(2, 1)],
            },
            ExpectKind::SplitPair {
                alloc: 1,
                off_a: 0,
                len_a: 2,
                off_b: 2,
                len_b: 3,
                guard: 2,
                is_mut: false,
                mem: vec![(2, isize_le_vec(2))],
            },
        ),
        (
            "ref_map_split_fndef",
            "ref_map_split_fndef",
            LeanQuery {
                args: vec![ref_slice5],
                caller_mem: vec![alloc_mut_bytes(1, &[1, 2, 3, 4, 5]), alloc_mut_isize(2, 1)],
            },
            ExpectKind::SplitPair {
                alloc: 1,
                off_a: 0,
                len_a: 2,
                off_b: 2,
                len_b: 3,
                guard: 2,
                is_mut: false,
                mem: vec![(2, isize_le_vec(2))],
            },
        ),
    ];

    for (id, func, query, expect) in &lean_probes {
        let q_lit = render_lean_query_literal(query);
        let check = match expect {
            ExpectKind::ScalarU32 { val, mem } => format!(
                "isScalarAndMemTb {} {val} {} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0,
                render_mem_checks(mem),
            ),
            ExpectKind::SplitPair { alloc, off_a, len_a, off_b, len_b, guard, is_mut, mem } => {
                format!(
                    "isSplitRefPairTb {alloc} {off_a} {len_a} {off_b} {len_b} {guard} {is_mut} {} \
                     (runCaseTb prog_{func} {q_lit})",
                    render_mem_checks(mem),
                )
            }
            ExpectKind::Abort => format!("isAbortedTb (runCaseTb prog_{func} {q_lit})"),
            ExpectKind::Ub => format!("isUbTb (runCaseTb prog_{func} {q_lit})"),
        };
        let probe_src = format!(
            "{TB_MAP_SPLIT_LEAN_PREAMBLE}\n\
             private noncomputable def chk_{id} : Bool := {check}\n\
             theorem case_{id} : chk_{id} = true := by decide +kernel\n"
        );
        env.check_lean_file(
            &cap_dir,
            &lean_path,
            &format!("CellMapSplitTbV3_{id}.lean"),
            &probe_src,
        );
    }

    // Cross-check the value-returning probes against live Miri.
    let miri_path = work_dir.join("cell_map_split_v3_miri.rs");
    fs::write(&miri_path, format!("{CELL_MAP_SPLIT_TB_SRC}\n{CELL_MAP_SPLIT_MIRI_WRAPPERS}"))
        .expect("write cell_map_split miri source");
    let miri_expected: Vec<(&str, u32)> = vec![
        ("ref_map_split_drop_counts", 42),
        ("ref_mut_map_split_drop_counts", 77),
        ("ref_map_split_str_fn_and_fndef", 99),
    ];
    let miri_cases: Vec<_> = miri_expected
        .iter()
        .map(|(id, expected)| {
            mk_miri_case(
                id,
                &miri_path,
                &format!("miri_{id}"),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(*expected) }),
            )
        })
        .collect();
    let miri_out = env.miri_session.run_cases(&miri_cases).expect("run map_split miri cases");
    for (id, expected) in &miri_expected {
        let miri_leg = observed_to_leg(&miri_out[*id]);
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: IntKind::U32,
            bits: u128::from(*expected),
        }));
        let mirror_leg = LegOutcome::Unsupported("mir_eval_tb_v3_lag".into());
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge && v.disposition == ThreeWayDisposition::MirrorLag,
            "v3 {id}: miri={miri_leg:?} lean={lean_leg:?} verdict={v:?}"
        );
    }
}
