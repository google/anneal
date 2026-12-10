// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` differential probes for elaborated user
//! `Drop::drop` glue, composite `ManuallyDrop`, `core::mem::drop`, and sysroot
//! `core::cell::Ref` / `RefMut` (`BorrowRef` / `BorrowRefMut`) drops under
//! `-Cpanic=abort`:
//!
//! 1. Profile v2 (`NoAliasingV2`, `--panic=abort`):
//!    - Nested struct drop order: `Outer::drop` repairs `first.tag` from `0` to
//!      `1` before `Leaf::drop` runs (proving `Outer::drop` runs before field
//!      destructors), while `second.tag == 0` triggers deliberate UB in both
//!      live Miri and Lean `decide +kernel`.
//!    - Tuple `(Leaf, Leaf)` drop: `x == 1` returns `12`, `x == 0` hits UB in
//!      the second field's `Leaf::drop`.
//!    - Array `[Leaf; 3]` drop: `x == 1` returns `13`, `x == 0` hits UB in
//!      element `2`'s `Leaf::drop`.
//!    - `Option<Leaf>` and custom `Drop` enum `Choice::One(Leaf)`
//!      (`Choice::drop` repairs `tag` from `0` to `1` before the active
//!      variant's `Leaf::drop`).
//!    - Composite `ManuallyDrop<Leaf { tag: 0 }>` beside live `Leaf { tag: x }`
//!      and `ManuallyDrop<Box<u8>>` beside live `Box<u8>`: `ManuallyDrop`
//!      suppresses the `tag == 0` trap while live sibling `x == 0` triggers UB.
//!    - Explicit `core::mem::drop(Leaf { tag: x })`: `x == 1` returns `17`,
//!      `x == 0` triggers UB.
//! 2. Profile v3 (`TreeBorrowsV3`, `--experimental-tree-borrows`,
//!    `--panic=abort`):
//!    - Sysroot `core::cell::Ref<'_, u32>` drop (`BorrowRef::drop` decrements
//!      `Cell<isize>` from `2` to `1` via `core::mem::drop`).
//!    - Sysroot `core::cell::RefMut<'_, u32>` drop (`BorrowRefMut::drop`
//!      increments `Cell<isize>` from `-1` to `0` on scope exit).

#![forbid(unsafe_code)]

use std::{collections::BTreeMap, fs, path::PathBuf, process::Command};

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery, LeanVal, LegOutcome,
        ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, le_bytes_with_prov, mk_miri_case,
    observed_to_leg, render_lean_query_literal, scalar_val, width_str,
};

const TB_DROP_LEAN_PREAMBLE: &str = "\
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
  | .ok s0 => execProgTb 512 p Captured.tbProgramMeta s0

private noncomputable def isScalarTb (w : IntWidth) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false
";

const USER_DROP_V2_SRC: &str = r#"
extern crate alloc;
use alloc::boxed::Box;
use core::mem::ManuallyDrop;

pub struct Leaf {
    pub tag: u32,
}

impl Drop for Leaf {
    fn drop(&mut self) {
        if self.tag == 0 {
            unsafe {
                core::hint::unreachable_unchecked();
            }
        }
    }
}

pub struct Outer {
    pub first: Leaf,
    pub second: Leaf,
}

impl Drop for Outer {
    fn drop(&mut self) {
        // Repairs `first.tag` before `Leaf::drop` runs on `self.first`.
        self.first.tag = 1;
    }
}

pub enum Choice {
    Empty,
    One(Leaf),
}

impl Drop for Choice {
    fn drop(&mut self) {
        if let Choice::One(l) = self {
            // Repairs payload `Leaf` before active variant field drop runs.
            l.tag = 1;
        }
    }
}

pub struct MixedMd {
    pub skipped: ManuallyDrop<Leaf>,
    pub live: Leaf,
}

pub struct MixedBoxMd {
    pub skipped_box: ManuallyDrop<Box<u8>>,
    pub live_box: Box<u8>,
}

pub fn nested_struct_drop(second_tag: u32) -> u32 {
    {
        let _o = Outer {
            first: Leaf { tag: 0 },
            second: Leaf { tag: second_tag },
        };
    }
    11
}

pub fn tuple_drop(second_tag: u32) -> u32 {
    {
        let _t = (Leaf { tag: 1 }, Leaf { tag: second_tag });
    }
    12
}

pub fn array_drop(last_tag: u32) -> u32 {
    {
        let _arr = [Leaf { tag: 1 }, Leaf { tag: 1 }, Leaf { tag: last_tag }];
    }
    13
}

pub fn option_drop(is_some: bool, tag: u32) -> u32 {
    {
        let _opt = if is_some { Some(Leaf { tag }) } else { None };
    }
    14
}

pub fn choice_enum_drop(is_one: bool) -> u32 {
    {
        let _ch = if is_one { Choice::One(Leaf { tag: 0 }) } else { Choice::Empty };
    }
    15
}

pub fn composite_manually_drop(live_tag: u32) -> u32 {
    {
        let _m = MixedMd {
            skipped: ManuallyDrop::new(Leaf { tag: 0 }),
            live: Leaf { tag: live_tag },
        };
    }
    16
}

pub fn composite_manually_drop_box() -> u32 {
    {
        let _mb = MixedBoxMd {
            skipped_box: ManuallyDrop::new(Box::new(11)),
            live_box: Box::new(22),
        };
    }
    18
}

pub fn mem_drop_explicit(tag: u32) -> u32 {
    let g = Leaf { tag };
    core::mem::drop(g);
    17
}
"#;

const USER_DROP_V2_MIRI_WRAPPERS: &str = r#"
pub fn miri_nested_struct_drop_ok() -> u32 {
    nested_struct_drop(core::hint::black_box(1))
}
pub fn miri_nested_struct_drop_ub() -> u32 {
    nested_struct_drop(core::hint::black_box(0))
}
pub fn miri_tuple_drop_ok() -> u32 {
    tuple_drop(core::hint::black_box(1))
}
pub fn miri_tuple_drop_ub() -> u32 {
    tuple_drop(core::hint::black_box(0))
}
pub fn miri_array_drop_ok() -> u32 {
    array_drop(core::hint::black_box(1))
}
pub fn miri_array_drop_ub() -> u32 {
    array_drop(core::hint::black_box(0))
}
pub fn miri_option_drop_some_ok() -> u32 {
    option_drop(core::hint::black_box(true), core::hint::black_box(1))
}
pub fn miri_option_drop_some_ub() -> u32 {
    option_drop(core::hint::black_box(true), core::hint::black_box(0))
}
pub fn miri_option_drop_none_ok() -> u32 {
    option_drop(core::hint::black_box(false), core::hint::black_box(0))
}
pub fn miri_choice_enum_drop_one_ok() -> u32 {
    choice_enum_drop(core::hint::black_box(true))
}
pub fn miri_choice_enum_drop_empty_ok() -> u32 {
    choice_enum_drop(core::hint::black_box(false))
}
pub fn miri_composite_manually_drop_ok() -> u32 {
    composite_manually_drop(core::hint::black_box(1))
}
pub fn miri_composite_manually_drop_ub() -> u32 {
    composite_manually_drop(core::hint::black_box(0))
}
pub fn miri_mem_drop_explicit_ok() -> u32 {
    mem_drop_explicit(core::hint::black_box(1))
}
pub fn miri_mem_drop_explicit_ub() -> u32 {
    mem_drop_explicit(core::hint::black_box(0))
}
"#;

const USER_DROP_TB_V3_SRC: &str = r#"
use core::cell::{Cell, Ref, RefMut};

pub fn tb_cell_ref_drop<'a>(r: Ref<'a, u32>, borrow_cell: &'a Cell<isize>) -> u32 {
    core::mem::drop(r);
    borrow_cell.get() as u32
}

pub fn tb_cell_ref_mut_drop<'a>(r: RefMut<'a, u32>, borrow_cell: &'a Cell<isize>) -> u32 {
    {
        let _rm = r;
    }
    borrow_cell.get() as u32
}
"#;

const USER_DROP_TB_V3_MIRI_WRAPPERS: &str = r#"
pub fn miri_tb_cell_ref_drop() -> u32 {
    let rc = core::cell::RefCell::new(core::hint::black_box(7u32));
    let r1 = rc.borrow();
    let r2 = rc.borrow();
    core::mem::drop(r2);
    let still_borrowed = u32::from(rc.try_borrow_mut().is_err());
    core::mem::drop(r1);
    assert!(rc.try_borrow_mut().is_ok());
    still_borrowed
}

pub fn miri_tb_cell_ref_mut_drop() -> u32 {
    let rc = core::cell::RefCell::new(core::hint::black_box(7u32));
    {
        let _rm = rc.borrow_mut();
    }
    u32::from(rc.try_borrow_mut().is_err())
}
"#;

#[derive(Clone, Copy)]
enum ProbeExpect {
    Ok(u32),
    Ub,
}

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

fn alloc_mut_u32(id: u64, val: u32) -> LeanAllocation {
    LeanAllocation {
        alloc_id: id,
        align_log2: 2,
        mutability: LeanMutability::Mut,
        bytes: le_bytes_with_prov(&val.to_le_bytes(), None),
        live: true,
    }
}

fn alloc_mut_isize(id: u64, val: isize) -> LeanAllocation {
    let raw = (val as i64).to_le_bytes();
    LeanAllocation {
        alloc_id: id,
        align_log2: 3,
        mutability: LeanMutability::Mut,
        bytes: le_bytes_with_prov(&raw, None),
        live: true,
    }
}

fn ptr_alloc(alloc_id: u64) -> LeanVal {
    LeanVal::Ptr(LeanPtrVal {
        alloc_id: Some(alloc_id),
        offset_bytes: 0,
        width: LeanIntWidth::Isize,
    })
}

#[test]
fn user_drop_elaboration_v2_and_tb_v3_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-user-drop-")
        .tempdir()
        .expect("create user_drop differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");

    // -------------------------------------------------------------------------
    // Part 1: Profile v2 (`--panic=abort`) differential probes
    // -------------------------------------------------------------------------
    let cap_v2_dir = work_dir.join("user_drop_v2_cap");
    fs::create_dir_all(&cap_v2_dir).expect("create v2 capture subdir");
    let v2_src_path = cap_v2_dir.join("user_drop_v2.rs");
    fs::write(&v2_src_path, USER_DROP_V2_SRC).expect("write user_drop_v2.rs");
    let v2_selected = [
        "nested_struct_drop",
        "tuple_drop",
        "array_drop",
        "option_drop",
        "choice_enum_drop",
        "composite_manually_drop",
        "composite_manually_drop_box",
        "mem_drop_explicit",
    ];
    let compiled_v2 =
        env.capture_and_compile_v2(&cap_v2_dir, "user_drop_v2", &v2_src_path, &v2_selected);

    let v2_probes: Vec<(&str, &str, LeanQuery, ProbeExpect)> = vec![
        (
            "nested_struct_drop_ok",
            "nested_struct_drop",
            LeanQuery { args: vec![s_u32(1)], caller_mem: vec![] },
            ProbeExpect::Ok(11),
        ),
        (
            "nested_struct_drop_ub",
            "nested_struct_drop",
            LeanQuery { args: vec![s_u32(0)], caller_mem: vec![] },
            ProbeExpect::Ub,
        ),
        (
            "tuple_drop_ok",
            "tuple_drop",
            LeanQuery { args: vec![s_u32(1)], caller_mem: vec![] },
            ProbeExpect::Ok(12),
        ),
        (
            "tuple_drop_ub",
            "tuple_drop",
            LeanQuery { args: vec![s_u32(0)], caller_mem: vec![] },
            ProbeExpect::Ub,
        ),
        (
            "array_drop_ok",
            "array_drop",
            LeanQuery { args: vec![s_u32(1)], caller_mem: vec![] },
            ProbeExpect::Ok(13),
        ),
        (
            "array_drop_ub",
            "array_drop",
            LeanQuery { args: vec![s_u32(0)], caller_mem: vec![] },
            ProbeExpect::Ub,
        ),
        (
            "option_drop_some_ok",
            "option_drop",
            LeanQuery { args: vec![LeanVal::Bool(true), s_u32(1)], caller_mem: vec![] },
            ProbeExpect::Ok(14),
        ),
        (
            "option_drop_some_ub",
            "option_drop",
            LeanQuery { args: vec![LeanVal::Bool(true), s_u32(0)], caller_mem: vec![] },
            ProbeExpect::Ub,
        ),
        (
            "option_drop_none_ok",
            "option_drop",
            LeanQuery { args: vec![LeanVal::Bool(false), s_u32(0)], caller_mem: vec![] },
            ProbeExpect::Ok(14),
        ),
        (
            "choice_enum_drop_one_ok",
            "choice_enum_drop",
            LeanQuery { args: vec![LeanVal::Bool(true)], caller_mem: vec![] },
            ProbeExpect::Ok(15),
        ),
        (
            "choice_enum_drop_empty_ok",
            "choice_enum_drop",
            LeanQuery { args: vec![LeanVal::Bool(false)], caller_mem: vec![] },
            ProbeExpect::Ok(15),
        ),
        (
            "composite_manually_drop_ok",
            "composite_manually_drop",
            LeanQuery { args: vec![s_u32(1)], caller_mem: vec![] },
            ProbeExpect::Ok(16),
        ),
        (
            "composite_manually_drop_ub",
            "composite_manually_drop",
            LeanQuery { args: vec![s_u32(0)], caller_mem: vec![] },
            ProbeExpect::Ub,
        ),
        (
            "mem_drop_explicit_ok",
            "mem_drop_explicit",
            LeanQuery { args: vec![s_u32(1)], caller_mem: vec![] },
            ProbeExpect::Ok(17),
        ),
        (
            "mem_drop_explicit_ub",
            "mem_drop_explicit",
            LeanQuery { args: vec![s_u32(0)], caller_mem: vec![] },
            ProbeExpect::Ub,
        ),
    ];

    let mut v2_batch = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, expect) in &v2_probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *expect {
            ProbeExpect::Ok(expected) => format!(
                "isScalar {} {expected} (runCase prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0
            ),
            ProbeExpect::Ub => format!("isUb (runCase prog_{func} {q_lit})"),
        };
        v2_batch.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    // Also verify `composite_manually_drop_box` returns 18 cleanly in Lean
    // (`ManuallyDrop<Box<u8>>` is intentionally leaked, so we verify Lean
    // directly without Miri leak-check failure).
    let q_empty = render_lean_query_literal(&LeanQuery { args: vec![], caller_mem: vec![] });
    v2_batch.push_str(&format!(
        "theorem case_composite_manually_drop_box_ok : isScalar {} 18 \
         (runCase prog_composite_manually_drop_box {q_empty}) = true := by decide +kernel\n",
        width_str(LeanIntWidth::I32).0
    ));
    env.check_lean_file(&cap_v2_dir, &compiled_v2.lean_path, "UserDropV2Matrix.lean", &v2_batch);

    let v2_miri_path = work_dir.join("user_drop_v2_miri.rs");
    fs::write(&v2_miri_path, format!("{USER_DROP_V2_SRC}\n{USER_DROP_V2_MIRI_WRAPPERS}"))
        .expect("write v2 miri source");
    let v2_miri_cases: Vec<_> = v2_probes
        .iter()
        .map(|(id, _, _, expect)| match *expect {
            ProbeExpect::Ok(expected) => mk_miri_case(
                id,
                &v2_miri_path,
                &format!("miri_{id}"),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(expected) }),
            ),
            ProbeExpect::Ub => {
                mk_miri_case(id, &v2_miri_path, &format!("miri_{id}"), Expectation::Ub, None)
            }
        })
        .collect();
    let v2_miri_out = env.miri_session.run_cases(&v2_miri_cases).expect("run v2 user_drop miri");
    for (id, _, _, expect) in &v2_probes {
        let miri = &v2_miri_out[*id];
        match *expect {
            ProbeExpect::Ok(expected) => {
                let miri_leg = observed_to_leg(miri);
                let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: IntKind::U32,
                    bits: u128::from(expected),
                }));
                let mirror_leg = LegOutcome::Unsupported("mir_eval_user_drop_lag".into());
                let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
                assert!(
                    !v.blocks_merge && v.disposition == ThreeWayDisposition::MirrorLag,
                    "v2 {id}: miri={miri_leg:?} lean={lean_leg:?} verdict={v:?}"
                );
            }
            ProbeExpect::Ub => {
                assert!(
                    matches!(miri, ObservedOutcome::UndefinedBehavior { .. }),
                    "v2 {id}: live Miri must report UB, got {miri:?}"
                );
            }
        }
    }

    // -------------------------------------------------------------------------
    // Part 2: Profile v3 Tree Borrows (`--experimental-tree-borrows`,
    // `--panic=abort`)
    // -------------------------------------------------------------------------
    let cap_v3_dir = work_dir.join("user_drop_v3_cap");
    fs::create_dir_all(&cap_v3_dir).expect("create v3 capture subdir");
    let v3_src_path = cap_v3_dir.join("user_drop_v3.rs");
    fs::write(&v3_src_path, USER_DROP_TB_V3_SRC).expect("write user_drop_v3.rs");
    let v3_selected = ["tb_cell_ref_drop", "tb_cell_ref_mut_drop"];
    let out_v3_dir = cap_v3_dir.join("out");
    let mut cmd = Command::new(&env.lean_session.capture_bin);
    cmd.arg("capture")
        .arg("--experimental-tree-borrows")
        .arg("--crate-root")
        .arg(&v3_src_path)
        .arg("--crate-name")
        .arg("user_drop_v3")
        .arg("--target")
        .arg("x86_64-unknown-linux-gnu")
        .arg("--panic")
        .arg("abort")
        .arg("--out-dir")
        .arg(&out_v3_dir)
        .arg("--sysroot")
        .arg(&env.lean_session.rust_sysroot)
        .arg("--source-file")
        .arg(&v3_src_path)
        .env("PATH", &env.lean_session.child_path);
    if !env.lean_session.ld_library_path.is_empty() {
        cmd.env("LD_LIBRARY_PATH", &env.lean_session.ld_library_path);
    }
    for func in v3_selected {
        cmd.arg("--select").arg(func);
    }
    let out = cmd.current_dir(&cap_v3_dir).output().expect("run TB user_drop capture");
    assert!(
        out.status.success(),
        "TB user_drop capture failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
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

    let olean_dir = cap_v3_dir.join("olean_user_drop_v3");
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
            env.compile_lean_to_olean(&cap_v3_dir, &lean_out_dir, &lean_path, &shard, &shard_olean);
        }
    }
    env.compile_lean_to_olean(
        &cap_v3_dir,
        &lean_out_dir,
        &lean_path,
        &captured_lean,
        &olean_dir.join("Captured.olean"),
    );

    let entries_lean = lean_out_dir.join("Entries.lean");
    let mut entries_src = String::from("import Captured\n\n");
    for func in v3_selected {
        let body_id = body_ids_by_fn[func];
        entries_src.push_str(&format!(
            "def prog_{func} : Trusted.MirAst.Program :=\n\
             \x20 {{ Captured.program with entryDefId := {body_id} }}\n\n"
        ));
    }
    fs::write(&entries_lean, entries_src).expect("write v3 Entries.lean");
    env.compile_lean_to_olean(
        &cap_v3_dir,
        &lean_out_dir,
        &lean_path,
        &entries_lean,
        &olean_dir.join("Entries.olean"),
    );

    // `Ref<'a, u32>` = `{ value: NonNull<u32>, borrow: BorrowRef<'a> }`
    // `RefMut<'a, u32>` = `{ value, borrow: BorrowRefMut<'a>, marker: () }`
    let ref_val = LeanVal::Tuple(vec![ptr_alloc(1), LeanVal::Tuple(vec![ptr_alloc(2)])]);
    let ref_mut_val =
        LeanVal::Tuple(vec![ptr_alloc(1), LeanVal::Tuple(vec![ptr_alloc(2)]), LeanVal::Unit]);

    let v3_probes: Vec<(&str, &str, LeanQuery, u32)> = vec![
        (
            "tb_cell_ref_drop",
            "tb_cell_ref_drop",
            LeanQuery {
                args: vec![ref_val, ptr_alloc(2)],
                caller_mem: vec![alloc_mut_u32(1, 7), alloc_mut_isize(2, 2)],
            },
            1,
        ),
        (
            "tb_cell_ref_mut_drop",
            "tb_cell_ref_mut_drop",
            LeanQuery {
                args: vec![ref_mut_val, ptr_alloc(2)],
                caller_mem: vec![alloc_mut_u32(1, 7), alloc_mut_isize(2, -1)],
            },
            0,
        ),
    ];

    let mut v3_batch = format!("{TB_DROP_LEAN_PREAMBLE}\n");
    for (id, func, query, expected) in &v3_probes {
        let q_lit = render_lean_query_literal(query);
        v3_batch.push_str(&format!(
            "theorem case_{id} : isScalarTb {} {expected} (runCaseTb prog_{func} {q_lit}) = true := by decide +kernel\n",
            width_str(LeanIntWidth::I32).0
        ));
    }
    env.check_lean_file(&cap_v3_dir, &lean_path, "UserDropTbV3Matrix.lean", &v3_batch);

    let v3_miri_path = work_dir.join("user_drop_v3_miri.rs");
    fs::write(&v3_miri_path, format!("{USER_DROP_TB_V3_SRC}\n{USER_DROP_TB_V3_MIRI_WRAPPERS}"))
        .expect("write v3 miri source");
    let v3_miri_cases: Vec<_> = v3_probes
        .iter()
        .map(|(id, _, _, expected)| {
            mk_miri_case(
                id,
                &v3_miri_path,
                &format!("miri_{id}"),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(*expected) }),
            )
        })
        .collect();
    let v3_miri_out = env.miri_session.run_cases(&v3_miri_cases).expect("run v3 user_drop miri");
    for (id, _, _, expected) in &v3_probes {
        let miri_leg = observed_to_leg(&v3_miri_out[*id]);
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
