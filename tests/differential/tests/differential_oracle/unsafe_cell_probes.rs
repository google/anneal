// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri (`-Zmiri-tree-borrows`) + Lean `decide +kernel` differential
//! probes for `core::cell::UnsafeCell<T>` and `core::cell::Cell<T>` interior
//! mutability via `Captured.tbProgramMeta` per-byte freeze maps
//! (`MirProfileV3Tb`):
//!
//! Positive controls (both live Miri and Lean return exact value):
//! 1. `uc_write_shared`: interior-mutability write + read via
//!    `&UnsafeCell<u32>`.
//! 2. `uc_lifecycle`: `UnsafeCell::new`, `get_mut`, `raw_get`, `into_inner`.
//! 3. `mixed_cell_ok`: write to `UnsafeCell<u32>` field of
//!    `&Mixed { frozen, cell }`.
//! 4. `tuple_cell_ok`: write to `UnsafeCell<u32>` field of
//!    `&(u32, UnsafeCell<u32>)`.
//! 5. `cell_roundtrip`: `Cell::{replace, set, get}` through `&Cell<u32>`.
//! 6. `zc_wrap_ok`: `#[repr(transparent)]` `zerocopy`-style `UnsafeCell`
//!    wrapper.
//!
//! Negative UB controls (both live Miri and Lean fault `.undefined`):
//! 7. `write_frozen_ref_ub`: write through `&u32` without `UnsafeCell`.
//! 8. `mixed_write_frozen_field_ub`: write to frozen field `m.frozen` of
//!    `&Mixed`.
//! 9. `uc_aliased_mut_ub`: alternating writes through aliased `&mut u32`
//!    derived from `&UnsafeCell<u32>`.

#![forbid(unsafe_code)]

use std::{collections::BTreeMap, fs, path::PathBuf, process::Command};

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanAllocByte, LeanAllocation, LeanIntWidth, LeanMutability, LeanPtrVal, LeanQuery,
        LeanVal, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};
use serde_json::Value;

use super::prov_scalar_and_ptr_splice_probes::{
    LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg, render_lean_query_literal,
    scalar_val, width_str,
};

const TB_BATCH_LEAN_PREAMBLE: &str = "\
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
  | .ok s0 => execProgTb 256 p Captured.tbProgramMeta s0

private noncomputable def isScalarTb (w : IntWidth) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isUbTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false
";

const UNSAFE_CELL_V3_SRC: &str = r#"
use core::cell::{Cell, UnsafeCell};

#[repr(C)]
pub struct Mixed {
    pub frozen: u32,
    pub cell: UnsafeCell<u32>,
}

#[repr(transparent)]
pub struct ZcCellWrap(pub UnsafeCell<u32>);

pub fn uc_write_shared(c: &UnsafeCell<u32>, v: u32) -> u32 {
    unsafe {
        *c.get() = v;
        *c.get()
    }
}

pub fn uc_lifecycle(x: u32) -> u32 {
    let mut c = UnsafeCell::new(x);
    *c.get_mut() = x.wrapping_add(1);
    let p = UnsafeCell::raw_get(&raw const c);
    unsafe {
        *p = (*p).wrapping_add(2);
    }
    c.into_inner()
}

pub fn mixed_cell_ok(m: &Mixed, v: u32) -> u32 {
    unsafe {
        *m.cell.get() = v;
        m.frozen.wrapping_add(*m.cell.get())
    }
}

pub fn tuple_cell_ok(p: &(u32, UnsafeCell<u32>), v: u32) -> u32 {
    unsafe {
        *p.1.get() = v;
        p.0.wrapping_add(*p.1.get())
    }
}

pub fn cell_roundtrip(c: &Cell<u32>, v: u32) -> u32 {
    let old = c.replace(v);
    c.set(old.wrapping_add(v));
    c.get()
}

pub fn zc_wrap_ok(w: &ZcCellWrap, v: u32) -> u32 {
    unsafe {
        *w.0.get() = v;
        *w.0.get()
    }
}

pub fn write_frozen_ref_ub(r: &u32, v: u32) -> u32 {
    let p = (&raw const *r) as *mut u32;
    unsafe {
        *p = v;
        *r
    }
}

pub fn mixed_write_frozen_field_ub(m: &Mixed, v: u32) -> u32 {
    let p = (&raw const m.frozen) as *mut u32;
    unsafe {
        *p = v;
        m.frozen
    }
}

pub fn uc_aliased_mut_ub(c: &UnsafeCell<u32>) -> u32 {
    unsafe {
        let p = c.get();
        let m1: &mut u32 = &mut *p;
        let m2: &mut u32 = &mut *p;
        *m1 = 1;
        *m2 = 2;
        *m1 = 3;
        *m1
    }
}
"#;

const UNSAFE_CELL_MIRI_SRC: &str = r#"
use core::cell::{Cell, UnsafeCell};

#[repr(C)]
struct Mixed {
    frozen: u32,
    cell: UnsafeCell<u32>,
}

#[repr(transparent)]
struct ZcCellWrap(UnsafeCell<u32>);

#[inline(never)]
fn uc_write_shared(c: &UnsafeCell<u32>, v: u32) -> u32 {
    unsafe {
        *c.get() = v;
        *c.get()
    }
}

#[inline(never)]
fn uc_lifecycle(x: u32) -> u32 {
    let mut c = UnsafeCell::new(x);
    *c.get_mut() = x.wrapping_add(1);
    let p = UnsafeCell::raw_get(&raw const c);
    unsafe {
        *p = (*p).wrapping_add(2);
    }
    c.into_inner()
}

#[inline(never)]
fn mixed_cell_ok(m: &Mixed, v: u32) -> u32 {
    unsafe {
        *m.cell.get() = v;
        m.frozen.wrapping_add(*m.cell.get())
    }
}

#[inline(never)]
fn tuple_cell_ok(p: &(u32, UnsafeCell<u32>), v: u32) -> u32 {
    unsafe {
        *p.1.get() = v;
        p.0.wrapping_add(*p.1.get())
    }
}

#[inline(never)]
fn cell_roundtrip(c: &Cell<u32>, v: u32) -> u32 {
    let old = c.replace(v);
    c.set(old.wrapping_add(v));
    c.get()
}

#[inline(never)]
fn zc_wrap_ok(w: &ZcCellWrap, v: u32) -> u32 {
    unsafe {
        *w.0.get() = v;
        *w.0.get()
    }
}

#[inline(never)]
fn write_frozen_ref_ub(r: &u32, v: u32) -> u32 {
    let p = (&raw const *r) as *mut u32;
    unsafe {
        *p = v;
        *r
    }
}

#[inline(never)]
fn mixed_write_frozen_field_ub(m: &Mixed, v: u32) -> u32 {
    let p = (&raw const m.frozen) as *mut u32;
    unsafe {
        *p = v;
        m.frozen
    }
}

#[inline(never)]
fn uc_aliased_mut_ub(c: &UnsafeCell<u32>) -> u32 {
    unsafe {
        let p = c.get();
        let m1: &mut u32 = &mut *p;
        let m2: &mut u32 = &mut *p;
        *m1 = 1;
        *m2 = 2;
        *m1 = 3;
        *m1
    }
}

pub fn miri_uc_write_shared_ok() -> u32 {
    let c = UnsafeCell::new(core::hint::black_box(10u32));
    uc_write_shared(&c, core::hint::black_box(42))
}

pub fn miri_uc_lifecycle_ok() -> u32 {
    uc_lifecycle(core::hint::black_box(10))
}

pub fn miri_mixed_cell_ok() -> u32 {
    let m = Mixed {
        frozen: core::hint::black_box(10),
        cell: UnsafeCell::new(core::hint::black_box(20)),
    };
    mixed_cell_ok(&m, core::hint::black_box(55))
}

pub fn miri_tuple_cell_ok() -> u32 {
    let p = (core::hint::black_box(10u32), UnsafeCell::new(core::hint::black_box(20u32)));
    tuple_cell_ok(&p, core::hint::black_box(77))
}

pub fn miri_cell_roundtrip_ok() -> u32 {
    let c = Cell::new(core::hint::black_box(10u32));
    cell_roundtrip(&c, core::hint::black_box(30))
}

pub fn miri_zc_wrap_ok() -> u32 {
    let w = ZcCellWrap(UnsafeCell::new(core::hint::black_box(5u32)));
    zc_wrap_ok(&w, core::hint::black_box(99))
}

pub fn miri_write_frozen_ref_ub() -> u32 {
    let x = core::hint::black_box(10u32);
    write_frozen_ref_ub(&x, core::hint::black_box(99))
}

pub fn miri_mixed_write_frozen_field_ub() -> u32 {
    let m = Mixed {
        frozen: core::hint::black_box(10),
        cell: UnsafeCell::new(core::hint::black_box(20)),
    };
    mixed_write_frozen_field_ub(&m, core::hint::black_box(99))
}

pub fn miri_uc_aliased_mut_ub() -> u32 {
    let c = UnsafeCell::new(core::hint::black_box(10u32));
    uc_aliased_mut_ub(&c)
}
"#;

fn s_u32(v: u32) -> LeanVal {
    scalar_val(LeanIntWidth::I32, u128::from(v))
}

fn u32_bytes(v: u32) -> Vec<LeanAllocByte> {
    v.to_le_bytes().into_iter().map(|b| LeanAllocByte::Init { byte: b, prov: None }).collect()
}

fn ptr_alloc(alloc_id: u64) -> LeanVal {
    LeanVal::Ptr(LeanPtrVal {
        alloc_id: Some(alloc_id),
        offset_bytes: 0,
        width: LeanIntWidth::Isize,
    })
}

fn mut_alloc(alloc_id: u64, bytes: Vec<LeanAllocByte>) -> LeanAllocation {
    LeanAllocation { alloc_id, align_log2: 2, mutability: LeanMutability::Mut, bytes, live: true }
}

#[derive(Clone, Copy)]
enum ProbeKind {
    Ok(u32),
    Ub,
}

#[test]
fn unsafe_cell_tree_borrows_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-unsafecell-tb-")
        .tempdir()
        .expect("create UnsafeCell TB differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("unsafecell_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("unsafecell_v3.rs");
    fs::write(&src_path, UNSAFE_CELL_V3_SRC).expect("write unsafecell_v3.rs");
    let selected = [
        "uc_write_shared",
        "uc_lifecycle",
        "mixed_cell_ok",
        "tuple_cell_ok",
        "cell_roundtrip",
        "zc_wrap_ok",
        "write_frozen_ref_ub",
        "mixed_write_frozen_field_ub",
        "uc_aliased_mut_ub",
    ];

    let out_dir = cap_dir.join("out");
    let mut cmd = Command::new(&env.lean_session.capture_bin);
    cmd.arg("capture")
        .arg("--experimental-tree-borrows")
        .arg("--crate-root")
        .arg(&src_path)
        .arg("--crate-name")
        .arg("unsafecell_v3")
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
    let out = cmd
        .current_dir(&cap_dir)
        .output()
        .expect("run anneal-rustc-capture --experimental-tree-borrows");
    assert!(
        out.status.success(),
        "TB capture failed ({:?}):\nstdout:\n{}\nstderr:\n{}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let status_json: Value =
        serde_json::from_slice(&out.stdout).expect("parse capture stdout JSON");
    assert_eq!(status_json["status"], "captured", "{status_json}");

    let capture_json = PathBuf::from(status_json["capture"].as_str().expect("capture JSON path"));
    let captured_lean = PathBuf::from(status_json["lean"].as_str().expect("captured Lean path"));
    let lean_out_dir = captured_lean.parent().expect("captured Lean parent").to_path_buf();

    let cap_doc: Value =
        serde_json::from_slice(&fs::read(&capture_json).expect("read capture.json"))
            .expect("parse capture.json");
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
    for func in selected {
        assert!(
            body_ids_by_fn.contains_key(func),
            "captured bodies missing {func}: {body_ids_by_fn:?}"
        );
    }

    let olean_dir = cap_dir.join("olean_unsafecell_v3");
    fs::create_dir_all(&olean_dir).expect("create olean dir");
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
    for (name, body_id) in &body_ids_by_fn {
        if !selected.contains(&name.as_str()) {
            continue;
        }
        entries_src.push_str(&format!(
            "def prog_{name} : Trusted.MirAst.Program :=\n\
             \x20 {{ Captured.program with entryDefId := {body_id} }}\n\n"
        ));
    }
    fs::write(&entries_lean, entries_src).expect("write Entries.lean");
    env.compile_lean_to_olean(
        &cap_dir,
        &lean_out_dir,
        &lean_path,
        &entries_lean,
        &olean_dir.join("Entries.olean"),
    );

    let mut pair_bytes = u32_bytes(10);
    pair_bytes.extend(u32_bytes(20));

    let probes: Vec<(&str, &str, LeanQuery, ProbeKind)> = vec![
        (
            "uc_write_shared_ok",
            "uc_write_shared",
            LeanQuery {
                args: vec![ptr_alloc(1), s_u32(42)],
                caller_mem: vec![mut_alloc(1, u32_bytes(10))],
            },
            ProbeKind::Ok(42),
        ),
        (
            "uc_lifecycle_ok",
            "uc_lifecycle",
            LeanQuery { args: vec![s_u32(10)], caller_mem: vec![] },
            ProbeKind::Ok(13),
        ),
        (
            "mixed_cell_ok",
            "mixed_cell_ok",
            LeanQuery {
                args: vec![ptr_alloc(1), s_u32(55)],
                caller_mem: vec![mut_alloc(1, pair_bytes.clone())],
            },
            ProbeKind::Ok(65),
        ),
        (
            "tuple_cell_ok",
            "tuple_cell_ok",
            LeanQuery {
                args: vec![ptr_alloc(1), s_u32(77)],
                caller_mem: vec![mut_alloc(1, pair_bytes.clone())],
            },
            ProbeKind::Ok(87),
        ),
        (
            "cell_roundtrip_ok",
            "cell_roundtrip",
            LeanQuery {
                args: vec![ptr_alloc(1), s_u32(30)],
                caller_mem: vec![mut_alloc(1, u32_bytes(10))],
            },
            ProbeKind::Ok(40),
        ),
        (
            "zc_wrap_ok",
            "zc_wrap_ok",
            LeanQuery {
                args: vec![ptr_alloc(1), s_u32(99)],
                caller_mem: vec![mut_alloc(1, u32_bytes(5))],
            },
            ProbeKind::Ok(99),
        ),
        (
            "write_frozen_ref_ub",
            "write_frozen_ref_ub",
            LeanQuery {
                args: vec![ptr_alloc(1), s_u32(99)],
                caller_mem: vec![mut_alloc(1, u32_bytes(10))],
            },
            ProbeKind::Ub,
        ),
        (
            "mixed_write_frozen_field_ub",
            "mixed_write_frozen_field_ub",
            LeanQuery {
                args: vec![ptr_alloc(1), s_u32(99)],
                caller_mem: vec![mut_alloc(1, pair_bytes)],
            },
            ProbeKind::Ub,
        ),
        (
            "uc_aliased_mut_ub",
            "uc_aliased_mut_ub",
            LeanQuery { args: vec![ptr_alloc(1)], caller_mem: vec![mut_alloc(1, u32_bytes(10))] },
            ProbeKind::Ub,
        ),
    ];

    let mut batch_lean = format!("{TB_BATCH_LEAN_PREAMBLE}\n");
    for (id, func, query, kind) in &probes {
        let q_lit = render_lean_query_literal(query);
        let check = match *kind {
            ProbeKind::Ok(bits) => format!(
                "isScalarTb {} {bits} (runCaseTb prog_{func} {q_lit})",
                width_str(LeanIntWidth::I32).0
            ),
            ProbeKind::Ub => format!("isUbTb (runCaseTb prog_{func} {q_lit})"),
        };
        batch_lean.push_str(&format!("theorem case_{id} : {check} = true := by decide +kernel\n"));
    }
    env.check_lean_file(&cap_dir, &lean_path, "UnsafeCellTbMatrix.lean", &batch_lean);

    let miri_src_path = work_dir.join("unsafecell_miri.rs");
    fs::write(&miri_src_path, UNSAFE_CELL_MIRI_SRC).expect("write Miri source");
    let miri_cases: Vec<_> = probes
        .iter()
        .map(|(id, _, _, kind)| {
            let miri_fn = format!("miri_{id}");
            match *kind {
                ProbeKind::Ok(v) => mk_miri_case(
                    id,
                    &miri_src_path,
                    &miri_fn,
                    Expectation::Pass,
                    Some(MirValue::Int { int_kind: IntKind::U32, bits: u128::from(v) }),
                ),
                ProbeKind::Ub => mk_miri_case(id, &miri_src_path, &miri_fn, Expectation::Ub, None),
            }
        })
        .collect();
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for UnsafeCell TB probes");

    for (id, _, _, kind) in &probes {
        let miri = &miri_outcomes[*id];
        match *kind {
            ProbeKind::Ok(v) => {
                let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
                    int_kind: IntKind::U32,
                    bits: u128::from(v),
                }));
                let miri_leg = observed_to_leg(miri);
                let mirror_leg = LegOutcome::Unsupported("mir_eval_tb_v3_lag".into());
                let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
                assert!(
                    !v.blocks_merge,
                    "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
                     mirror={mirror_leg:?} verdict={v:?}"
                );
                assert_eq!(
                    v.disposition,
                    ThreeWayDisposition::MirrorLag,
                    "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
                );
            }
            ProbeKind::Ub => {
                assert!(
                    matches!(miri, ObservedOutcome::UndefinedBehavior { .. }),
                    "{id}: live Miri (-Zmiri-tree-borrows) must report UB, got {miri:?}"
                );
            }
        }
    }
}
