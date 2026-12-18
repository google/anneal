// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for CLI arg/body/probe/reproducer edge behavior, `ops`
//! shifts and booleans, memory alignment fault classes, and `check_val` tuple
//! guards.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, ConstLit, CoreCallOp, FaultKind, IntTy,
    IntWidth, MemPlace, MemoryState, Mutability, Operand, PanicStrategy, Place, Program, Rvalue,
    ScalarVal, Scope, Statement, Terminator, Ty, UbClass, UnwindAction, Val, check_val,
    eval_bin_op, offset_is_aligned,
};

const U8: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U64: IntTy = IntTy { width: IntWidth::I64, signed: false };
const USIZE: IntTy = IntTy { width: IntWidth::Isize, signed: false };

static NEXT_DIR: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        loop {
            let n = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
            let p = std::env::temp_dir().join(format!("mir-eval-edges-{}-{n}", std::process::id()));
            match fs::create_dir(&p) {
                Ok(()) => return Self(p),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create temp dir {}: {e}", p.display()),
            }
        }
    }

    fn write_program(&self, name: &str, prog: &Program) -> PathBuf {
        let p = self.0.join(name);
        let json = serde_json::to_string(prog).expect("serialize program");
        fs::write(&p, json).expect("write program json");
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-mir-eval")).args(args).output().expect("run cli")
}

fn copy_1_to_0() -> Block {
    let op = Operand::Copy { local: 1, projection: Vec::new() };
    let val = Rvalue::Use { operand: op, with_retag: false };
    let stmt = Statement::Assign { local: 0, projection: Vec::new(), value: val };
    Block { statements: vec![stmt], terminator: Terminator::Ret, cleanup: false }
}

fn scalar_id_body(identity: &str, ty: Ty) -> Body {
    let local_tys = vec![ty.clone(), ty];
    Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys,
        blocks: vec![copy_1_to_0()],
        identity: identity.into(),
    }
}

fn assert_fail_body(identity: &str, is_unsafe: bool) -> Body {
    let cond = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
    let term = Terminator::Assert {
        cond,
        expected: true,
        msg: AssertKind::BoundsCheck,
        target: 0,
        unwind: UnwindAction::Continue,
    };
    let blocks = vec![Block { statements: Vec::new(), terminator: term, cleanup: false }];
    Body { arg_count: 0, is_unsafe, local_tys: vec![Ty::Unit], blocks, identity: identity.into() }
}

fn make_program(bodies: Vec<Body>, profile: u32, entry: u32, panic: PanicStrategy) -> Program {
    let mut roots = BTreeSet::new();
    for b in &bodies {
        if let Some(r) = b.identity.strip_prefix("rust-path-v1::") {
            roots.insert(r.to_owned());
        }
    }
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: entry,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic,
        has_local_panic_handler: false,
        mir_profile_version: profile,
    }
}

fn assert_arg_rejected(path: &Path, body: &str, arg: &str, needle: &str) {
    let p = path.to_str().expect("utf-8 path");
    let out = cli(&["eval", p, "--body", body, "--arg", arg]);
    assert!(!out.status.success(), "expected failure for {body} --arg {arg}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(needle), "stderr={stderr}");
}

#[test]
fn cli_body_bounds_typed_args_and_panic_unwind() {
    let dir = TempDir::new();
    let multi_body = Body {
        arg_count: 5,
        is_unsafe: false,
        local_tys: vec![
            Ty::Int(U64),
            Ty::Int(U64),
            Ty::Int(USIZE),
            Ty::Int(IntTy { width: IntWidth::I16, signed: true }),
            Ty::Int(IntTy { width: IntWidth::I64, signed: true }),
            Ty::Unit,
        ],
        blocks: vec![copy_1_to_0()],
        identity: "rust-path-v1::demo::typed_five".into(),
    };
    let ok = dir.write_program(
        "ok.json",
        &make_program(vec![multi_body.clone()], 1, 0, PanicStrategy::Unwind),
    );
    let ok_s = ok.to_str().unwrap();

    // Positive control: valid `--arg` type prefixes and `--body 0`.
    let out = cli(&[
        "eval", ok_s, "--body", "0", "--arg", "u64:42", "--arg", "usize:7", "--arg", "i16:-3",
        "--arg", "i64:-9", "--arg", "unit:()",
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("RETURNED 42u64"), "stdout={stdout}");

    // Negative controls: bad prefixed values and OOB `--body 1`.
    let bad = cli(&[
        "eval", ok_s, "--arg", "u64:bad", "--arg", "usize:1", "--arg", "i16:0", "--arg", "i64:0",
        "--arg", "unit:()",
    ]);
    assert_eq!(bad.status.code(), Some(1));
    let bad_err = String::from_utf8_lossy(&bad.stderr);
    assert!(bad_err.contains("invalid unsigned integer 'bad'"), "stderr={bad_err}");
    let oob_sel = cli(&["eval", ok_s, "--body", "1"]);
    assert!(!oob_sel.status.success());
    assert!(String::from_utf8_lossy(&oob_sel.stderr).contains("body index 1 out of bounds"));

    // Default `entry_def_id == bodies.len()` must fail cleanly, not panic.
    let oob_def =
        dir.write_program("oob.json", &make_program(vec![multi_body], 1, 1, PanicStrategy::Unwind));
    let oob_out = cli(&["eval", oob_def.to_str().unwrap()]);
    assert!(!oob_out.status.success());
    let oob_err = String::from_utf8_lossy(&oob_out.stderr);
    assert!(oob_err.contains("default entry_def_id 1 out of bounds"), "stderr={oob_err}");

    // `--panic unwind` overrides `Abort` -> `requires -Cpanic=abort`.
    let p_path = dir.write_program(
        "panic.json",
        &make_program(vec![assert_fail_body("demo::p", false)], 2, 0, PanicStrategy::Abort),
    );
    let ps = p_path.to_str().unwrap();
    let unwind_out = cli(&["eval", ps, "--panic", "unwind"]);
    assert_eq!(
        unwind_out.status.code(),
        Some(3),
        "{}",
        String::from_utf8_lossy(&unwind_out.stderr)
    );
    let u_stdout = String::from_utf8_lossy(&unwind_out.stdout);
    assert!(u_stdout.contains("requires -Cpanic=abort"), "stdout={u_stdout}");
    assert_eq!(cli(&["eval", ps, "--panic", "abort"]).status.code(), Some(4));
    let bogus = cli(&["eval", ps, "--panic", "bogus"]);
    assert_eq!(bogus.status.code(), Some(1));
    let bogus_err = String::from_utf8_lossy(&bogus.stderr);
    assert!(
        bogus_err.contains("expected 'abort' or 'unwind' for --panic, got 'bogus'"),
        "stderr={bogus_err}"
    );
}

#[test]
fn cli_byte_slice_alloc_ids_and_arg_ty_guards() {
    let dir = TempDir::new();
    let mut_slice = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Slice { elem: Box::new(Ty::Int(U8)) }),
    };
    let slice_len = Terminator::CoreCall {
        op: CoreCallOp::SliceLen,
        args: vec![Operand::Copy { local: 1, projection: Vec::new() }],
        dst: Place::local(0),
        target: Some(1),
        unwind: UnwindAction::Unreachable,
    };
    let three_slices = Body {
        arg_count: 3,
        is_unsafe: false,
        local_tys: vec![Ty::Int(USIZE), mut_slice.clone(), mut_slice.clone(), mut_slice],
        blocks: vec![
            Block { statements: Vec::new(), terminator: slice_len, cleanup: false },
            Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
        ],
        identity: "rust-path-v1::demo::three_mut_slices".into(),
    };
    let u16_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(Ty::Int(IntTy { width: IntWidth::I16, signed: false })),
        }),
    };
    let u32_ty = Box::new(Ty::Int(IntTy { width: IntWidth::I32, signed: false }));
    let usize_ty = Box::new(Ty::Int(USIZE));
    let bodies = vec![
        three_slices,
        scalar_id_body("rust-path-v1::demo::rt_usize", Ty::RangeTo { elem: usize_ty.clone() }),
        scalar_id_body("rust-path-v1::demo::rf_usize", Ty::RangeFrom { elem: usize_ty }),
        scalar_id_body("rust-path-v1::demo::rt_u32", Ty::RangeTo { elem: u32_ty.clone() }),
        scalar_id_body("rust-path-v1::demo::rf_u32", Ty::RangeFrom { elem: u32_ty }),
        scalar_id_body("rust-path-v1::demo::slice_u16", u16_slice),
    ];
    let p = dir.write_program("v2_args.json", &make_program(bodies, 2, 0, PanicStrategy::Unwind));
    let ps = p.to_str().unwrap();

    // Three `&mut [u8]` CLI args must receive distinct alloc_ids (`2, 3, 4`).
    let mut three = vec![
        "eval",
        ps,
        "--body",
        "demo::three_mut_slices",
        "--arg",
        "[1,2]",
        "--arg",
        "[3]",
        "--arg",
        "[4]",
    ];
    let ok_three = cli(&three);
    assert_eq!(ok_three.status.code(), Some(0), "{}", String::from_utf8_lossy(&ok_three.stderr));
    assert!(String::from_utf8_lossy(&ok_three.stdout).contains("RETURNED 2usize"));
    three.push("--json");
    let ok_json = cli(&three);
    assert_eq!(ok_json.status.code(), Some(0));
    let j: serde_json::Value = serde_json::from_slice(&ok_json.stdout).unwrap();
    let allocs = j["final_state"]["caller_mem"]["allocations"].as_array().unwrap();
    let alloc_ids: Vec<u64> = allocs.iter().filter_map(|a| a["alloc_id"].as_u64()).collect();
    assert_eq!(alloc_ids, vec![2, 3, 4]);

    // Positive controls for valid `RangeTo<usize>` and `RangeFrom<usize>`.
    assert_eq!(
        cli(&["eval", ps, "--body", "demo::rt_usize", "--arg", "..5"]).status.code(),
        Some(0)
    );
    assert_eq!(
        cli(&["eval", ps, "--body", "demo::rf_usize", "--arg", "5.."]).status.code(),
        Some(0)
    );

    // Negative controls: `RangeTo<u32>`, `RangeFrom<u32>`, and `&[u16]` guards.
    let unsup = "CLI --arg parsing unsupported for parameter type";
    assert_arg_rejected(&p, "demo::rt_u32", "..5", unsup);
    assert_arg_rejected(&p, "demo::rf_u32", "5..", unsup);
    assert_arg_rejected(&p, "demo::slice_u16", "[1,2]", unsup);
}

#[test]
fn cli_probe_and_find_panic_exit_codes_and_unsafe_policy() {
    let dir = TempDir::new();
    let unsafe_panic = assert_fail_body("rust-path-v1::demo::unsafe_panic", true);
    let loop_body = Body {
        arg_count: 0,
        is_unsafe: false,
        local_tys: vec![Ty::Unit],
        blocks: vec![Block {
            statements: Vec::new(),
            terminator: Terminator::Goto { block: 0 },
            cleanup: false,
        }],
        identity: "rust-path-v1::demo::spin".into(),
    };
    let ok_body = scalar_id_body("rust-path-v1::demo::ok_u8", Ty::Int(U8));
    let unsup_param = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, Ty::Unsupported],
        blocks: vec![Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false }],
        identity: "rust-path-v1::demo::unsup_param".into(),
    };

    let p_unsafe = dir.write_program(
        "unsafe_panic.json",
        &make_program(vec![unsafe_panic], 2, 0, PanicStrategy::Abort),
    );
    let p_loop =
        dir.write_program("loop.json", &make_program(vec![loop_body], 1, 0, PanicStrategy::Unwind));
    let p_unsup = dir
        .write_program("unsup.json", &make_program(vec![unsup_param], 1, 0, PanicStrategy::Unwind));
    let p_ok =
        dir.write_program("ok.json", &make_program(vec![ok_body], 1, 0, PanicStrategy::Unwind));

    // `--find-panic` skips `unsafe fn` by default, and hits it with flag.
    let fp_skip = cli(&["probe", p_unsafe.to_str().unwrap(), "--find-panic"]);
    assert_eq!(fp_skip.status.code(), Some(0), "{}", String::from_utf8_lossy(&fp_skip.stderr));
    let fp_inc = cli(&["probe", p_unsafe.to_str().unwrap(), "--find-panic", "--include-unsafe"]);
    assert_eq!(fp_inc.status.code(), Some(4), "{}", String::from_utf8_lossy(&fp_inc.stderr));
    let fp_out = String::from_utf8_lossy(&fp_inc.stdout);
    assert!(
        fp_out.contains("PANIC_COUNTEREXAMPLE (minimized)")
            && fp_out.contains("// Synthesized by anneal-mir-eval --find-panic")
            && fp_out.contains("let _ = unsafe { demo::unsafe_panic() };"),
        "stdout={fp_out}"
    );

    // Both `probe` and `probe --find-panic` exit 3 on fuel exhaustion or
    // unsupported local type.
    assert_eq!(cli(&["probe", p_loop.to_str().unwrap(), "--fuel", "1"]).status.code(), Some(3));
    assert_eq!(
        cli(&["probe", p_loop.to_str().unwrap(), "--find-panic", "--fuel", "1"]).status.code(),
        Some(3)
    );
    assert_eq!(cli(&["probe", p_unsup.to_str().unwrap()]).status.code(), Some(3));
    assert_eq!(cli(&["probe", p_unsup.to_str().unwrap(), "--find-panic"]).status.code(), Some(3));
    assert_eq!(cli(&["probe", p_ok.to_str().unwrap()]).status.code(), Some(0));
    assert_eq!(cli(&["probe", p_ok.to_str().unwrap(), "--find-panic"]).status.code(), Some(0));
}

#[test]
fn api_ops_memory_alignment_and_check_val_edges() {
    // Signed `Shl`/`ShlUnchecked` and unsigned `Shr`/`ShrUnchecked`.
    let neg_one = Val::Scalar(ScalarVal::new(IntWidth::I8, true, (-1i8) as u128));
    let u8_eight = Val::Scalar(ScalarVal::new(IntWidth::I8, false, 8));
    let one = Val::Scalar(ScalarVal::new(IntWidth::I8, false, 1));
    assert_eq!(
        eval_bin_op(BinOp::Shl, &neg_one, &one).expect("signed shl"),
        Val::Scalar(ScalarVal::new(IntWidth::I8, true, (-2i8) as u128))
    );
    assert_eq!(
        eval_bin_op(BinOp::Shr, &u8_eight, &one).expect("unsigned shr"),
        Val::Scalar(ScalarVal::new(IntWidth::I8, false, 4))
    );
    assert_eq!(
        eval_bin_op(BinOp::ShlUnchecked, &neg_one, &u8_eight).unwrap_err().kind,
        FaultKind::Undefined
    );
    assert_eq!(
        eval_bin_op(BinOp::ShrUnchecked, &u8_eight, &u8_eight).unwrap_err().kind,
        FaultKind::Undefined
    );

    // Full 4-row `Bool` `Lt` / `Le` / `Gt` / `Ge` truth tables.
    for (l, r) in [(false, false), (false, true), (true, false), (true, true)] {
        for (op, exp) in
            [(BinOp::Lt, !l && r), (BinOp::Le, !l || r), (BinOp::Gt, l && !r), (BinOp::Ge, l || !r)]
        {
            assert_eq!(eval_bin_op(op, &Val::Bool(l), &Val::Bool(r)).unwrap(), Val::Bool(exp));
        }
    }

    // `offset_is_aligned` edge at `align_log2 >= u64::BITS`.
    assert!(offset_is_aligned(0, 64));
    assert!(!offset_is_aligned(1, 64));

    // `MemoryState::read_bytes`/`write_bytes`: exact vs symbolic misalignment.
    let alloc = |id, align, byte| Allocation {
        alloc_id: id,
        align_log2: align,
        mutability: Mutability::Mut,
        bytes: vec![AllocByte::Init { byte, prov: None }; 4],
        live: true,
    };
    let mut mem =
        MemoryState { next_alloc_id: 3, allocations: vec![alloc(1, 2, 7), alloc(2, 1, 9)] };
    let eq_unaligned = MemPlace { alloc_id: 1, offset: 1 };
    let b1 = [AllocByte::Init { byte: 5, prov: None }];
    let mis = Some(UbClass::MisalignedMemoryAccess);
    assert_eq!(mem.read_bytes(eq_unaligned, 0, 2).unwrap_err().ub_class, mis);
    assert_eq!(mem.write_bytes(eq_unaligned, 2, &[]).unwrap_err().ub_class, mis);
    assert_eq!(mem.write_bytes(eq_unaligned, 2, &b1).unwrap_err().ub_class, mis);
    assert_eq!(
        mem.write_bytes(MemPlace { alloc_id: 2, offset: 0 }, 2, &b1).unwrap_err().ub_class,
        Some(UbClass::SymbolicAllocAlignment)
    );
    assert!(mem.write_bytes(MemPlace { alloc_id: 1, offset: 0 }, 2, &b1).is_ok());

    // `check_val` tuple length guard on `Ty::OverflowPair`.
    assert!(!check_val(&Val::Tuple(Vec::new()), &Ty::OverflowPair(U8), true));
    let ok_pair = Val::overflow_pair(ScalarVal::new(IntWidth::I8, false, 1), false);
    assert!(check_val(&ok_pair, &Ty::OverflowPair(U8), true));
}
