// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_mir_eval::panic_repro` shrinking, reproducer
//! formatting, and `--find-panic` CLI exit codes.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallerMemory, ConstLit, CoreCallOp,
    EvalConfig, IntTy, IntWidth, Mutability, Operand, Outcome, PanicStrategy, Place, Program,
    ProjectionElem, PtrVal, Rvalue, ScalarVal, Scope, Statement, TargetEndian, Terminator,
    TraceLocation, Ty, UnwindAction, Val, eval_body_with_caller_mem, format_rust_panic_reproducer,
    minimize_panic_counterexample,
};

const U8: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U32: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const I32: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: true });
const USZ: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

fn cp(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn set(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn bin(op: BinOp, left: Operand, right: Operand) -> Rvalue {
    Rvalue::Binary { op, left, right }
}
fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}
fn c_int(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn slice_ty(mutability: Mutability, elem: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(Ty::Slice { elem: Box::new(elem) }) }
}
fn i32v(v: i32) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I32, true, (v as i128) as u128))
}
fn u32v(v: u32) -> Val {
    Val::Scalar(ScalarVal::new(IntWidth::I32, false, u128::from(v)))
}
fn ptrv(alloc_id: Option<u64>, offset_bytes: u64) -> PtrVal {
    PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }
}
fn sptr(aid: u64, offset_bytes: u64, len: u64) -> Val {
    Val::SlicePtr { ptr: ptrv(Some(aid), offset_bytes), len }
}
fn sw(local: u32, t: u32, f: u32) -> Terminator {
    Terminator::SwitchInt { operand: cp(local), targets: vec![(1, t)], otherwise: f }
}
fn abort_term(msg: AssertKind, target: u32) -> Terminator {
    let cond = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
    Terminator::Assert { cond, expected: true, msg, target, unwind: UnwindAction::Continue }
}
fn v2_prog(body: Body) -> Program {
    let roots = BTreeSet::from([body.identity.clone()]);
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    }
}
fn body1(id: &str, arg: Ty, extra: Vec<Ty>, blocks: Vec<Block>) -> Body {
    let mut local_tys = vec![Ty::Unit, arg];
    local_tys.extend(extra);
    Body { arg_count: 1, is_unsafe: false, local_tys, blocks, identity: id.into() }
}
fn alloc(alloc_id: u64, align_log2: u32, mutability: Mutability, bytes: &[u8]) -> Allocation {
    let bytes = bytes.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect();
    Allocation { alloc_id, align_log2, mutability, bytes, live: true }
}
fn run_shrink(body: Body, arg: Val, mem: CallerMemory) -> (Val, CallerMemory) {
    let prog = v2_prog(body);
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let args = vec![arg];
    let tr = eval_body_with_caller_mem(&prog, 0, &args, mem.clone(), 200, &cfg);
    assert!(matches!(tr.outcome, Outcome::Aborted { .. }), "got {:?}", tr.outcome);
    let (mut min_args, min_mem, _) =
        minimize_panic_counterexample(&prog, 0, args, mem, tr, 200, &cfg);
    (min_args.remove(0), min_mem)
}
fn shrink_no_mem(body: Body, arg: Val) -> Val {
    run_shrink(body, arg, CallerMemory::default()).0
}
fn abort_bbs(cond: Block) -> Vec<Block> {
    vec![
        cond,
        blk(Vec::new(), abort_term(AssertKind::BoundsCheck, 2)),
        blk(Vec::new(), Terminator::Ret),
    ]
}
fn slice_len_blk() -> Block {
    blk(
        Vec::new(),
        Terminator::CoreCall {
            op: CoreCallOp::SliceLen,
            args: vec![cp(1)],
            dst: Place::local(2),
            target: Some(1),
            unwind: UnwindAction::Continue,
        },
    )
}
fn slice_len_ge(id: &str, elem: Ty, min_len: u64) -> Body {
    let ge = set(3, bin(BinOp::Ge, cp(2), c_int(USZ, u128::from(min_len))));
    let bbs = vec![
        slice_len_blk(),
        blk(vec![ge], sw(3, 2, 3)),
        blk(Vec::new(), abort_term(AssertKind::BoundsCheck, 3)),
        blk(Vec::new(), Terminator::Ret),
    ];
    body1(id, slice_ty(Mutability::Shared, elem), vec![USZ, Ty::Bool], bbs)
}
fn field0_ge(id: &str, arg: Ty, min_val: u64) -> Body {
    let lhs = Operand::Copy {
        local: 1,
        projection: vec![ProjectionElem::Field { field_idx: 0, ty: USZ }],
    };
    let ge = set(2, bin(BinOp::Ge, lhs, c_int(USZ, u128::from(min_val))));
    body1(id, arg, vec![Ty::Bool], abort_bbs(blk(vec![ge], sw(2, 1, 2))))
}

#[test]
fn shrink_signed_bool_ranges_and_option_inner_scalar() {
    // Signed probe `-1` catches `x == -1 || x == -50` directly from `-50`.
    let b_probe = body1(
        "rust-path-v1::demo::signed_probe",
        I32,
        vec![Ty::Bool, Ty::Bool, Ty::Bool],
        abort_bbs(blk(
            vec![
                set(2, bin(BinOp::Eq, cp(1), c_int(I32, u128::from((-1i32) as u32)))),
                set(3, bin(BinOp::Eq, cp(1), c_int(I32, u128::from((-50i32) as u32)))),
                set(4, bin(BinOp::BitOr, cp(2), cp(3))),
            ],
            sw(4, 1, 2),
        )),
    );
    assert_eq!(shrink_no_mem(b_probe, i32v(-50)), i32v(-1));

    // Signed binary search minimizes `x >= 10` from `100` down to `10`.
    let b_ge = body1(
        "rust-path-v1::demo::signed_ge",
        I32,
        vec![Ty::Bool],
        abort_bbs(blk(vec![set(2, bin(BinOp::Ge, cp(1), c_int(I32, 10)))], sw(2, 1, 2))),
    );
    assert_eq!(shrink_no_mem(b_ge, i32v(100)), i32v(10));

    // `Val::Bool(true)` shrinks to `false`, and `RangeTo`/`RangeFrom` shrink.
    let b_bool = body1(
        "rust-path-v1::demo::bool_abort",
        Ty::Bool,
        Vec::new(),
        vec![
            blk(Vec::new(), abort_term(AssertKind::BoundsCheck, 1)),
            blk(Vec::new(), Terminator::Ret),
        ],
    );
    assert_eq!(shrink_no_mem(b_bool, Val::Bool(true)), Val::Bool(false));

    let rto = field0_ge("rust-path-v1::demo::rto", Ty::RangeTo { elem: Box::new(USZ) }, 5);
    assert_eq!(shrink_no_mem(rto, Val::RangeTo(50)), Val::RangeTo(5));

    let rfrom = field0_ge("rust-path-v1::demo::rfrom", Ty::RangeFrom { elem: Box::new(USZ) }, 5);
    assert_eq!(shrink_no_mem(rfrom, Val::RangeFrom(50)), Val::RangeFrom(5));

    // `Option<u32>` keeps `Some` and shrinks inner `100` to `7`.
    let payload = Operand::Copy {
        local: 1,
        projection: vec![
            ProjectionElem::Downcast { variant_idx: 1 },
            ProjectionElem::Field { field_idx: 0, ty: U32 },
        ],
    };
    let b_opt = body1(
        "rust-path-v1::demo::opt_ge",
        Ty::Option { elem: Box::new(U32) },
        vec![Ty::Int(IntTy { width: IntWidth::Isize, signed: true }), Ty::Bool],
        vec![
            blk(vec![set(2, Rvalue::Discriminant { place: Place::local(1) })], sw(2, 1, 3)),
            blk(vec![set(3, bin(BinOp::Ge, payload, c_int(U32, 7)))], sw(3, 2, 3)),
            blk(Vec::new(), abort_term(AssertKind::BoundsCheck, 3)),
            blk(Vec::new(), Terminator::Ret),
        ],
    );
    let min_opt =
        run_shrink(b_opt, Val::OptionVal(Some(Box::new(u32v(100)))), CallerMemory::default()).0;
    assert_eq!(min_opt, Val::OptionVal(Some(Box::new(u32v(7)))));
}

#[test]
fn shrink_u32_slice_elem_size_nonzero_offset_and_tail_byte_zeroing() {
    // `&[u32]` preserves 4-byte element stride (`len = 2` -> `8` alloc bytes).
    let (arg, mem) = run_shrink(
        slice_len_ge("rust-path-v1::demo::u32_slice", U32, 2),
        sptr(1, 0, 4),
        CallerMemory { allocations: vec![alloc(1, 2, Mutability::Shared, &[1u8; 16])] },
    );
    assert_eq!(arg, sptr(1, 0, 2));
    assert_eq!(mem.allocations[0].bytes.len(), 8);

    // Non-zero slice offset (`offset_bytes: 4`) normalizes to `0`.
    let (arg, mem) = run_shrink(
        slice_len_ge("rust-path-v1::demo::u8_off", U8, 2),
        sptr(1, 4, 2),
        CallerMemory { allocations: vec![alloc(1, 0, Mutability::Shared, &[1, 2, 3, 4, 5, 6])] },
    );
    assert_eq!(arg, sptr(1, 0, 2));
    assert_eq!(mem.allocations[0].bytes.len(), 2);

    // Trailing byte `0x99` zeroes to `0x00` when `buf[0] == 0x55` is needed.
    let idx0 = Operand::Copy {
        local: 1,
        projection: vec![ProjectionElem::Deref, ProjectionElem::Index { local: 4 }],
    };
    let b_tail = body1(
        "rust-path-v1::demo::tail_zero",
        slice_ty(Mutability::Shared, U8),
        vec![USZ, Ty::Bool, USZ, U8, Ty::Bool],
        vec![
            slice_len_blk(),
            blk(vec![set(3, bin(BinOp::Ge, cp(2), c_int(USZ, 2)))], sw(3, 2, 4)),
            blk(
                vec![
                    set(4, Rvalue::Use { operand: c_int(USZ, 0), with_retag: false }),
                    set(5, Rvalue::Use { operand: idx0, with_retag: false }),
                    set(6, bin(BinOp::Eq, cp(5), c_int(U8, 0x55))),
                ],
                sw(6, 3, 4),
            ),
            blk(Vec::new(), abort_term(AssertKind::BoundsCheck, 4)),
            blk(Vec::new(), Terminator::Ret),
        ],
    );
    let (_, mem) = run_shrink(
        b_tail,
        sptr(1, 0, 2),
        CallerMemory { allocations: vec![alloc(1, 0, Mutability::Shared, &[0x55, 0x99])] },
    );
    assert_eq!(
        mem.allocations[0].bytes,
        vec![
            AllocByte::Init { byte: 0x55, prov: None },
            AllocByte::Init { byte: 0x00, prov: None }
        ]
    );
}

#[test]
fn format_reproducer_scalar_min_bytes_raw_ptr_mut_refs_ident_and_div_by_zero() {
    let prog_for = |id: &str, is_unsafe: bool, arg_tys: Vec<Ty>| -> Program {
        let mut local_tys = vec![Ty::Unit];
        local_tys.extend(arg_tys.iter().cloned());
        let blocks = vec![
            blk(Vec::new(), abort_term(AssertKind::DivByZero, 1)),
            blk(Vec::new(), Terminator::Ret),
        ];
        v2_prog(Body {
            arg_count: arg_tys.len(),
            is_unsafe,
            local_tys,
            blocks,
            identity: id.into(),
        })
    };
    let loc = TraceLocation {
        step: 0,
        def_id: 0,
        is_sysroot: false,
        body_identity: None,
        block_idx: 0,
        stmt_idx: 0,
        is_terminator: true,
        kind: None,
    };
    let prog = prog_for(
        "rust-path-v1::demo::check",
        true,
        vec![
            I32,
            slice_ty(Mutability::Shared, U8),
            Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8) },
            slice_ty(Mutability::Mut, U8),
            Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(U32) },
        ],
    );
    let mem = CallerMemory {
        allocations: vec![
            alloc(1, 0, Mutability::Shared, &[0x55, 0x01]),
            alloc(2, 0, Mutability::Mut, &[0x11, 0x22]),
            alloc(3, 2, Mutability::Mut, &7u32.to_le_bytes()),
        ],
    };
    let args = vec![
        i32v(i32::MIN),
        sptr(1, 0, 2),
        Val::Ptr(ptrv(None, 0x10)),
        sptr(2, 0, 2),
        Val::Ptr(ptrv(Some(3), 0)),
    ];
    let text =
        format_rust_panic_reproducer(&prog, 0, &args, &mem, Some(&loc), TargetEndian::Little);
    for needle in [
        "i32::MIN",
        "[0x55, 0x01]",
        "core::ptr::without_provenance(0x10)",
        "let mut arg3_buf = [0x11, 0x22];",
        "let arg3: &mut [u8] = &mut arg3_buf;",
        "let mut arg4_val: u32 = 7u32;",
        "let arg4: &mut u32 = &mut arg4_val;",
        "#[should_panic(expected = \"attempt to divide by zero\")]",
        "let _ = unsafe { demo::check(arg0, arg1, arg2, arg3, arg4) };",
    ] {
        assert!(text.contains(needle), "missing `{needle}` in:\n{text}");
    }

    // Punctuation-only identity falls back to `repro_panic_body_0`.
    let punct_prog = prog_for(":::", false, Vec::new());
    let punct = format_rust_panic_reproducer(
        &punct_prog,
        0,
        &[],
        &CallerMemory::default(),
        None,
        TargetEndian::Little,
    );
    assert!(punct.contains("fn repro_panic_body_0()"), "got:\n{punct}");
}

#[test]
fn cli_find_panic_ub_and_incomplete_exit_codes() {
    struct TempFileGuard(PathBuf);
    impl Drop for TempFileGuard {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
        }
    }
    static NEXT_ID: AtomicU64 = AtomicU64::new(0);
    let run_fp = |id: &str, local_tys: Vec<Ty>, blocks: Vec<Block>| -> Option<i32> {
        let body = Body { arg_count: 0, is_unsafe: false, local_tys, blocks, identity: id.into() };
        let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir()
            .join(format!("anneal-mir-eval-fp-{}-{seq}.json", std::process::id()));
        let guard = TempFileGuard(p);
        let json = serde_json::to_string(&v2_prog(body)).expect("serialize program");
        fs::write(&guard.0, json).expect("write tmp json");
        let bin = env!("CARGO_BIN_EXE_anneal-mir-eval");
        Command::new(bin)
            .args(["--find-panic", guard.0.to_str().unwrap(), "--profile-v2", "--cases", "4"])
            .output()
            .expect("run --find-panic")
            .status
            .code()
    };

    // UB (`u32 / 0`) exits `2` and unsupported terminator exits `3`.
    let ub_div = blk(vec![set(0, bin(BinOp::Div, c_int(U32, 1), c_int(U32, 0)))], Terminator::Ret);
    assert_eq!(run_fp("rust-path-v1::demo::ub_div", vec![U32], vec![ub_div]), Some(2));
    let unsup = blk(Vec::new(), Terminator::Unsupported);
    assert_eq!(run_fp("rust-path-v1::demo::unsup", vec![Ty::Unit], vec![unsup]), Some(3));
}
