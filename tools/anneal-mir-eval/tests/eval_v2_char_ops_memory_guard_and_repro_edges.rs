// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal-mir-eval`: `Val::Char` comparisons and casts, signed
//! 128-bit arithmetic right shifts, `Ty::has_ref_v2` and `Ty::is_sized`, slice
//! pointer-width predicates, memory and deallocation fault guards, and panic
//! reproducer formatting edges.

use std::collections::BTreeSet;

use anneal_mir_eval::{
    counterexample::TraceLocation,
    eval::{EvalConfig, Outcome, eval_body_with_caller_mem},
    ir::{
        AssertKind, BinOp, Block, Body, CastKind, ConstLit, IntTy, IntWidth, Mutability, Operand,
        PanicStrategy, Program, Rvalue, Scope, Statement, Terminator, Ty, UnwindAction,
    },
    memory::{
        Allocation, CallerMemory, LayoutData, MemPlace, MemoryState, TargetEndian, decode_val,
        ptr_add_in_mem, refs_stay_in_caller_mem,
    },
    ops::{eval_bin_op, eval_int_to_int_cast, int_like_bits},
    panic_repro::format_rust_panic_reproducer,
    value::{AllocByte, FaultDetail, FaultKind, OrderingVal, PtrVal, UbClass, Val, check_val},
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });

fn mk_prog(bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::SelectedUnit { roots: BTreeSet::new(), instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 2,
    }
}

fn assert_ub(res: Result<Val, FaultDetail>, expected_ub: UbClass, needle: &str) {
    match res {
        Ok(v) => panic!("expected UB {expected_ub:?} ({needle:?}); got Ok({v:?})"),
        Err(d) => assert!(
            d.kind == FaultKind::Undefined
                && d.ub_class == Some(expected_ub)
                && d.reason.contains(needle),
            "expected UB {expected_ub:?} containing {needle:?}; got {d:?}"
        ),
    }
}

fn assert_ub_unit(res: Result<(), FaultDetail>, expected_ub: UbClass, needle: &str) {
    match res {
        Ok(()) => panic!("expected UB {expected_ub:?} ({needle:?}); got Ok(())"),
        Err(d) => assert!(
            d.kind == FaultKind::Undefined
                && d.ub_class == Some(expected_ub)
                && d.reason.contains(needle),
            "expected UB {expected_ub:?} containing {needle:?}; got {d:?}"
        ),
    }
}

fn abort_loc() -> TraceLocation {
    TraceLocation {
        step: 0,
        def_id: 0,
        is_sysroot: false,
        body_identity: None,
        block_idx: 0,
        stmt_idx: 0,
        is_terminator: true,
        kind: None,
    }
}

fn assert_repro_expected(msg: AssertKind, expected_substr: &str) {
    let blk = Block {
        statements: Vec::new(),
        terminator: Terminator::Assert {
            cond: Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } },
            expected: true,
            msg,
            target: 0,
            unwind: UnwindAction::Continue,
        },
        cleanup: false,
    };
    let body = Body {
        arg_count: 0,
        is_unsafe: false,
        local_tys: vec![Ty::Unit],
        blocks: vec![blk],
        identity: "demo::abort_site".to_owned(),
    };
    let prog = mk_prog(vec![body]);
    let loc = abort_loc();
    let repro = format_rust_panic_reproducer(
        &prog,
        0,
        &[],
        &CallerMemory::default(),
        Some(&loc),
        TargetEndian::Little,
    );
    let attr = format!("#[should_panic(expected = \"{expected_substr}\")]");
    assert!(repro.contains(&attr), "missing {attr} in:\n{repro}");
}

#[test]
fn eval_char_ops_signed_128_shr_and_type_predicates() {
    assert_eq!(eval_bin_op(BinOp::Lt, &Val::Char('a'), &Val::Char('a')), Ok(Val::Bool(false)));
    assert_eq!(eval_bin_op(BinOp::Lt, &Val::Char('a'), &Val::Char('b')), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Gt, &Val::Char('m'), &Val::Char('m')), Ok(Val::Bool(false)));
    assert_eq!(eval_bin_op(BinOp::Gt, &Val::Char('n'), &Val::Char('m')), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Ge, &Val::Char('m'), &Val::Char('m')), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Ge, &Val::Char('l'), &Val::Char('m')), Ok(Val::Bool(false)));

    // Signed 128-bit Shr/ShrUnchecked must sign-extend bit 127.
    assert_eq!(eval_bin_op(BinOp::Shr, &Val::i128(-2), &Val::u32(1)), Ok(Val::i128(-1)));
    assert_eq!(eval_bin_op(BinOp::ShrUnchecked, &Val::i128(-2), &Val::u32(1)), Ok(Val::i128(-1)));

    // Non-ASCII `char` values must not be masked to 7 bits.
    assert_eq!(int_like_bits(&Val::Char('\u{1f600}')), Some(0x1_f600));
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::Char('\u{e9}'), &U32_TY),
        Ok(Val::u32(0xe9))
    );

    // `Option<&bool>` has_ref_v2, unsized array, and slice pointer width.
    let ref_bool = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Bool) };
    let opt_ref = Ty::Option { elem: Box::new(ref_bool) };
    let opt_u32 = Ty::Option { elem: Box::new(U32_TY) };
    assert!(opt_ref.has_ref_v2());
    assert!(!opt_u32.has_ref_v2());

    assert!(!Ty::Array { elem: Box::new(Ty::Str), len: 2 }.is_sized());
    assert!(Ty::Array { elem: Box::new(U32_TY), len: 2 }.is_sized());

    let ref_str = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    let bad_str_ptr =
        Val::slice_ptr(PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::I32 }, 0);
    assert!(!check_val(&bad_str_ptr, &ref_str, true));

    let ref_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }),
    };
    let bad_slice_ptr =
        Val::slice_ptr(PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::I64 }, 0);
    assert!(!check_val(&bad_slice_ptr, &ref_slice, true));
}

#[test]
fn memory_ptr_add_ordering_decode_dealloc_char_const_and_zst_ref_escape() {
    let over_res = ptr_add_in_mem(
        &MemoryState::default(),
        2,
        PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize },
        1u64 << 62,
    );
    assert!(
        matches!(
            &over_res,
            Err(FaultDetail {
                kind: FaultKind::Undefined,
                ub_class: Some(UbClass::PtrOffsetOverflowOrOob),
                reason,
                ..
            }) if reason.contains("isize::MAX")
        ),
        "expected isize::MAX PtrOffsetOverflowOrOob; got {over_res:?}"
    );

    assert_ub(
        decode_val(
            TargetEndian::Little,
            &Ty::Ordering,
            &[AllocByte::Init { byte: 3, prov: None }],
            false,
        )
        .map(|o| o.unwrap_or(Val::Unit)),
        UbClass::InvalidMemoryValue,
        "Ordering",
    );
    assert_ub(
        decode_val(
            TargetEndian::Little,
            &Ty::Ordering,
            &[AllocByte::Init { byte: 2, prov: None }],
            false,
        )
        .map(|o| o.unwrap_or(Val::Unit)),
        UbClass::InvalidMemoryValue,
        "Ordering",
    );

    // `deallocate_stack` enforces zero offset, live status, and mutability.
    let mut mem = MemoryState::default();
    let mut bad_off = mem.allocate_stack(LayoutData { size: 4, align_log2: 2 });
    bad_off.offset = 1;
    assert_ub_unit(
        mem.deallocate_stack(bad_off),
        UbClass::DanglingOrUnknownAllocAccess,
        "non-zero offset",
    );

    let place = mem.allocate_stack(LayoutData { size: 4, align_log2: 2 });
    mem.deallocate_stack(place).expect("first free");
    assert_ub_unit(
        mem.deallocate_stack(place),
        UbClass::DanglingOrUnknownAllocAccess,
        "double free",
    );

    let ro_aid =
        mem.try_allocate_rodata(vec![AllocByte::Init { byte: 1, prov: None }], 0).expect("rodata");
    assert_ub_unit(
        mem.deallocate_stack(MemPlace { alloc_id: ro_aid, offset: 0 }),
        UbClass::WriteToReadOnlyMemory,
        "immutable",
    );

    // `ConstLit::Scalar` exceeding 32 bits for `Ty::Char` fails as Unsupported.
    let bad_char_stmt = Statement::Assign {
        local: 0,
        projection: Vec::new(),
        value: Rvalue::Use {
            operand: Operand::Constant {
                ty: Ty::Char,
                lit: ConstLit::Scalar { bits: 0x1_0000_0041 },
            },
            with_retag: false,
        },
    };
    let blk =
        Block { statements: vec![bad_char_stmt], terminator: Terminator::Ret, cleanup: false };
    let body = Body {
        arg_count: 0,
        is_unsafe: false,
        local_tys: vec![Ty::Char],
        blocks: vec![blk],
        identity: "demo::bad_char_const".to_owned(),
    };
    let prog = mk_prog(vec![body]);
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let out = eval_body_with_caller_mem(&prog, 0, &[], CallerMemory::default(), 16, &cfg).outcome;
    match out {
        Outcome::Fault(d) => assert!(
            d.kind == FaultKind::Unsupported && d.reason.contains("char constant exceeds 32 bits"),
            "expected Unsupported char constant fault; got {d:?}"
        ),
        other => panic!("expected Unsupported char constant fault; got {other:?}"),
    }

    // Thin ZST `Val::Ptr` escaping caller memory returns `ZstStackRefEscape`.
    let ref_unit = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Unit) };
    let zst_ptr = Val::Ptr(PtrVal { alloc_id: Some(9), offset_bytes: 0, width: IntWidth::Isize });
    assert_eq!(
        refs_stay_in_caller_mem(&CallerMemory::default(), &ref_unit, &zst_ptr),
        Err(UbClass::ZstStackRefEscape)
    );
}

#[test]
fn panic_reproducer_uninit_slice_abort_sites_and_arg_formatting_edges() {
    let ref_slice_u8 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }),
    };
    let ret_blk = Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false };
    let uninit_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, ref_slice_u8],
        blocks: vec![ret_blk],
        identity: "demo::uninit_slice".to_owned(),
    };
    let caller_mem = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 1,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: vec![AllocByte::Init { byte: 1, prov: None }, AllocByte::Uninit],
            live: true,
        }],
    };
    let slice_arg =
        Val::slice_ptr(PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize }, 2);
    let uninit_repro = format_rust_panic_reproducer(
        &mk_prog(vec![uninit_body]),
        0,
        &[slice_arg],
        &caller_mem,
        None,
        TargetEndian::Little,
    );
    assert!(
        uninit_repro.contains("#[ignore = \"unrenderable argument\"]")
            && uninit_repro.contains("/* unrenderable slice(len="),
        "expected unrenderable slice marker in:\n{uninit_repro}"
    );

    assert_repro_expected(
        AssertKind::Overflow { op: BinOp::Mul },
        "attempt to multiply with overflow",
    );
    assert_repro_expected(
        AssertKind::Overflow { op: BinOp::Shl },
        "attempt to shift left with overflow",
    );
    assert_repro_expected(
        AssertKind::RemByZero,
        "attempt to calculate the remainder with a divisor of zero",
    );
    assert_repro_expected(
        AssertKind::Overflow { op: BinOp::Sub },
        "attempt to subtract with overflow",
    );

    // Ordering (`Equal`, `Greater`) and `Option::None` argument rendering.
    let fmt_ret = Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false };
    let opt_unit = Ty::Option { elem: Box::new(Ty::Unit) };
    let args_body = Body {
        arg_count: 3,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, Ty::Ordering, Ty::Ordering, opt_unit],
        blocks: vec![fmt_ret],
        identity: "demo::render_args".to_owned(),
    };
    let args_repro = format_rust_panic_reproducer(
        &mk_prog(vec![args_body]),
        0,
        &[
            Val::Ordering(OrderingVal::Equal),
            Val::Ordering(OrderingVal::Greater),
            Val::OptionVal(None),
        ],
        &CallerMemory::default(),
        None,
        TargetEndian::Little,
    );
    assert!(args_repro.contains("core::cmp::Ordering::Equal"), "repro:\n{args_repro}");
    assert!(args_repro.contains("core::cmp::Ordering::Greater"), "repro:\n{args_repro}");
    assert!(args_repro.contains("= None;"), "repro:\n{args_repro}");
}
