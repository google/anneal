// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `CastKind::PtrToPtr`, `Discriminant` validation, byte
//! encoding and caller-memory checks in `memory`, and CLI `eval` body/argument
//! selection.

#![forbid(unsafe_code)]

use std::{collections::BTreeSet, fs, path::PathBuf, process::Command};

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, CastKind, EnumTagRepr, EnumTy,
    EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, MachineState, MemoryState, Mutability,
    Operand, Outcome, PanicStrategy, Place, Program, PtrVal, Rvalue, Scope, Statement, StepOutcome,
    TargetEndian, TerminalOut, Terminator, Ty, UbClass, Val, encode_val, eval_body_with_caller_mem,
    ref_valid_in_mem, refs_stay_in_caller_mem,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U64_TY: Ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const I8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });

fn ptr_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}

fn ref_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}

fn ptr_val(alloc_id: Option<u64>, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}

fn copy0(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn assign0(value: Rvalue) -> Statement {
    Statement::Assign { local: 0, projection: Vec::new(), value }
}

fn single_block_body(
    identity: &str,
    arg_count: usize,
    local_tys: Vec<Ty>,
    statements: Vec<Statement>,
) -> Body {
    let block = Block { statements, terminator: Terminator::Ret, cleanup: false };
    Body { arg_count, is_unsafe: false, local_tys, blocks: vec![block], identity: identity.into() }
}

fn prog_with_bodies(bodies: Vec<Body>, mir_profile_version: u32) -> Program {
    let roots = bodies.iter().map(|b| b.identity.clone()).collect::<BTreeSet<_>>();
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
    }
}

fn assert_unsup_fault(detail: &FaultDetail, needle: &str) {
    assert_eq!(detail.kind, FaultKind::Unsupported, "expected Unsupported: {detail:?}");
    assert!(detail.ub_class.is_none(), "expected no ub_class: {detail:?}");
    assert!(detail.reason.contains(needle), "expected `{needle}` in `{}`", detail.reason);
}

#[test]
fn ptr_to_ptr_v2_rejects_non_raw_target_unsized_thin_and_non_raw_source() {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let cm = CallerMemory::default();
    let ptr_arg = ptr_val(None, 4);
    let run_cast = |dst_ty: Ty, src_ty: Ty, arg: Val| {
        let body = single_block_body(
            "entry",
            1,
            vec![dst_ty.clone(), src_ty],
            vec![assign0(Rvalue::Cast {
                cast_kind: CastKind::PtrToPtr,
                operand: copy0(1),
                ty: dst_ty,
            })],
        );
        eval_body_with_caller_mem(&prog_with_bodies(vec![body], 2), 0, &[arg], cm.clone(), 32, &cfg)
            .outcome
    };

    // Target of `PtrToPtr` must be a raw pointer, thin casts require sized
    // pointees, and source must be a raw pointer.
    let slice_u8_ptr = ptr_ty(Mutability::Shared, Ty::Slice { elem: Box::new(U8_TY) });
    for (dst, src, arg, needle) in [
        (U64_TY, ptr_ty(Mutability::Shared, U8_TY), ptr_arg.clone(), "target must be raw pointer"),
        (
            slice_u8_ptr,
            ptr_ty(Mutability::Shared, U8_TY),
            ptr_arg.clone(),
            "thin PtrToPtr cast requires sized pointees",
        ),
        (ptr_ty(Mutability::Shared, U8_TY), U64_TY, Val::u64(4), "requires raw pointer source"),
    ] {
        match run_cast(dst, src, arg) {
            Outcome::Fault(d) => assert_unsup_fault(&d, needle),
            other => panic!("expected Unsupported ({needle}), got {other:?}"),
        }
    }

    // Positive sized thin `PtrToPtr` cast (`*mut u8 -> *const u16`) succeeds.
    let ok = run_cast(ptr_ty(Mutability::Shared, U16_TY), ptr_ty(Mutability::Mut, U8_TY), ptr_arg);
    match ok {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => assert_eq!(ret, ptr_val(None, 4)),
        other => panic!("expected returned pointer, got {other:?}"),
    }

    // Distinct sized slice element `PtrToPtr` casts preserve `(ptr, len)`
    // verbatim without rescaling `len`; wide-to-thin drops `len`;
    // `*const -> *mut` and unsized slice elements remain refused.
    let slice_u8_const = ptr_ty(Mutability::Shared, Ty::Slice { elem: Box::new(U8_TY) });
    let slice_u16_const = ptr_ty(Mutability::Shared, Ty::Slice { elem: Box::new(U16_TY) });
    let slice_u16_mut = ptr_ty(Mutability::Mut, Ty::Slice { elem: Box::new(U16_TY) });
    let slice_u8_mut = ptr_ty(Mutability::Mut, Ty::Slice { elem: Box::new(U8_TY) });
    let slice_str_const = ptr_ty(Mutability::Shared, Ty::Slice { elem: Box::new(Ty::Str) });
    let slice_arg = Val::SlicePtr {
        ptr: PtrVal { alloc_id: None, offset_bytes: 8, width: IntWidth::Isize },
        len: 5,
    };
    for (dst, src) in [
        (slice_u16_const.clone(), slice_u8_const.clone()),
        (slice_u8_const.clone(), slice_u16_mut.clone()),
        (slice_u16_mut.clone(), slice_u8_mut.clone()),
    ] {
        match run_cast(dst, src, slice_arg.clone()) {
            Outcome::Returned(TerminalOut::Returned { ret, .. }) => assert_eq!(ret, slice_arg),
            other => panic!("expected preserved slice pointer, got {other:?}"),
        }
    }
    match run_cast(ptr_ty(Mutability::Shared, U8_TY), slice_u16_const.clone(), slice_arg.clone()) {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => assert_eq!(ret, ptr_val(None, 8)),
        other => panic!("expected thin pointer from wide-to-thin cast, got {other:?}"),
    }
    match run_cast(slice_u16_mut, slice_u8_const.clone(), slice_arg.clone()) {
        Outcome::Fault(d) => assert_unsup_fault(&d, "refuses *const T -> *mut T"),
        other => panic!("expected Unsupported on const-to-mut slice cast, got {other:?}"),
    }
    // Load-time `body_static_admitted_v2` rejects `*const [str]` upfront.
    // Mutating `local_tys` post-init verifies step-level defense in depth:
    // `dst = *const [str]` fails inside `eval_ptr_to_ptr_cast_v2` ("sized
    // slice element types"), while `src = *const [str]` is rejected earlier by
    // `read_place_v2` ("local type outside Profile v2 fragment") before
    // `eval_ptr_to_ptr_cast_v2` is reached.
    for (dst, src, needle) in [
        (slice_str_const.clone(), slice_u8_const.clone(), "sized slice element types"),
        (slice_u8_const.clone(), slice_str_const.clone(), "local type outside Profile v2 fragment"),
        (
            ptr_ty(Mutability::Shared, U8_TY),
            slice_str_const,
            "local type outside Profile v2 fragment",
        ),
    ] {
        match run_cast(dst.clone(), src.clone(), slice_arg.clone()) {
            Outcome::Fault(d) => assert_eq!(d.kind, FaultKind::Unsupported),
            other => panic!("expected load-time Unsupported for unsized slice elem, got {other:?}"),
        }
        let body = single_block_body(
            "entry",
            1,
            vec![slice_u8_const.clone(), slice_u8_const.clone()],
            vec![assign0(Rvalue::Cast {
                cast_kind: CastKind::PtrToPtr,
                operand: copy0(1),
                ty: dst.clone(),
            })],
        );
        let mut prog = prog_with_bodies(vec![body], 2);
        let mut st =
            MachineState::init(&prog, 0, std::slice::from_ref(&slice_arg), &cfg).expect("init");
        prog.bodies[0].local_tys[0] = dst;
        prog.bodies[0].local_tys[1] = src;
        match st.step(&prog, &cfg) {
            StepOutcome::Fault(d) => assert_unsup_fault(&d, needle),
            other => panic!("expected step-level Unsupported ({needle}), got {other:?}"),
        }
    }
}

#[test]
fn binop_offset_v2_usize_rhs_inbounds_zst_overflow_oob_and_bad_rhs_ty() {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let make_body = |pt: Ty, rhs_ty: Ty| {
        let p_ty = ptr_ty(Mutability::Shared, pt);
        single_block_body(
            "offset_usize",
            2,
            vec![p_ty.clone(), p_ty, rhs_ty],
            vec![assign0(Rvalue::Binary { op: BinOp::Offset, left: copy0(1), right: copy0(2) })],
        )
    };
    let aid = 1u64;
    let cm = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: aid,
            align_log2: 1,
            mutability: Mutability::Shared,
            bytes: vec![AllocByte::Init { byte: 0, prov: None }; 4],
            live: true,
        }],
    };
    let base = ptr_val(Some(aid), 0);

    // In-bounds `usize` offset on `*const u16` advances by `count * 2`.
    let prog_u16 = prog_with_bodies(vec![make_body(U16_TY, USIZE_TY)], 2);
    match eval_body_with_caller_mem(
        &prog_u16,
        0,
        &[base.clone(), Val::usize_val(2)],
        cm.clone(),
        32,
        &cfg,
    )
    .outcome
    {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => {
            assert_eq!(ret, ptr_val(Some(aid), 4));
        }
        other => panic!("expected in-bounds pointer, got {other:?}"),
    }

    // Out-of-bounds `usize` offset faults `.undefined`.
    match eval_body_with_caller_mem(
        &prog_u16,
        0,
        &[base.clone(), Val::usize_val(3)],
        cm.clone(),
        32,
        &cfg,
    )
    .outcome
    {
        Outcome::Fault(d) => assert_eq!(d.kind, FaultKind::Undefined),
        other => panic!("expected UB on OOB usize offset, got {other:?}"),
    }

    // `count * elem_size >= 2^63` overflows `isize::MAX` -> UB.
    match eval_body_with_caller_mem(
        &prog_u16,
        0,
        &[base.clone(), Val::usize_val(1u64 << 62)],
        cm.clone(),
        32,
        &cfg,
    )
    .outcome
    {
        Outcome::Fault(d) => assert_eq!(d.kind, FaultKind::Undefined),
        other => panic!("expected UB on usize offset overflow, got {other:?}"),
    }

    // Zero-sized pointee `()` with `usize::MAX` has `delta = 0` -> succeeds.
    let prog_zst = prog_with_bodies(vec![make_body(Ty::Unit, USIZE_TY)], 2);
    match eval_body_with_caller_mem(
        &prog_zst,
        0,
        &[ptr_val(None, 1), Val::usize_val(u64::MAX)],
        CallerMemory::default(),
        32,
        &cfg,
    )
    .outcome
    {
        Outcome::Returned(TerminalOut::Returned { ret, .. }) => {
            assert_eq!(ret, ptr_val(None, 1));
        }
        other => panic!("expected ZST usize::MAX offset to succeed, got {other:?}"),
    }

    // Non-`isize`/`usize` RHS type (`u64`) fails closed Unsupported.
    let prog_u64 = prog_with_bodies(vec![make_body(U8_TY, U64_TY)], 2);
    match eval_body_with_caller_mem(&prog_u64, 0, &[base, Val::u64(1)], cm, 32, &cfg).outcome {
        Outcome::Fault(d) => assert_unsup_fault(&d, "Offset count operand must be isize or usize"),
        other => panic!("expected Unsupported on u64 offset RHS, got {other:?}"),
    }
}

#[test]
fn discriminant_rejects_non_isize_option_dst_and_unadmitted_enum() {
    // Profile v2 `Discriminant` on `Option` rejects non-`isize` destination.
    let cfg_v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let opt_bool = Ty::Option { elem: Box::new(Ty::Bool) };
    let opt_body = single_block_body(
        "entry",
        1,
        vec![ISIZE_TY, opt_bool],
        vec![assign0(Rvalue::Discriminant { place: Place { local: 1, projection: Vec::new() } })],
    );
    let mut opt_prog = prog_with_bodies(vec![opt_body], 2);
    let mut st_v2 = MachineState::init(
        &opt_prog,
        0,
        &[Val::OptionVal(Some(Box::new(Val::Bool(true))))],
        &cfg_v2,
    )
    .expect("init Option body");
    // Load-time `discriminant_types_valid` rejects non-isize destinations, so
    // mutate `local_tys[0]` post-init to reach the step-level backup check.
    opt_prog.bodies[0].local_tys[0] = U8_TY;
    match st_v2.step(&opt_prog, &cfg_v2) {
        StepOutcome::Fault(d) => assert_unsup_fault(&d, "Option discriminant must be isize"),
        other => panic!("expected Unsupported fault, got {other:?}"),
    }

    // Profile v1 `Discriminant` rejects an unadmitted enum descriptor.
    let cfg_v1 = EvalConfig::profile_v1();
    let zst_ok = EnumTy {
        id: 1,
        discr_width: IntWidth::I8,
        discr_signed: true,
        tag_repr: EnumTagRepr::ZeroSized,
        discriminants: vec![0],
    };
    let zst_bad = EnumTy { discriminants: vec![0, 1], ..zst_ok.clone() };
    let enum_body = single_block_body(
        "entry",
        0,
        vec![I8_TY, Ty::Enum(zst_ok)],
        vec![assign0(Rvalue::Discriminant { place: Place { local: 1, projection: Vec::new() } })],
    );
    let mut enum_prog = prog_with_bodies(vec![enum_body], 1);
    let mut st_v1 = MachineState::init(&enum_prog, 0, &[], &cfg_v1).expect("init enum body");
    // Load-time `is_supported_v1_local_ty` rejects `zst_bad`, so mutate
    // `local_tys[1]` post-init to reach the step-level backup check.
    enum_prog.bodies[0].local_tys[1] = Ty::Enum(zst_bad);
    match st_v1.step(&enum_prog, &cfg_v1) {
        StepOutcome::Fault(d) => assert_unsup_fault(&d, "unadmitted enum type in Discriminant"),
        other => panic!("expected Unsupported fault, got {other:?}"),
    }
}

#[test]
fn memory_encode_val_ref_valid_and_stack_escape_edges() {
    let le = TargetEndian::Little;
    let init = |b: u8| AllocByte::Init { byte: b, prov: None };

    // Bool and char byte encodings match concrete representations.
    assert_eq!(encode_val(le, &Ty::Bool, &Val::Bool(true), false), Ok(vec![init(1)]));
    assert_eq!(encode_val(le, &Ty::Bool, &Val::Bool(false), false), Ok(vec![init(0)]));
    assert_eq!(
        encode_val(le, &Ty::Char, &Val::Char('A'), false),
        Ok(vec![init(0x41), init(0), init(0), init(0)])
    );

    // Unsized thin pointer and out-of-bounds enum variant fail closed.
    let thin_unsized_err =
        encode_val(le, &ptr_ty(Mutability::Shared, Ty::Str), &ptr_val(None, 4), true)
            .expect_err("thin pointer with unsized pointee must fail");
    assert_unsup_fault(&thin_unsized_err, "declared storage type");

    let scalar_enum = EnumTy {
        id: 2,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
        discriminants: vec![7],
    };
    let oob_enum_err = encode_val(
        le,
        &Ty::Enum(scalar_enum.clone()),
        &Val::EnumVal { ty: scalar_enum, variant: 1 },
        false,
    )
    .expect_err("out-of-bounds enum variant must fail");
    assert_unsup_fault(&oob_enum_err, "declared storage type");

    // Provenance-free ZST reference succeeds when non-null and fails when null.
    let mem = MemoryState::entry_memory();
    assert_eq!(
        ref_valid_in_mem(&mem, le, Mutability::Shared, &Ty::Unit, &ptr_val(None, 1)),
        Ok(())
    );
    let null_ref_err = ref_valid_in_mem(&mem, le, Mutability::Shared, &Ty::Unit, &ptr_val(None, 0))
        .expect_err("null ZST reference must fail");
    assert_eq!(null_ref_err.ub_class, Some(UbClass::InvalidReferenceProduced));

    // Escaping non-ZST non-empty slice reference returns `StackRefEscaped`,
    // whereas empty slice reference returns `ZstStackRefEscape`.
    let cm = CallerMemory::default();
    let slice_u8 = Ty::Slice { elem: Box::new(U8_TY) };
    let stack_ptr = PtrVal { alloc_id: Some(77), offset_bytes: 0, width: IntWidth::Isize };
    assert_eq!(
        refs_stay_in_caller_mem(
            &cm,
            &ref_ty(Mutability::Shared, slice_u8.clone()),
            &Val::slice_ptr(stack_ptr, 2),
        ),
        Err(UbClass::StackRefEscaped)
    );
    assert_eq!(
        refs_stay_in_caller_mem(
            &cm,
            &ref_ty(Mutability::Shared, slice_u8.clone()),
            &Val::slice_ptr(stack_ptr, 0),
        ),
        Err(UbClass::ZstStackRefEscape)
    );
    let cm_with_77 = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 77,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: vec![init(1), init(2)],
            live: true,
        }],
    };
    assert_eq!(
        refs_stay_in_caller_mem(
            &cm_with_77,
            &ref_ty(Mutability::Shared, slice_u8),
            &Val::slice_ptr(stack_ptr, 2),
        ),
        Ok(())
    );
}

#[test]
fn cli_eval_body_selectors_and_bool_char_ordering_args() {
    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let id_body = |name: &str, ty: Ty| {
        single_block_body(
            name,
            1,
            vec![ty.clone(), ty],
            vec![assign0(Rvalue::Use { operand: copy0(1), with_retag: false })],
        )
    };
    let prog = prog_with_bodies(
        vec![
            id_body("rust-path-v1::demo::id_bool", Ty::Bool),
            id_body("rust-path-v1::demo::id_char", Ty::Char),
            id_body("rust-path-v1::demo::id_ord", Ty::Ordering),
        ],
        1,
    );

    let dir = TempDir(
        std::env::temp_dir().join(format!("anneal-mir-eval-cli-edges-{}", std::process::id())),
    );
    fs::create_dir_all(&dir.0).expect("create temp dir");
    let json_path = dir.0.join("cli_edges.json");
    let json = serde_json::to_string(&prog).expect("serialize test program");
    fs::write(&json_path, json).expect("write fixture json");

    let bin = env!("CARGO_BIN_EXE_anneal-mir-eval");
    let p = json_path.to_str().expect("utf-8 fixture path");

    // Out-of-bounds numeric and unmatched symbolic `--body` fail closed.
    for (sel, needle) in [("999", "out of bounds"), ("missing_fn", "no body matching")] {
        let out = Command::new(bin).args(["eval", p, "--body", sel]).output().expect("run");
        assert_eq!(out.status.code(), Some(1), "{sel}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(needle), "{sel}: expected `{needle}` in `{stderr}`");
    }

    // `bool:true`, `char:Z`, and `ordering:less` round-trip through CLI `eval`.
    for (body, arg, expected) in [
        ("demo::id_bool", "bool:true", "RETURNED true"),
        ("demo::id_char", "char:Z", "RETURNED 'Z'"),
        ("demo::id_ord", "ordering:less", "RETURNED Ordering::Less"),
    ] {
        let out = Command::new(bin)
            .args(["eval", p, "--body", body, "--arg", arg])
            .output()
            .expect("run");
        assert!(out.status.success(), "{arg}: {}", String::from_utf8_lossy(&out.stderr));
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains(expected), "{arg}: expected `{expected}` in `{stdout}`");
    }
}
