// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-mir-eval` counterexample probing: SplitMix64
//! sampling across `u128`, overflow pairs, `bool`, `Ordering`, `char`, and
//! `()`; stratified `&[u8]`/`&[u16]` slice-length buckets and protocol
//! boundary candidates; raw pointer alignment and padded allocation sizes;
//! `RangeTo`/`RangeFrom` boundary endpoints; and tuple candidate cycling.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    counterexample::{ProbeConfig, ProbeReport, probe_body},
    eval::EvalConfig,
    ir::{
        AssertKind, BinOp, Block, Body, ConstLit, CoreCallOp, IntTy, IntWidth, Mutability, Operand,
        PanicStrategy, Place, Program, ProjectionElem, Rvalue, Scope, Statement, Terminator, Ty,
        UnwindAction,
    },
    memory::TargetEndian,
    value::{OrderingVal, PtrVal, ScalarVal, Val},
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const I8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U64_TY: Ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
const U128_TY: Ty = Ty::Int(IntTy { width: IntWidth::I128, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

fn abort_prog(bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::SelectedUnit { roots: BTreeSet::new(), instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    }
}

fn mk_body(id: &str, arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: id.to_owned() }
}

fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}

fn ret_blk() -> Block {
    blk(Vec::new(), Terminator::Ret)
}

fn abort_blk() -> Block {
    blk(
        Vec::new(),
        Terminator::Assert {
            cond: k_sc(Ty::Bool, 0),
            expected: true,
            msg: AssertKind::BoundsCheck,
            target: 0,
            unwind: UnwindAction::Continue,
        },
    )
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn copy(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn copy_field(local: u32, field_idx: u32, ty: Ty) -> Operand {
    Operand::Copy { local, projection: vec![ProjectionElem::Field { field_idx, ty }] }
}

fn k_sc(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}

fn sw1(local: u32, val: u128, then_blk: u32, else_blk: u32) -> Terminator {
    Terminator::SwitchInt {
        operand: copy(local),
        targets: vec![(val, then_blk)],
        otherwise: else_blk,
    }
}

fn bin(op: BinOp, left: Operand, right: Operand) -> Rvalue {
    Rvalue::Binary { op, left, right }
}

fn use_op(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}

fn gate2_abort(
    id: &str,
    arg_count: usize,
    local_tys: Vec<Ty>,
    stmts: Vec<Statement>,
    cond1: (u32, u128),
    cond2: (u32, u128),
) -> Body {
    mk_body(
        id,
        arg_count,
        local_tys,
        vec![
            blk(stmts, sw1(cond1.0, cond1.1, 1, 3)),
            blk(Vec::new(), sw1(cond2.0, cond2.1, 2, 3)),
            abort_blk(),
            ret_blk(),
        ],
    )
}

fn probe(prog: &Program, body_id: usize, max_cases: usize, seed: u64) -> ProbeReport {
    let ecfg = EvalConfig::profile_v2(TargetEndian::Little);
    probe_body(prog, body_id, &ProbeConfig { max_cases, fuel: 100, seed }, &ecfg)
}

fn check_aborted(prog: &Program, id: usize, cases: usize, seed: u64, want: Vec<Val>, lbl: &str) {
    let rep = probe(prog, id, cases, seed);
    assert_eq!(rep.aborted_count, 1, "{lbl}: {rep:?}");
    assert_eq!(rep.first_aborted.as_ref().expect(lbl).args, want, "{lbl}: witness mismatch");
}

fn slice_ref_ty(elem: Ty) -> Ty {
    Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(elem) }),
    }
}

fn raw_ptr_ty(pointee: Ty) -> Ty {
    Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(pointee) }
}

fn slice_len_term(dst: u32, target: u32) -> Terminator {
    Terminator::CoreCall {
        op: CoreCallOp::SliceLen,
        args: vec![copy(1)],
        dst: Place::local(dst),
        target: Some(target),
        unwind: UnwindAction::Continue,
    }
}

fn slice_abort_on_len_body(id: &str, elem_ty: Ty, target_len: u128) -> Body {
    mk_body(
        id,
        1,
        vec![Ty::Unit, slice_ref_ty(elem_ty), USIZE_TY],
        vec![
            blk(Vec::new(), slice_len_term(2, 1)),
            blk(Vec::new(), sw1(2, target_len, 2, 3)),
            abort_blk(),
            ret_blk(),
        ],
    )
}

#[test]
fn rng_u128_overflow_pair_bool_ordering_char_and_unit_edges() {
    let u128_body = mk_body(
        "probe::u128_hi",
        1,
        vec![Ty::Unit, U128_TY, Ty::Bool],
        vec![
            blk(
                vec![assign(2, bin(BinOp::Gt, copy(1), k_sc(U128_TY, u128::from(u64::MAX))))],
                sw1(2, 1, 1, 2),
            ),
            abort_blk(),
            ret_blk(),
        ],
    );
    let ovf_u8 = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    let ovf_body = gate2_abort(
        "probe::ovf_u8",
        1,
        vec![Ty::Unit, ovf_u8, U8_TY, Ty::Bool],
        vec![
            assign(2, use_op(copy_field(1, 0, U8_TY))),
            assign(3, use_op(copy_field(1, 1, Ty::Bool))),
        ],
        (2, 94),
        (3, 1),
    );
    let unit_u64 = mk_body("probe::unit_u64", 2, vec![Ty::Unit, Ty::Unit, U64_TY], vec![ret_blk()]);
    let bool_u64 = gate2_abort(
        "probe::bool_u64",
        2,
        vec![Ty::Unit, Ty::Bool, U64_TY, Ty::Bool],
        vec![assign(3, bin(BinOp::Gt, copy(2), k_sc(U64_TY, 2)))],
        (3, 1),
        (1, 1),
    );
    let ord_body = |id: &str, discr_bits: u128| {
        gate2_abort(
            id,
            2,
            vec![Ty::Unit, Ty::Ordering, U64_TY, I8_TY, Ty::Bool],
            vec![
                assign(3, Rvalue::Discriminant { place: Place::local(1) }),
                assign(4, bin(BinOp::Gt, copy(2), k_sc(U64_TY, 2))),
            ],
            (4, 1),
            (3, discr_bits),
        )
    };
    let char_body = gate2_abort(
        "probe::char_mid",
        1,
        vec![Ty::Unit, Ty::Char, Ty::Bool, Ty::Bool],
        vec![
            assign(2, bin(BinOp::Ge, copy(1), k_sc(Ty::Char, 0x81))),
            assign(3, bin(BinOp::Le, copy(1), k_sc(Ty::Char, 0xd7fe))),
        ],
        (2, 1),
        (3, 1),
    );

    let prog = abort_prog(vec![
        u128_body,
        ovf_body,
        unit_u64,
        bool_u64,
        ord_body("probe::ord_less", OrderingVal::Less.tag_bits()),
        ord_body("probe::ord_equal", OrderingVal::Equal.tag_bits()),
        char_body,
    ]);

    let u128_hi = vec![Val::u128(0x90f8_3af9_167b_6122_6394_fb00_725d_ccd5)];
    check_aborted(&prog, 0, 4, 44, u128_hi, "u128 SplitMix64");
    let ovf_want = vec![Val::overflow_pair(ScalarVal::new(IntWidth::I8, false, 94), true)];
    check_aborted(&prog, 1, 4, 1, ovf_want, "OverflowPair(u8)");

    let r_unit = probe(&prog, 2, 64, 1);
    assert_eq!(r_unit.cases_run, 64, "Ty::Unit sampling stopped early: {r_unit:?}");
    assert_eq!(r_unit.returned_count, 64);

    let bool_want = vec![Val::Bool(true), Val::u64(0xe89e_c652_ff58_cbf5)];
    check_aborted(&prog, 3, 4, 251, bool_want, "bool_u64");
    assert_eq!(probe(&prog, 3, 4, 251).cases_run, 4, "Ty::Bool sampling stopped early");

    let less_want = vec![Val::Ordering(OrderingVal::Less), Val::u64(0x8551_e5d6_6536_57e5)];
    check_aborted(&prog, 4, 4, 304, less_want, "Ordering::Less");
    let eq_want = vec![Val::Ordering(OrderingVal::Equal), Val::u64(0xe89e_c652_ff58_cbf5)];
    check_aborted(&prog, 5, 4, 251, eq_want, "Ordering::Equal");
    check_aborted(&prog, 6, 4, 12, vec![Val::Char('\u{a457}')], "Char sampling");
}

#[test]
fn stratified_slice_len_buckets_and_protocol_boundary_selection() {
    let slice_len_u16 = mk_body(
        "slice::u16_id",
        1,
        vec![USIZE_TY, slice_ref_ty(U16_TY)],
        vec![blk(Vec::new(), slice_len_term(0, 1)), ret_blk()],
    );
    let prog = abort_prog(vec![
        slice_abort_on_len_body("slice::u8_len7", U8_TY, 7),
        slice_abort_on_len_body("slice::u8_len48", U8_TY, 48),
        slice_abort_on_len_body("slice::u8_len89", U8_TY, 89),
        slice_abort_on_len_body("slice::u16_len25", U16_TY, 25),
        slice_abort_on_len_body("slice::u16_len8", U16_TY, 8),
        slice_abort_on_len_body("slice::u16_len64", U16_TY, 64),
        slice_len_u16,
    ]);

    for (body_id, seed, expected_len, label) in [
        (0, 74, 7u64, "u8 bucket 40 (< 40 vs ==/<=)"),
        (1, 41, 48u64, "u8 bucket 60 (< 60 vs <=; < 85 vs >/==)"),
        (2, 73, 89u64, "u8 bucket 85 (< 85 vs <=)"),
        (3, 239, 25u64, "u16 bucket 50 (< 50 vs <=)"),
        (4, 12, 8u64, "u16 bucket 7 (< 50 vs >)"),
    ] {
        let rep = probe(&prog, body_id, 4, seed);
        assert_eq!(rep.aborted_count, 1, "{label}: {rep:?}");
        let arg = &rep.first_aborted.as_ref().expect(label).args[0];
        assert!(
            matches!(arg, Val::SlicePtr { len, .. } if *len == expected_len),
            "{label}: expected slice len {expected_len}, got {arg:?}"
        );
    }

    // `&[u16]` (`elem_size == 2`) must not receive protocol `[u8]` len `64`.
    let r_u16_64 = probe(&prog, 5, 24, 1);
    assert_eq!(r_u16_64.aborted_count, 0, "unexpected len=64 on &[u16]: {r_u16_64:?}");
    let r_u16_ok = probe(&prog, 6, 10, 1);
    assert_eq!(r_u16_ok.returned_count, 10, "u16 slice eval report={r_u16_ok:?}");
}

#[test]
fn raw_ptr_dangling_align_padded_alloc_range_and_tuple_cycling_edges() {
    let raw_u8 = raw_ptr_ty(U8_TY);
    let abort_on_u8 = |id: &str, ptr_ty: Ty, magic_u8: u128| {
        mk_body(
            id,
            2,
            vec![Ty::Unit, U8_TY, ptr_ty],
            vec![blk(Vec::new(), sw1(1, magic_u8, 1, 2)), abort_blk(), ret_blk()],
        )
    };

    // `*const u8` dereferencing `ptr.add(1)` succeeds only on 2-byte alloc.
    let ptr_add_term = Terminator::CoreCall {
        op: CoreCallOp::PtrAdd { mutability: Mutability::Shared, pointee: U8_TY },
        args: vec![copy(1), k_sc(USIZE_TY, 1)],
        dst: Place::local(2),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    let deref_op = Operand::Copy { local: 2, projection: vec![ProjectionElem::Deref] };
    let ptr_add_deref = mk_body(
        "ptr::u8_add1_deref",
        1,
        vec![U8_TY, raw_u8.clone(), raw_u8],
        vec![
            blk(Vec::new(), ptr_add_term),
            blk(vec![assign(0, use_op(deref_op))], Terminator::Ret),
        ],
    );

    let range_abort = |id: &str, rty: Ty| {
        mk_body(
            id,
            1,
            vec![Ty::Unit, rty, USIZE_TY],
            vec![
                blk(
                    vec![assign(2, use_op(copy_field(1, 0, USIZE_TY)))],
                    sw1(2, u128::from(u64::MAX / 2), 1, 2),
                ),
                abort_blk(),
                ret_blk(),
            ],
        )
    };

    let prog = abort_prog(vec![
        abort_on_u8("ptr::slice_u16", raw_ptr_ty(Ty::Slice { elem: Box::new(U16_TY) }), 200),
        abort_on_u8("ptr::thin_u16", raw_ptr_ty(U16_TY), 238),
        ptr_add_deref,
        range_abort("range::to_mid", Ty::RangeTo { elem: Box::new(USIZE_TY) }),
        range_abort("range::from_mid", Ty::RangeFrom { elem: Box::new(USIZE_TY) }),
        mk_body(
            "tuple::opt_u8_bool",
            1,
            vec![
                Ty::Unit,
                Ty::Tuple { fields: vec![Ty::Option { elem: Box::new(U8_TY) }, Ty::Bool] },
            ],
            vec![ret_blk()],
        ),
    ]);

    let dangling_slice = Val::SlicePtr {
        ptr: PtrVal { alloc_id: None, offset_bytes: 2, width: IntWidth::Isize },
        len: 0,
    };
    check_aborted(&prog, 0, 4, 13, vec![Val::u8(200), dangling_slice], "raw *const [u16]");
    let dangling_thin =
        Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 2, width: IntWidth::Isize });
    check_aborted(&prog, 1, 4, 12, vec![Val::u8(238), dangling_thin], "raw *const u16");

    let r_pad = probe(&prog, 2, 10, 1);
    assert_eq!(r_pad.returned_count, 1, "padded *const u8 deref report={r_pad:?}");

    check_aborted(&prog, 3, 16, 1, vec![Val::RangeTo(u64::MAX / 2)], "RangeTo mid");
    check_aborted(&prog, 4, 16, 1, vec![Val::RangeFrom(u64::MAX / 2)], "RangeFrom mid");

    let r_tup = probe(&prog, 5, 30, 1);
    assert_eq!(r_tup.returned_count, 30, "tuple boundary cycling report={r_tup:?}");
}
