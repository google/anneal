// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge-case tests for Profile v2 `CoreCallOp`, `eval_discriminant_rvalue`,
//! `validate_body_entry`, and scalar/cast/unary/binary operators in `ops.rs`.

#![forbid(unsafe_code)]

use std::fmt::Debug;

use anneal_mir_eval::{
    AllocByte, Allocation,
    BinOp::{
        self, Add, AddUnchecked, AddWithOverflow, BitAnd, BitOr, BitXor, Cmp, Div, Eq, Ge, Gt, Le,
        Lt, MulWithOverflow, Offset, Rem, Shl, ShlUnchecked, Shr, ShrUnchecked, SubUnchecked,
    },
    Block, Body, CallerMemory,
    CastKind::{IntToInt, PtrToPtr},
    ConstLit,
    CoreCallOp::{
        self, NumCheckedAdd, NumCheckedMul, OptionUnwrap, PtrAdd, SliceGetUncheckedRangeFrom,
        SliceGetUncheckedRangeTo, SliceLen, UsizeUncheckedSub,
    },
    EnumTagRepr, EnumTy, EvalConfig, FaultDetail,
    FaultKind::{self, Undefined, Unsupported},
    IntTy, IntWidth,
    Mutability::{self, Mut, Shared},
    Operand, OrderingVal, Outcome, PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue,
    ScalarVal, Scope, Statement, TargetEndian, TerminalOut, Terminator, Ty,
    UbClass::{
        self, DeadLocalAccess, DivByZero, InvalidReferenceProduced, SignedDivOverflow,
        SliceGetUncheckedOutOfBounds, UncheckedArithOverflow, UncheckedShiftOverflow,
        UninitLocalRead,
    },
    UnOp, UnwindAction, Val, eval_bin_op, eval_body_with_caller_mem, eval_int_to_int_cast,
    eval_un_op, validate_body_entry,
};

const U8_INT: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U8_TY: Ty = Ty::Int(U8_INT);
const I8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const USIZE_PAIR: &[Ty] = &[USIZE_TY, USIZE_TY];
const PTR_ADD_MUT_U32: CoreCallOp = PtrAdd { mutability: Mut, pointee: U32_TY };
const VAL_TRUE: Val = Val::Bool(true);
const VAL_FALSE: Val = Val::Bool(false);
const VAL_NONE: Val = Val::OptionVal(None);
const PTR_0: Val = Val::Ptr(PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize });
const COPY_1: Operand = Operand::Copy { local: 1, projection: Vec::new() };
const ARG1: &[Operand] = &[COPY_1];
const ARG1_2: &[Operand] = &[COPY_1, Operand::Copy { local: 2, projection: Vec::new() }];

fn opt_ty(elem: Ty) -> Ty {
    Ty::Option { elem: Box::new(elem) }
}
fn ptr_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}
fn ref_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}
fn slice_ref(mutability: Mutability) -> Ty {
    ref_ty(mutability, Ty::Slice { elem: Box::new(U8_TY) })
}
fn enum_ty(id: u32, tag_repr: EnumTagRepr, discriminants: Vec<u128>) -> Ty {
    Ty::Enum(EnumTy { id, discr_width: IntWidth::I8, discr_signed: false, tag_repr, discriminants })
}
fn copy_op(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn usize_lit(value: u64) -> Operand {
    Operand::Constant { ty: USIZE_TY, lit: ConstLit::Scalar { bits: value.into() } }
}
fn assign_local(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn slice_ptr(offset_bytes: u64, len: u64) -> Val {
    Val::slice_ptr(PtrVal { alloc_id: Some(1), offset_bytes, width: IntWidth::Isize }, len)
}
fn v2_body(arg_count: usize, locals: &[Ty], mut blocks: Vec<Block>) -> Body {
    blocks.push(Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false });
    Body { arg_count, is_unsafe: false, local_tys: locals.to_vec(), blocks, identity: "e".into() }
}
fn call_block(stmts: &[Statement], op: CoreCallOp, args: &[Operand]) -> Block {
    let terminator = Terminator::CoreCall {
        op,
        args: args.to_vec(),
        dst: Place::local(0),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    Block { statements: stmts.to_vec(), terminator, cleanup: false }
}

struct Runner(CallerMemory);

impl Runner {
    fn mem(mutability: Mutability, data: &[u8]) -> Self {
        let bytes = data.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect();
        let alloc = Allocation { alloc_id: 1, align_log2: 2, mutability, bytes, live: true };
        Self(CallerMemory { allocations: vec![alloc] })
    }
    fn eval(&self, locals: &[Ty], block: Block, vals: &[Val]) -> Outcome {
        let program = Program {
            scope: Scope::Crate,
            bodies: vec![v2_body(vals.len(), locals, vec![block])],
            entry_def_id: 0,
            pointer_width_bits: 64,
            overflow_checks: false,
            panic: PanicStrategy::Unwind,
            has_local_panic_handler: true,
            mir_profile_version: 2,
        };
        let config = EvalConfig::profile_v2(TargetEndian::Little);
        eval_body_with_caller_mem(&program, 0, vals, self.0.clone(), 32, &config).outcome
    }
    fn call(&self, locals: &[Ty], op: CoreCallOp, args: &[Operand], vals: &[Val]) -> Outcome {
        self.eval(locals, call_block(&[], op, args), vals)
    }
    fn slice(&self, ret: Mutability, arg: Mutability, is_from: bool, bound: u64) -> Outcome {
        let op = if is_from { SliceGetUncheckedRangeFrom } else { SliceGetUncheckedRangeTo };
        let elem = Box::new(USIZE_TY);
        let lit = usize_lit(bound);
        let mut range_ty = Ty::RangeTo { elem: elem.clone() };
        let mut range_rvalue = Rvalue::AggregateRangeTo { elem_ty: USIZE_TY, end: lit.clone() };
        if is_from {
            range_ty = Ty::RangeFrom { elem };
            range_rvalue = Rvalue::AggregateRangeFrom { elem_ty: USIZE_TY, start: lit };
        }
        let block = call_block(&[assign_local(2, range_rvalue)], op, ARG1_2);
        self.eval(&[slice_ref(ret), slice_ref(arg), range_ty], block, &[slice_ptr(0, 4)])
    }
    fn discr(&self, locals: &[Ty], stmts: &[Statement], vals: &[Val]) -> Outcome {
        let term = Terminator::Ret;
        let block = Block { statements: stmts.to_vec(), terminator: term, cleanup: false };
        self.eval(locals, block, vals)
    }
}

fn ret_val(outcome: Outcome) -> Val {
    let Outcome::Returned(TerminalOut::Returned { ret, .. }) = outcome else {
        panic!("expected Returned, got {outcome:?}");
    };
    ret
}
fn fault_is(label: &str, outcome: Outcome, kind: FaultKind, ub_class: Option<UbClass>, text: &str) {
    let Outcome::Fault(detail) = outcome else {
        panic!("case `{label}` expected Fault({kind:?}), got {outcome:?}");
    };
    assert_eq!(detail.kind, kind, "case `{label}` kind: {}", detail.reason);
    assert_eq!(detail.ub_class, ub_class, "case `{label}` ub_class: {}", detail.reason);
    assert!(detail.reason.contains(text), "case `{label}` missing `{text}` in `{}`", detail.reason);
}
type FaultResult<T> = Result<T, FaultDetail>;
fn err_is<T: Debug>(id: &str, result: FaultResult<T>, ub_class: Option<UbClass>, text: &str) {
    let kind = if ub_class.is_some() { Undefined } else { Unsupported };
    match result {
        Err(detail) => fault_is(id, Outcome::Fault(detail), kind, ub_class, text),
        Ok(val) => panic!("case `{id}` unexpectedly succeeded: {val:?}"),
    }
}
fn check_unsup(label: &str, outcome: Outcome, text: &str) {
    fault_is(label, outcome, Unsupported, None, text);
}
fn assert_bin(op: BinOp, lhs: Val, rhs: Val, expected: Val) {
    assert_eq!(eval_bin_op(op, &lhs, &rhs).unwrap(), expected);
}
fn bin_ub(label: &str, op: BinOp, lhs: Val, rhs: Val, ub_class: UbClass, text: &str) {
    err_is(label, eval_bin_op(op, &lhs, &rhs), Some(ub_class), text);
}

#[test]
fn v2_core_call_op_success_cases() {
    let shared = Runner::mem(Shared, &[1, 2, 3, 4]);
    let mutable = Runner::mem(Mut, &[10; 12]);
    let empty = Runner(CallerMemory::default());
    let len_out = shared.call(&[USIZE_TY, slice_ref(Shared)], SliceLen, ARG1, &[slice_ptr(0, 4)]);
    assert_eq!(ret_val(len_out), Val::usize_val(4));
    assert_eq!(ret_val(shared.slice(Shared, Shared, false, 3)), slice_ptr(0, 3));
    assert_eq!(ret_val(mutable.slice(Mut, Mut, true, 2)), slice_ptr(2, 2));
    let mut_ptr = ptr_ty(Mut, U32_TY);
    let ptr_args = &[copy_op(1), usize_lit(2)];
    let ptr_out = mutable.call(&[mut_ptr.clone(), mut_ptr], PTR_ADD_MUT_U32, ptr_args, &[PTR_0]);
    let ptr8 = Val::Ptr(PtrVal { alloc_id: Some(1), offset_bytes: 8, width: IntWidth::Isize });
    assert_eq!(ret_val(ptr_out), ptr8);
    let add_locals = &[opt_ty(U8_TY), U8_TY, U8_TY];
    let add_vals = &[Val::u8(200), Val::u8(56)];
    let add_out = empty.call(add_locals, NumCheckedAdd(U8_INT), ARG1_2, add_vals);
    assert_eq!(ret_val(add_out), VAL_NONE);
    let sub_out =
        empty.call(USIZE_PAIR, UsizeUncheckedSub, &[COPY_1, usize_lit(3)], &[Val::usize_val(7)]);
    assert_eq!(ret_val(sub_out), Val::usize_val(4));
    let ref_u8 = ref_ty(Shared, U8_TY);
    let some_ptr = &[Val::OptionVal(Some(Box::new(PTR_0)))];
    let unwrap_locals = &[ref_u8.clone(), opt_ty(ref_u8.clone())];
    let unwrap_out = shared.call(unwrap_locals, OptionUnwrap { inner: ref_u8 }, ARG1, some_ptr);
    assert_eq!(ret_val(unwrap_out), PTR_0);
}

#[test]
fn v2_core_call_op_fault_cases() {
    let shared = Runner::mem(Shared, &[1, 2, 3, 4]);
    let empty = Runner(CallerMemory::default());
    let ref_u8 = ref_ty(Shared, U8_TY);
    let arg1_one = &[copy_op(1), usize_lit(1)];
    // Unwrapping Option::Some(&dead_local) triggers dangling reference UB.
    let const5 = Operand::Constant { ty: U8_TY, lit: ConstLit::Scalar { bits: 5 } };
    let payload = Some(Box::new(copy_op(2)));
    let dangle_opt = Rvalue::AggregateOption { variant_idx: 1, inner_ty: ref_u8.clone(), payload };
    let dangle_stmts = [
        Statement::StorageLive { local: 1 },
        assign_local(1, Rvalue::Use { operand: const5, with_retag: false }),
        assign_local(2, Rvalue::Ref { mutability: Shared, place: Place::local(1) }),
        assign_local(3, dangle_opt),
        Statement::StorageDead { local: 1 },
    ];
    let dangle_locals = &[ref_u8.clone(), U8_TY, ref_u8.clone(), opt_ty(ref_u8.clone())];
    let dangle_blk = call_block(&dangle_stmts, OptionUnwrap { inner: ref_u8 }, &[copy_op(3)]);
    let dangle_out = empty.eval(dangle_locals, dangle_blk, &[]);
    fault_is("unwrap_dangle", dangle_out, Undefined, Some(InvalidReferenceProduced), "dangling");
    const SLICE_OOB: UbClass = SliceGetUncheckedOutOfBounds;
    let range_to_mut = shared.slice(Mut, Shared, false, 1);
    fault_is("range_to_mut", range_to_mut, Undefined, None, "cannot produce &mut [u8]");
    let range_from_oob = shared.slice(Shared, Shared, true, 9);
    fault_is("range_from_oob", range_from_oob, Undefined, Some(SLICE_OOB), "get_unchecked");
    let sub_underflow =
        empty.call(USIZE_PAIR, UsizeUncheckedSub, &[COPY_1, usize_lit(5)], &[Val::usize_val(3)]);
    fault_is("sub_underflow", sub_underflow, Undefined, Some(UncheckedArithOverflow), "underflow");
    let ptr_locals = &[ptr_ty(Mut, U32_TY), ptr_ty(Shared, U32_TY)];
    let opt_u8 = opt_ty(U8_TY);
    let unwrap_u8 = OptionUnwrap { inner: U8_TY };
    let len_err = shared.call(&[U8_TY, slice_ref(Shared)], SliceLen, ARG1, &[slice_ptr(0, 2)]);
    check_unsup("slice_len_dst", len_err, "SliceLen destination");
    let ptr_err = shared.call(ptr_locals, PTR_ADD_MUT_U32, arg1_one, &[PTR_0]);
    check_unsup("ptr_add_mut_mis", ptr_err, "PtrAdd argument");
    let sub_err = empty.call(&[U8_TY, USIZE_TY], UsizeUncheckedSub, arg1_one, &[Val::usize_val(2)]);
    check_unsup("sub_bad_dst", sub_err, "UsizeUncheckedSub destination");
    let mul_args = &[copy_op(1), copy_op(1)];
    let checked_err = empty.call(&[U8_TY, U8_TY], NumCheckedMul(U8_INT), mul_args, &[Val::u8(2)]);
    check_unsup("chk_arith_ty", checked_err, "checked arithmetic");
    let none_err = empty.call(&[U8_TY, opt_u8.clone()], unwrap_u8.clone(), ARG1, &[VAL_NONE]);
    check_unsup("unwrap_none", none_err, "Option::unwrap on None");
    let some_u8 = &[Val::OptionVal(Some(Box::new(Val::u8(1))))];
    let mismatch_err = empty.call(&[U32_TY, opt_u8], unwrap_u8, ARG1, some_u8);
    check_unsup("unwrap_ty_mis", mismatch_err, "Option::unwrap type mismatch");
    let bad_sig_err = empty.call(&[USIZE_TY, U8_TY], SliceLen, ARG1, &[Val::u8(0)]);
    check_unsup("invalid_sig", bad_sig_err, "invalid CoreCallOp");
}

#[test]
fn v2_discriminant_rvalue_edges() {
    let empty = Runner(CallerMemory::default());
    let opt_u8 = opt_ty(U8_TY);
    let discr_assign = |place| assign_local(0, Rvalue::Discriminant { place });
    let local1 = Place::local(1);
    let discr1 = &[discr_assign(local1.clone())];
    let discr_local1 = discr1[0].clone();
    let opt_locals = &[ISIZE_TY, opt_u8.clone()];
    let some9 = Val::OptionVal(Some(Box::new(Val::u8(9))));
    assert_eq!(ret_val(empty.discr(opt_locals, discr1, &[some9])), Val::isize_val(1));
    assert_eq!(ret_val(empty.discr(opt_locals, discr1, &[VAL_NONE])), Val::isize_val(0));
    let zst_enum = enum_ty(10, EnumTagRepr::ZeroSized, vec![7]);
    let live_local1 = Statement::StorageLive { local: 1 };
    let zst_stmts = &[live_local1.clone(), discr_local1.clone()];
    assert_eq!(ret_val(empty.discr(&[U8_TY, zst_enum], zst_stmts, &[])), Val::u8(7));
    let ord_ptr = ptr_ty(Shared, Ty::Ordering);
    let addr_of_1 = assign_local(2, Rvalue::AddressOf { mutability: Shared, place: local1 });
    let ord_stmts = &[addr_of_1.clone(), discr_local1.clone()];
    let less = &[Val::Ordering(OrderingVal::Less)];
    assert_eq!(ret_val(empty.discr(&[I8_TY, Ty::Ordering, ord_ptr], ord_stmts, less)), Val::i8(-1));
    let field0 = ProjectionElem::Field { field_idx: 0, ty: U8_TY };
    let proj_place = Place { local: 1, projection: vec![field0.clone()] };
    let proj_out = empty.discr(opt_locals, &[discr_assign(proj_place)], &[VAL_NONE]);
    check_unsup("proj_discr", proj_out, "projected Discriminant");
    let none_rv = Rvalue::AggregateOption { variant_idx: 0, inner_ty: U8_TY, payload: None };
    let dead_stmts = [
        Statement::StorageLive { local: 2 },
        assign_local(2, none_rv),
        Statement::StorageDead { local: 2 },
        discr_assign(Place::local(2)),
    ];
    let dead_out = empty.discr(&[ISIZE_TY, U8_TY, opt_u8.clone()], &dead_stmts, &[Val::u8(0)]);
    fault_is("dead_discr", dead_out, Undefined, Some(DeadLocalAccess), "dead local");
    let tuple_ty = Ty::Tuple { fields: vec![U8_TY, U8_TY] };
    let move_op = Operand::Move { local: 1, projection: vec![field0] };
    let move_f0 = assign_local(2, Rvalue::Use { operand: move_op, with_retag: false });
    let tuple_val = &[Val::Tuple(vec![Val::u8(1), Val::u8(2)])];
    let partial_stmts = &[move_f0, discr_local1.clone()];
    let partial_out = empty.discr(&[ISIZE_TY, tuple_ty, U8_TY], partial_stmts, tuple_val);
    check_unsup("partial_tup", partial_out, "partially moved tuple");
    let ptr_locals = &[ISIZE_TY, U8_TY, ptr_ty(Shared, U8_TY)];
    let indirect_out = empty.discr(ptr_locals, &[addr_of_1, discr_local1.clone()], &[Val::u8(1)]);
    check_unsup("indirect_u8", indirect_out, "requires fieldless enum or Ordering");
    let uninit_stmts = &[live_local1, discr_local1];
    let scalar_enum = enum_ty(11, EnumTagRepr::Scalar(U8_INT), vec![10, 20]);
    let uninit_opt = empty.discr(&[ISIZE_TY, opt_u8], uninit_stmts, &[]);
    fault_is("uninit_opt", uninit_opt, Undefined, Some(UninitLocalRead), "uninitialized Option");
    let uninit_enum = empty.discr(&[U8_TY, scalar_enum], uninit_stmts, &[]);
    fault_is("uninit_enum", uninit_enum, Undefined, Some(UninitLocalRead), "scalar-tagged enum");
    let uninit_ord = empty.discr(&[I8_TY, Ty::Ordering], uninit_stmts, &[]);
    fault_is("uninit_ord", uninit_ord, Undefined, Some(UninitLocalRead), "uninitialized Ordering");
}

#[test]
fn v2_validate_body_entry_edges() {
    let config = EvalConfig::profile_v2(TargetEndian::Little);
    let u8_ptr = ptr_ty(Shared, U8_TY);
    let mixed_body = v2_body(0, &[U8_TY, ref_ty(Shared, U8_TY), u8_ptr.clone()], Vec::new());
    let fake_val = Rvalue::FakeAddressOf { place: Place::local(0) };
    let deref = vec![ProjectionElem::Deref];
    let fake_stmt = Statement::Assign { local: 1, projection: deref, value: fake_val };
    let fake_blk =
        Block { statements: vec![fake_stmt], terminator: Terminator::Ret, cleanup: false };
    let bad_fake_body = v2_body(0, &[U8_TY, u8_ptr], vec![fake_blk]);
    let arg_err = validate_body_entry(&v2_body(1, &[U8_TY], Vec::new()), &config);
    err_is("arg_eq_locals", arg_err, None, "arg_count exceeds local_tys");
    let mix_err = validate_body_entry(&mixed_body, &config);
    err_is("mix_ref_raw", mix_err, None, "mixing reference and raw-pointer");
    let fake_err = validate_body_entry(&bad_fake_body, &config);
    err_is("bad_fake_addr", fake_err, None, "FakeAddressOf outside");
}

#[test]
fn ops_arith_shift_div_and_overflow_edges() {
    let assert_ovf = |op, lhs, rhs, width, signed, bits| {
        assert_bin(op, lhs, rhs, Val::overflow_pair(ScalarVal::new(width, signed, bits), true));
    };
    assert_bin(Shr, Val::i8(-16), Val::u8(2), Val::i8(-4));
    assert_bin(Shl, Val::u8(1), Val::u8(9), Val::u8(2));
    assert_bin(Shl, Val::u8(1), Val::i8(-7), Val::u8(2));
    let i8_min_bits = (i8::MIN as i128) as u128;
    assert_ovf(AddWithOverflow, Val::i8(i8::MAX), Val::i8(1), IntWidth::I8, true, i8_min_bits);
    assert_ovf(MulWithOverflow, Val::u8(200), Val::u8(2), IntWidth::I8, false, 144);
    let i128_max = Val::i128(i128::MAX);
    assert_ovf(AddWithOverflow, i128_max, Val::i128(1), IntWidth::I128, true, i128::MIN as u128);
    assert_bin(Div, Val::i8(-9), Val::i8(4), Val::i8(-2));
    assert_bin(Rem, Val::u8(9), Val::u8(4), Val::u8(1));
    assert_bin(BitAnd, Val::u8(0b1010), Val::u8(0b1100), Val::u8(0b1000));
    assert_bin(BitOr, Val::u8(0b1010), Val::u8(0b0101), Val::u8(0b1111));
    assert_bin(BitXor, Val::u8(0b1010), Val::u8(0b1100), Val::u8(0b0110));
    assert_bin(Cmp, Val::u128(u128::MAX), Val::u128(1), Val::Ordering(OrderingVal::Greater));
    const SHIFT_OVF: UbClass = UncheckedShiftOverflow;
    const ARITH_OVF: UbClass = UncheckedArithOverflow;
    let i128_min = Val::i128(i128::MIN);
    bin_ub("shl_unchk_oob", ShlUnchecked, Val::u8(1), Val::u8(8), SHIFT_OVF, "shift amount");
    bin_ub("shr_unchk_neg", ShrUnchecked, Val::i8(1), Val::i8(-1), SHIFT_OVF, "shift amount");
    bin_ub("sdiv_zero", Div, Val::i8(5), Val::i8(0), DivByZero, "signed integer division");
    bin_ub("udiv_zero", Div, Val::u8(5), Val::u8(0), DivByZero, "unsigned integer division");
    bin_ub("urem_zero", Rem, Val::u8(5), Val::u8(0), DivByZero, "unsigned integer division");
    bin_ub("sdiv_i128_min", Div, i128_min, Val::i128(-1), SignedDivOverflow, "MIN / -1");
    bin_ub("sadd_ovf", AddUnchecked, Val::i8(120), Val::i8(10), ARITH_OVF, "signed arithmetic");
    bin_ub("usub_ovf", SubUnchecked, Val::u8(3), Val::u8(4), ARITH_OVF, "unsigned arithmetic");
    let ty_mis_res = eval_bin_op(Add, &Val::u8(1), &Val::u16(1));
    err_is("scalar_ty_mis", ty_mis_res, None, "matching operand types");
    let offset_res = eval_bin_op(Offset, &Val::u8(1), &Val::u8(1));
    err_is("offset_unsup", offset_res, None, "unsupported scalar binary");
}

#[test]
fn ops_bool_char_unary_and_int_to_int_cast_edges() {
    assert_bin(Lt, VAL_FALSE, VAL_TRUE, VAL_TRUE);
    assert_bin(Lt, VAL_TRUE, VAL_FALSE, VAL_FALSE);
    assert_bin(Le, VAL_TRUE, VAL_FALSE, VAL_FALSE);
    assert_bin(Gt, VAL_TRUE, VAL_FALSE, VAL_TRUE);
    assert_bin(Ge, VAL_FALSE, VAL_TRUE, VAL_FALSE);
    assert_bin(BitAnd, VAL_TRUE, VAL_FALSE, VAL_FALSE);
    assert_bin(BitOr, VAL_FALSE, VAL_TRUE, VAL_TRUE);
    assert_bin(BitXor, VAL_TRUE, VAL_TRUE, VAL_FALSE);
    assert_bin(Cmp, Val::Char('a'), Val::Char('b'), Val::Ordering(OrderingVal::Less));
    assert_bin(Cmp, Val::Char('b'), Val::Char('a'), Val::Ordering(OrderingVal::Greater));
    assert_bin(Gt, Val::Char('b'), Val::Char('a'), VAL_TRUE);
    assert_eq!(eval_un_op(UnOp::Not, &VAL_TRUE).unwrap(), VAL_FALSE);
    assert_eq!(eval_un_op(UnOp::Not, &Val::u8(0)).unwrap(), Val::u8(255));
    assert_eq!(eval_un_op(UnOp::Neg, &Val::i8(-5)).unwrap(), Val::i8(5));
    let eval_cast = |src, dst| eval_int_to_int_cast(IntToInt, &src, &dst);
    assert_eq!(eval_cast(Val::i8(-1), U32_TY).unwrap(), Val::u32(u32::MAX));
    assert_eq!(eval_cast(Val::u8(255), U32_TY).unwrap(), Val::u32(255));
    assert_eq!(eval_cast(VAL_TRUE, U8_TY).unwrap(), Val::u8(1));
    assert_eq!(eval_cast(Val::Char('A'), U16_TY).unwrap(), Val::u16(65));
    assert_eq!(eval_cast(Val::u16(255), Ty::Char).unwrap(), Val::Char('\u{ff}'));
    err_is("bool_add", eval_bin_op(Add, &VAL_TRUE, &VAL_FALSE), None, "on bool");
    err_is("char_bitand", eval_bin_op(BitAnd, &Val::Char('a'), &Val::Char('b')), None, "on char");
    err_is("mismatched_ops", eval_bin_op(Eq, &VAL_TRUE, &Val::u8(1)), None, "non-primitive binary");
    err_is("neg_unsigned", eval_un_op(UnOp::Neg, &Val::u8(1)), None, "signed integer");
    err_is("ptr_meta_unop", eval_un_op(UnOp::PtrMetadata, &Val::u8(1)), None, "unsupported unary");
    let bad_kind_res = eval_int_to_int_cast(PtrToPtr, &Val::u8(1), &U8_TY);
    err_is("cast_bad_kind", bad_kind_res, None, "outside IntToInt");
    err_is("cast_non_int_src", eval_cast(Val::Unit, U8_TY), None, "not integer-like");
    err_is("cast_char_256", eval_cast(Val::u16(256), Ty::Char), None, "u8-range value");
    err_is("cast_char_neg", eval_cast(Val::i8(-1), Ty::Char), None, "u8-range value");
    err_is("cast_dst_bool", eval_cast(Val::u8(1), Ty::Bool), None, "not integer or char");
}
