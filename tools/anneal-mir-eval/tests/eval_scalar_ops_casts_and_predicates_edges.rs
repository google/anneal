// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `anneal_mir_eval::ops` and `anneal_mir_eval::value`
//! predicates covering shifts, overflow pairs, bool/char ops, and casts.

use anneal_mir_eval::{
    BinOp, CastKind, EnumTagRepr, EnumTy, FaultDetail, FaultKind, IntTy, IntWidth, Mutability,
    OrderingVal, PtrVal, ScalarVal, Ty, UbClass, UnOp, Val, check_args_match, check_val,
    enum_admitted, eval_bin_op, eval_int_to_int_cast, eval_un_op, is_int_like_ty,
    is_primitive_readable_ty, is_supported_local_ty, is_supported_v1_local_ty,
    is_supported_v2_local_ty, is_unicode_scalar, is_zst_enum_ty,
    ops::int_like_bits,
    val_ty,
    value::{find_discr_variant, is_option_payload_supported_v2, tag_bits_to_discr_bits},
};

fn assert_ub(res: Result<Val, FaultDetail>, expected_ub: UbClass, needle: &str) {
    match res {
        Ok(val) => panic!("expected UB {expected_ub:?} ({needle:?}); got Ok({val:?})"),
        Err(detail) => assert!(
            detail.kind == FaultKind::Undefined
                && detail.ub_class == Some(expected_ub)
                && detail.reason.contains(needle),
            "expected UB {expected_ub:?} containing {needle:?}; got {detail:?}"
        ),
    }
}

fn assert_unsup(res: Result<Val, FaultDetail>, needle: &str) {
    match res {
        Ok(val) => panic!("expected Unsupported ({needle:?}); got Ok({val:?})"),
        Err(detail) => assert!(
            detail.kind == FaultKind::Unsupported
                && detail.ub_class.is_none()
                && detail.reason.contains(needle),
            "expected Unsupported containing {needle:?}; got {detail:?}"
        ),
    }
}

fn int_ty(width: IntWidth, signed: bool) -> Ty {
    Ty::Int(IntTy { width, signed })
}

#[test]
fn eval_arith_shift_overflow_and_fault_edges() {
    // 128-bit and 8-bit MIN / -1, MIN % -1, and division/remainder by zero.
    assert_ub(
        eval_bin_op(BinOp::Div, &Val::i128(i128::MIN), &Val::i128(-1)),
        UbClass::SignedDivOverflow,
        "MIN / -1",
    );
    assert_ub(
        eval_bin_op(BinOp::Rem, &Val::i128(i128::MIN), &Val::i128(-1)),
        UbClass::SignedDivOverflow,
        "MIN / -1",
    );
    assert_eq!(
        eval_bin_op(BinOp::Div, &Val::i128(i128::MIN + 1), &Val::i128(-1)),
        Ok(Val::i128(i128::MAX))
    );
    assert_ub(
        eval_bin_op(BinOp::Div, &Val::i8(i8::MIN), &Val::i8(-1)),
        UbClass::SignedDivOverflow,
        "MIN / -1",
    );
    assert_ub(eval_bin_op(BinOp::Div, &Val::i8(5), &Val::i8(0)), UbClass::DivByZero, "by zero");
    assert_ub(eval_bin_op(BinOp::Rem, &Val::u8(5), &Val::u8(0)), UbClass::DivByZero, "by zero");

    // Signed & unsigned WithOverflow (`lossy` and 128-bit `host_overflow`).
    let pair_i8 = |val: i8, ovf: bool| {
        Val::overflow_pair(ScalarVal::new(IntWidth::I8, true, (val as i128) as u128), ovf)
    };
    let pair_u8 = |val: u8, ovf: bool| {
        Val::overflow_pair(ScalarVal::new(IntWidth::I8, false, u128::from(val)), ovf)
    };
    let pair_i128 = |val: i128, ovf: bool| {
        Val::overflow_pair(ScalarVal::new(IntWidth::I128, true, val as u128), ovf)
    };
    let pair_u128 =
        |val: u128, ovf: bool| Val::overflow_pair(ScalarVal::new(IntWidth::I128, false, val), ovf);

    assert_eq!(
        eval_bin_op(BinOp::SubWithOverflow, &Val::i8(-120), &Val::i8(20)),
        Ok(pair_i8(116, true))
    );
    assert_eq!(
        eval_bin_op(BinOp::SubWithOverflow, &Val::i8(-120), &Val::i8(-20)),
        Ok(pair_i8(-100, false))
    );
    assert_eq!(
        eval_bin_op(BinOp::MulWithOverflow, &Val::i8(20), &Val::i8(10)),
        Ok(pair_i8(-56, true))
    );
    assert_eq!(
        eval_bin_op(BinOp::AddWithOverflow, &Val::i128(i128::MAX), &Val::i128(1)),
        Ok(pair_i128(i128::MIN, true))
    );
    assert_eq!(
        eval_bin_op(BinOp::SubWithOverflow, &Val::u8(1), &Val::u8(2)),
        Ok(pair_u8(255, true))
    );
    assert_eq!(
        eval_bin_op(BinOp::SubWithOverflow, &Val::u8(10), &Val::u8(3)),
        Ok(pair_u8(7, false))
    );
    assert_eq!(
        eval_bin_op(BinOp::MulWithOverflow, &Val::u8(20), &Val::u8(20)),
        Ok(pair_u8(144, true))
    );
    assert_eq!(
        eval_bin_op(BinOp::MulWithOverflow, &Val::u128(u128::MAX), &Val::u128(2)),
        Ok(pair_u128(u128::MAX - 1, true))
    );
    assert_eq!(eval_bin_op(BinOp::Div, &Val::u128(10), &Val::u128(3)), Ok(Val::u128(3)));
    assert_eq!(eval_bin_op(BinOp::Rem, &Val::u128(10), &Val::u128(3)), Ok(Val::u128(1)));

    // Unchecked arithmetic overflow vs wrapping shift & negative shift amounts.
    assert_ub(
        eval_bin_op(BinOp::SubUnchecked, &Val::i8(-120), &Val::i8(20)),
        UbClass::UncheckedArithOverflow,
        "signed",
    );
    assert_ub(
        eval_bin_op(BinOp::MulUnchecked, &Val::u8(20), &Val::u8(20)),
        UbClass::UncheckedArithOverflow,
        "unsigned",
    );
    assert_eq!(eval_bin_op(BinOp::Shl, &Val::u8(1), &Val::i8(-1)), Ok(Val::u8(128)));
    assert_eq!(eval_bin_op(BinOp::Shl, &Val::u8(1), &Val::u8(8)), Ok(Val::u8(1)));
    assert_eq!(eval_bin_op(BinOp::ShlUnchecked, &Val::u8(1), &Val::u8(7)), Ok(Val::u8(128)));
    assert_eq!(eval_bin_op(BinOp::Shr, &Val::i8(-4), &Val::u8(1)), Ok(Val::i8(-2)));
    assert_ub(
        eval_bin_op(BinOp::ShlUnchecked, &Val::u8(1), &Val::i8(-1)),
        UbClass::UncheckedShiftOverflow,
        "shift",
    );
    assert_ub(
        eval_bin_op(BinOp::ShrUnchecked, &Val::i8(-4), &Val::u8(8)),
        UbClass::UncheckedShiftOverflow,
        "shift",
    );
}

#[test]
fn eval_scalar_bool_char_unary_and_cast_edges() {
    // Mismatched scalar types, scalar bitwise/cmp, and unsupported `Offset`.
    assert_unsup(eval_bin_op(BinOp::Add, &Val::u8(1), &Val::u16(1)), "matching operand types");
    assert_unsup(eval_bin_op(BinOp::Eq, &Val::u8(1), &Val::i8(1)), "matching operand types");
    assert_unsup(eval_bin_op(BinOp::Offset, &Val::u8(1), &Val::u8(1)), "unsupported scalar");
    assert_eq!(eval_bin_op(BinOp::BitAnd, &Val::u8(0b1100), &Val::u8(0b1010)), Ok(Val::u8(0b1000)));
    assert_eq!(eval_bin_op(BinOp::BitOr, &Val::u8(0b1100), &Val::u8(0b1010)), Ok(Val::u8(0b1110)));
    assert_eq!(eval_bin_op(BinOp::BitXor, &Val::u8(0b1100), &Val::u8(0b1010)), Ok(Val::u8(0b0110)));
    assert_eq!(
        eval_bin_op(BinOp::Cmp, &Val::i8(-2), &Val::i8(1)),
        Ok(Val::Ordering(OrderingVal::Less))
    );
    assert_eq!(eval_bin_op(BinOp::Ge, &Val::u8(2), &Val::u8(2)), Ok(Val::Bool(true)));

    // Full `Bool` and `Char` operator matrices plus unsupported op errors.
    let bool_true = Val::Bool(true);
    let bool_false = Val::Bool(false);
    for (op, lhs, rhs, expect) in [
        (BinOp::Eq, &bool_false, &bool_false, true),
        (BinOp::Ne, &bool_false, &bool_true, true),
        (BinOp::Lt, &bool_false, &bool_true, true),
        (BinOp::Lt, &bool_true, &bool_false, false),
        (BinOp::Le, &bool_false, &bool_true, true),
        (BinOp::Le, &bool_true, &bool_false, false),
        (BinOp::Gt, &bool_true, &bool_false, true),
        (BinOp::Gt, &bool_false, &bool_true, false),
        (BinOp::Ge, &bool_true, &bool_false, true),
        (BinOp::Ge, &bool_false, &bool_true, false),
        (BinOp::BitAnd, &bool_true, &bool_false, false),
        (BinOp::BitOr, &bool_false, &bool_true, true),
        (BinOp::BitXor, &bool_true, &bool_true, false),
    ] {
        assert_eq!(eval_bin_op(op, lhs, rhs), Ok(Val::Bool(expect)), "bool op {op:?}");
    }
    assert_unsup(eval_bin_op(BinOp::Add, &bool_true, &bool_false), "on bool");

    let char_a = Val::Char('a');
    let char_b = Val::Char('b');
    for (op, lhs, rhs, expect) in [
        (BinOp::Eq, &char_a, &char_a, true),
        (BinOp::Ne, &char_a, &char_b, true),
        (BinOp::Lt, &char_a, &char_b, true),
        (BinOp::Le, &char_a, &char_a, true),
        (BinOp::Gt, &char_b, &char_a, true),
        (BinOp::Ge, &char_a, &char_b, false),
    ] {
        assert_eq!(eval_bin_op(op, lhs, rhs), Ok(Val::Bool(expect)), "char op {op:?}");
    }
    assert_eq!(eval_bin_op(BinOp::Cmp, &char_b, &char_a), Ok(Val::Ordering(OrderingVal::Greater)));
    assert_unsup(eval_bin_op(BinOp::Add, &char_a, &char_b), "on char");
    assert_unsup(eval_bin_op(BinOp::Eq, &bool_true, &char_a), "mismatched or non-primitive");

    // Unary ops, `int_like_bits`, and `eval_int_to_int_cast`.
    assert_eq!(eval_un_op(UnOp::Not, &bool_true), Ok(Val::Bool(false)));
    assert_eq!(eval_un_op(UnOp::Not, &Val::u8(0x0f)), Ok(Val::u8(0xf0)));
    assert_eq!(eval_un_op(UnOp::Neg, &Val::i8(-5)), Ok(Val::i8(5)));
    assert_unsup(eval_un_op(UnOp::Neg, &Val::u8(5)), "signed integer");
    assert_unsup(eval_un_op(UnOp::Not, &char_a), "unsupported unary");

    assert_eq!(int_like_bits(&Val::i8(-1)), Some(u128::MAX));
    assert_eq!(int_like_bits(&Val::u8(42)), Some(42));
    assert_eq!(int_like_bits(&bool_true), Some(1));
    assert_eq!(int_like_bits(&bool_false), Some(0));
    assert_eq!(int_like_bits(&Val::Char('A')), Some(65));
    assert_eq!(int_like_bits(&Val::Unit), None);

    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::i8(-1), &int_ty(IntWidth::I16, false)),
        Ok(Val::u16(u16::MAX))
    );
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::u16(255), &Ty::Char),
        Ok(Val::Char('\u{ff}'))
    );
    assert_unsup(
        eval_int_to_int_cast(CastKind::PtrToPtr, &Val::u8(1), &int_ty(IntWidth::I8, false)),
        "outside IntToInt",
    );
    assert_unsup(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::Unit, &int_ty(IntWidth::I8, false)),
        "not integer-like",
    );
    assert_unsup(eval_int_to_int_cast(CastKind::IntToInt, &Val::u16(256), &Ty::Char), "u8-range");
    assert_unsup(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::u8(1), &Ty::Bool),
        "integer or char",
    );
}

#[test]
fn enum_admitted_tag_bits_and_unicode_predicates() {
    let tag_i8 = IntTy { width: IntWidth::I8, signed: true };
    let tag_u8 = IntTy { width: IntWidth::I8, signed: false };
    assert_eq!(tag_bits_to_discr_bits(tag_i8, IntWidth::I16, 0xff), 0xffff);
    assert_eq!(tag_bits_to_discr_bits(tag_i8, IntWidth::I8, 0xff), 0xff);
    assert_eq!(tag_bits_to_discr_bits(tag_u8, IntWidth::I16, 0xff), 0xff);

    let zst_one = EnumTy {
        id: 1,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::ZeroSized,
        discriminants: vec![0],
    };
    let zst_two = EnumTy { discriminants: vec![0, 1], ..zst_one.clone() };
    let scalar_ok = EnumTy {
        tag_repr: EnumTagRepr::Scalar(tag_u8),
        discriminants: vec![0, 2],
        ..zst_one.clone()
    };
    let empty_e = EnumTy { discriminants: vec![], ..scalar_ok.clone() };
    let dup_e = EnumTy { discriminants: vec![1, 1], ..scalar_ok.clone() };
    let oob_mask_e = EnumTy { discriminants: vec![0x100], ..scalar_ok.clone() };
    let bad_ext_e = EnumTy {
        discr_width: IntWidth::I16,
        tag_repr: EnumTagRepr::Scalar(tag_i8),
        discriminants: vec![0xff],
        ..zst_one.clone()
    };

    assert!(enum_admitted(&zst_one) && is_zst_enum_ty(&zst_one));
    assert!(!enum_admitted(&zst_two) && !is_zst_enum_ty(&zst_two));
    assert!(enum_admitted(&scalar_ok) && !is_zst_enum_ty(&scalar_ok));
    assert!(!enum_admitted(&empty_e) && !enum_admitted(&dup_e));
    assert!(!enum_admitted(&oob_mask_e) && !enum_admitted(&bad_ext_e));
    assert_eq!(find_discr_variant(2, &scalar_ok.discriminants), Some(1));
    assert_eq!(find_discr_variant(9, &scalar_ok.discriminants), None);

    // Exact Unicode scalar boundaries around UTF-16 surrogates and `0x10FFFF`.
    for (bits, expect) in [
        (0x0000, true),
        (0xD7FF, true),
        (0xD800, false),
        (0xDFFF, false),
        (0xE000, true),
        (0x10_FFFF, true),
        (0x11_0000, false),
    ] {
        assert_eq!(is_unicode_scalar(bits), expect, "unicode scalar check at 0x{bits:x}");
    }
}

#[test]
fn val_ty_check_val_and_supported_local_ty_edges() {
    let u8_ty = int_ty(IntWidth::I8, false);
    let usize_ty = int_ty(IntWidth::Isize, false);
    let enum_ok = EnumTy {
        id: 2,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
        discriminants: vec![0, 5],
    };
    let enum_bad = EnumTy { discriminants: vec![0, 0], ..enum_ok.clone() };

    let raw_sv = Val::Scalar(ScalarVal::from_raw_untruncated(IntWidth::I8, false, 0x1ff));
    assert_eq!(val_ty(&raw_sv), None);
    assert_eq!(val_ty(&Val::Unit), Some(Ty::Unit));
    assert_eq!(val_ty(&Val::Ordering(OrderingVal::Equal)), Some(Ty::Ordering));
    assert_eq!(
        val_ty(&Val::EnumVal { ty: enum_ok.clone(), variant: 1 }),
        Some(Ty::Enum(enum_ok.clone()))
    );
    assert_eq!(val_ty(&Val::EnumVal { ty: enum_ok.clone(), variant: 2 }), None);
    assert_eq!(val_ty(&Val::EnumVal { ty: enum_bad.clone(), variant: 0 }), None);
    let ovf_val = Val::overflow_pair(ScalarVal::new(IntWidth::I8, false, 7), false);
    assert_eq!(
        val_ty(&ovf_val),
        Some(Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false }))
    );
    assert_eq!(val_ty(&Val::Tuple(vec![Val::Bool(true), Val::Bool(false)])), None);
    assert_eq!(val_ty(&Val::Tuple(vec![Val::Unit; 3])), None);

    // `check_val` v1 vs v2: `Ptr`, `SlicePtr`, `Range*`, `Tuple`, `OptionVal`.
    let ptr_ok = PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize };
    let ptr_bad_w = PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::I32 };
    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
    let ref_str = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    let ref_mut_str = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(Ty::Str) };
    let ref_slice_u8 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty.clone()) }),
    };

    assert!(!check_val(&Val::Ptr(ptr_ok), &ref_u8, false));
    assert!(check_val(&Val::Ptr(ptr_ok), &ref_u8, true));
    assert!(!check_val(&Val::Ptr(ptr_bad_w), &ref_u8, true));
    assert!(!check_val(&Val::Ptr(ptr_ok), &ref_str, true));
    assert!(check_val(&Val::slice_ptr(ptr_ok, 3), &ref_str, true));
    assert!(!check_val(&Val::slice_ptr(ptr_ok, 3), &ref_mut_str, true));
    assert!(check_val(&Val::slice_ptr(ptr_ok, 2), &ref_slice_u8, true));
    assert!(!check_val(&Val::slice_ptr(ptr_ok, 2), &ref_u8, true));
    assert!(check_val(&Val::range_to(4), &Ty::RangeTo { elem: Box::new(usize_ty.clone()) }, true));
    assert!(!check_val(
        &Val::range_from(4),
        &Ty::RangeFrom { elem: Box::new(u8_ty.clone()) },
        true
    ));
    let tup_ty = Ty::Tuple { fields: vec![u8_ty.clone(), Ty::Bool] };
    assert!(check_val(&ovf_val, &tup_ty, true));
    assert!(!check_val(&ovf_val, &Ty::Tuple { fields: vec![u8_ty.clone()] }, true));
    let opt_u8 = Ty::Option { elem: Box::new(u8_ty.clone()) };
    assert!(check_val(&Val::OptionVal(None), &opt_u8, true));
    assert!(check_val(&Val::OptionVal(Some(Box::new(Val::u8(9)))), &opt_u8, true));
    assert!(!check_val(&Val::OptionVal(Some(Box::new(Val::Bool(true)))), &opt_u8, true));
    assert!(check_args_match(&[Val::u8(1), Val::Bool(false)], &[u8_ty.clone(), Ty::Bool], true));
    assert!(!check_args_match(&[Val::u8(1)], &[u8_ty.clone(), Ty::Bool], true));

    // Profile v1/v2 local-type, Option-payload, and primitive predicates.
    let ovf_ty = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    let ref_ovf = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(ovf_ty.clone()) };
    let opt_opt = Ty::Option { elem: Box::new(opt_u8.clone()) };
    assert!(is_supported_v1_local_ty(&tup_ty) && !is_supported_v1_local_ty(&ref_u8));
    assert!(is_supported_local_ty(&ref_u8, true) && !is_supported_local_ty(&ref_u8, false));
    assert!(is_supported_v2_local_ty(&ref_str) && !is_supported_v2_local_ty(&ref_mut_str));
    assert!(!is_supported_v2_local_ty(&ref_ovf) && !is_supported_v2_local_ty(&opt_opt));
    assert!(
        is_option_payload_supported_v2(&Ty::Unit) && !is_option_payload_supported_v2(&Ty::Ordering)
    );
    assert!(is_primitive_readable_ty(&ovf_ty) && !is_primitive_readable_ty(&Ty::Enum(enum_ok)));
    assert!(!is_primitive_readable_ty(&Ty::Ordering));
    assert!(is_int_like_ty(&Ty::Char) && !is_int_like_ty(&Ty::Unit));
}
