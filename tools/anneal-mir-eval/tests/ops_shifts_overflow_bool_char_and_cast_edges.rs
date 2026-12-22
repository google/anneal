// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    eval_bin_op, eval_int_to_int_cast, eval_un_op,
    ir::{BinOp, CastKind, IntTy, IntWidth, Ty, UnOp},
    ops::int_like_bits,
    value::{FaultDetail, FaultKind, OrderingVal, ScalarVal, UbClass, Val},
};

fn int_ty(width: IntWidth, signed: bool) -> Ty {
    Ty::Int(IntTy { width, signed })
}

fn scalar_val(width: IntWidth, signed: bool, bits: u128) -> Val {
    Val::Scalar(ScalarVal::new(width, signed, bits))
}

fn assert_ub(res: Result<Val, FaultDetail>, expected: UbClass) {
    let err = res.expect_err("expected Undefined fault");
    assert_eq!(err.kind, FaultKind::Undefined);
    assert_eq!(err.ub_class, Some(expected));
}

fn assert_unsupported(res: Result<Val, FaultDetail>, needle: &str) {
    let err = res.expect_err("expected Unsupported fault");
    assert_eq!(err.kind, FaultKind::Unsupported);
    assert!(
        err.reason.contains(needle),
        "expected reason containing {needle:?}, got {:?}",
        err.reason
    );
}

#[test]
fn shift_ops_wrap_negative_counts_and_reject_unchecked_across_widths() {
    // Mixed-width and mixed-signedness shifts are valid before width/sign
    // checks for non-shift binary ops.
    assert_eq!(eval_bin_op(BinOp::Shl, &Val::i16(0x0102), &Val::u8(4)), Ok(Val::i16(0x1020)));
    assert_eq!(eval_bin_op(BinOp::Shr, &Val::i16(-8), &Val::u8(2)), Ok(Val::i16(-2)));
    assert_eq!(eval_bin_op(BinOp::Shr, &Val::u32(0x8000_0000), &Val::i8(31)), Ok(Val::u32(1)));
    assert_eq!(eval_bin_op(BinOp::Shl, &Val::i8(-1), &Val::u128(7)), Ok(Val::i8(i8::MIN)));

    // Wrapping shifts reduce negative and oversized counts via rem_euclid.
    assert_eq!(eval_bin_op(BinOp::Shl, &Val::u8(1), &Val::i8(-1)), Ok(Val::u8(0x80)));
    assert_eq!(eval_bin_op(BinOp::Shr, &Val::u8(0x80), &Val::i8(-1)), Ok(Val::u8(1)));
    assert_eq!(eval_bin_op(BinOp::Shl, &Val::i16(-1), &Val::i16(-1)), Ok(Val::i16(i16::MIN)));
    assert_eq!(eval_bin_op(BinOp::Shr, &Val::i16(i16::MIN), &Val::i16(-1)), Ok(Val::i16(-1)));
    assert_eq!(eval_bin_op(BinOp::Shl, &Val::i128(1), &Val::i8(-128)), Ok(Val::i128(1)));
    assert_eq!(eval_bin_op(BinOp::Shl, &Val::i128(1), &Val::i8(-1)), Ok(Val::i128(i128::MIN)));
    assert_eq!(
        eval_bin_op(BinOp::Shr, &Val::isize_val(16), &Val::isize_val(-62)),
        Ok(Val::isize_val(4))
    );
    assert_eq!(eval_bin_op(BinOp::Shl, &Val::u16(3), &Val::u8(16)), Ok(Val::u16(3)));
    assert_eq!(eval_bin_op(BinOp::Shr, &Val::i32(-4), &Val::u8(33)), Ok(Val::i32(-2)));

    // Unchecked shifts permit 0..(bit_width - 1) and reject bit_width or < 0
    // across every IntWidth.
    for width in
        [IntWidth::I8, IntWidth::I16, IntWidth::I32, IntWidth::I64, IntWidth::I128, IntWidth::Isize]
    {
        let bw = width.bits();
        let signed_neg = scalar_val(width, true, u128::MAX);
        assert!(eval_bin_op(BinOp::ShrUnchecked, &signed_neg, &Val::u32(bw - 1)).is_ok());
        assert!(eval_bin_op(BinOp::ShlUnchecked, &signed_neg, &Val::u32(bw - 1)).is_ok());
        assert_ub(
            eval_bin_op(BinOp::ShlUnchecked, &signed_neg, &Val::u32(bw)),
            UbClass::UncheckedShiftOverflow,
        );
        assert_ub(
            eval_bin_op(BinOp::ShrUnchecked, &signed_neg, &Val::i8(-1)),
            UbClass::UncheckedShiftOverflow,
        );
    }
    assert_ub(
        eval_bin_op(BinOp::ShlUnchecked, &Val::i128(1), &Val::i8(-128)),
        UbClass::UncheckedShiftOverflow,
    );
}

#[test]
fn arith_div_rem_overflow_and_unchecked_cover_all_widths() {
    // Signed division and remainder truncate toward zero across quadrants.
    assert_eq!(eval_bin_op(BinOp::Div, &Val::i16(-7), &Val::i16(3)), Ok(Val::i16(-2)));
    assert_eq!(eval_bin_op(BinOp::Rem, &Val::i16(-7), &Val::i16(3)), Ok(Val::i16(-1)));
    assert_eq!(eval_bin_op(BinOp::Div, &Val::i16(7), &Val::i16(-3)), Ok(Val::i16(-2)));
    assert_eq!(eval_bin_op(BinOp::Rem, &Val::i16(7), &Val::i16(-3)), Ok(Val::i16(1)));
    assert_eq!(eval_bin_op(BinOp::Div, &Val::i128(-9), &Val::i128(-4)), Ok(Val::i128(2)));
    assert_eq!(eval_bin_op(BinOp::Rem, &Val::i128(-9), &Val::i128(-4)), Ok(Val::i128(-1)));

    let widths = [
        IntWidth::I8,
        IntWidth::I16,
        IntWidth::I32,
        IntWidth::I64,
        IntWidth::I128,
        IntWidth::Isize,
    ];
    for width in widths {
        let min_bits = 1u128 << (width.bits() - 1);
        let min_val = scalar_val(width, true, min_bits);
        let neg_one = scalar_val(width, true, u128::MAX);
        let s_zero = scalar_val(width, true, 0);
        let u_zero = scalar_val(width, false, 0);
        let u_one = scalar_val(width, false, 1);

        assert_ub(eval_bin_op(BinOp::Div, &min_val, &neg_one), UbClass::SignedDivOverflow);
        assert_ub(eval_bin_op(BinOp::Rem, &min_val, &neg_one), UbClass::SignedDivOverflow);
        assert_ub(eval_bin_op(BinOp::Div, &neg_one, &s_zero), UbClass::DivByZero);
        assert_ub(eval_bin_op(BinOp::Rem, &neg_one, &s_zero), UbClass::DivByZero);
        assert_ub(eval_bin_op(BinOp::Div, &u_one, &u_zero), UbClass::DivByZero);
        assert_ub(eval_bin_op(BinOp::Rem, &u_one, &u_zero), UbClass::DivByZero);
    }
    assert_eq!(eval_bin_op(BinOp::Div, &Val::i8(-127), &Val::i8(-1)), Ok(Val::i8(127)));

    // Unchecked arithmetic boundaries: exact non-overflow passes, overflow UBs.
    assert_eq!(
        eval_bin_op(BinOp::AddUnchecked, &Val::i128(i128::MAX), &Val::i128(0)),
        Ok(Val::i128(i128::MAX))
    );
    assert_eq!(eval_bin_op(BinOp::SubUnchecked, &Val::u8(0), &Val::u8(0)), Ok(Val::u8(0)));
    assert_eq!(
        eval_bin_op(BinOp::MulUnchecked, &Val::i8(i8::MIN), &Val::i8(1)),
        Ok(Val::i8(i8::MIN))
    );
    for (op, lhs, rhs) in [
        (BinOp::AddUnchecked, Val::i128(i128::MAX), Val::i128(1)),
        (BinOp::AddUnchecked, Val::u128(u128::MAX), Val::u128(1)),
        (BinOp::SubUnchecked, Val::u8(0), Val::u8(1)),
        (BinOp::SubUnchecked, Val::i16(i16::MIN), Val::i16(1)),
        (BinOp::MulUnchecked, Val::i8(i8::MIN), Val::i8(-1)),
        (BinOp::MulUnchecked, Val::i128(i128::MIN), Val::i128(2)),
        (BinOp::MulUnchecked, Val::u64(u64::MAX), Val::u64(2)),
    ] {
        assert_ub(eval_bin_op(op, &lhs, &rhs), UbClass::UncheckedArithOverflow);
    }

    // Wrapping and WithOverflow ops share wrapped payloads on boundaries.
    assert_eq!(eval_bin_op(BinOp::Add, &Val::i16(i16::MAX), &Val::i16(1)), Ok(Val::i16(i16::MIN)));
    assert_eq!(eval_bin_op(BinOp::Sub, &Val::u16(0), &Val::u16(1)), Ok(Val::u16(u16::MAX)));
    assert_eq!(
        eval_bin_op(BinOp::Mul, &Val::u128(u128::MAX), &Val::u128(2)),
        Ok(Val::u128(u128::MAX - 1))
    );
    assert_eq!(eval_bin_op(BinOp::Mul, &Val::i8(i8::MIN), &Val::i8(-1)), Ok(Val::i8(i8::MIN)));

    assert_eq!(
        eval_bin_op(BinOp::AddWithOverflow, &Val::i128(i128::MAX), &Val::i128(1)),
        Ok(Val::overflow_pair(ScalarVal::new(IntWidth::I128, true, i128::MIN as u128), true))
    );
    assert_eq!(
        eval_bin_op(BinOp::SubWithOverflow, &Val::u128(0), &Val::u128(1)),
        Ok(Val::overflow_pair(ScalarVal::new(IntWidth::I128, false, u128::MAX), true))
    );
    assert_eq!(
        eval_bin_op(BinOp::MulWithOverflow, &Val::i8(i8::MIN), &Val::i8(-1)),
        Ok(Val::overflow_pair(ScalarVal::new(IntWidth::I8, true, (i8::MIN as i128) as u128), true))
    );
    assert_eq!(
        eval_bin_op(BinOp::AddWithOverflow, &Val::u128(u128::MAX - 1), &Val::u128(1)),
        Ok(Val::overflow_pair(ScalarVal::new(IntWidth::I128, false, u128::MAX), false))
    );
}

#[test]
fn scalar_bitwise_and_comparisons_cover_u128_and_signed_extremes() {
    let mid = (i128::MAX as u128) + 1;
    assert_eq!(eval_bin_op(BinOp::Lt, &Val::u128(mid - 1), &Val::u128(mid)), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Gt, &Val::u128(u128::MAX), &Val::u128(mid)), Ok(Val::Bool(true)));
    assert_eq!(
        eval_bin_op(BinOp::Le, &Val::u128(u128::MAX), &Val::u128(u128::MAX)),
        Ok(Val::Bool(true))
    );
    assert_eq!(
        eval_bin_op(BinOp::Ge, &Val::u128(mid), &Val::u128(u128::MAX)),
        Ok(Val::Bool(false))
    );
    assert_eq!(eval_bin_op(BinOp::Eq, &Val::u128(mid), &Val::u128(mid)), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Ne, &Val::u128(mid), &Val::u128(u128::MAX)), Ok(Val::Bool(true)));
    assert_eq!(
        eval_bin_op(BinOp::Cmp, &Val::u128(mid), &Val::u128(u128::MAX)),
        Ok(Val::Ordering(OrderingVal::Less))
    );

    assert_eq!(eval_bin_op(BinOp::Lt, &Val::i128(i128::MIN), &Val::i128(-1)), Ok(Val::Bool(true)));
    assert_eq!(
        eval_bin_op(BinOp::Cmp, &Val::i128(0), &Val::i128(-1)),
        Ok(Val::Ordering(OrderingVal::Greater))
    );
    assert_eq!(
        eval_bin_op(BinOp::Cmp, &Val::i8(-1), &Val::i8(-1)),
        Ok(Val::Ordering(OrderingVal::Equal))
    );

    assert_eq!(eval_bin_op(BinOp::BitAnd, &Val::i8(-1), &Val::i8(0x0F)), Ok(Val::i8(0x0F)));
    assert_eq!(eval_bin_op(BinOp::BitOr, &Val::i8(-2), &Val::i8(1)), Ok(Val::i8(-1)));
    assert_eq!(
        eval_bin_op(BinOp::BitXor, &Val::u128(u128::MAX), &Val::u128(mid)),
        Ok(Val::u128(i128::MAX as u128))
    );

    assert_unsupported(
        eval_bin_op(BinOp::Eq, &Val::i8(-1), &Val::u8(255)),
        "matching operand types",
    );
    assert_unsupported(
        eval_bin_op(BinOp::Add, &Val::i16(1), &Val::i32(1)),
        "matching operand types",
    );
    assert_unsupported(
        eval_bin_op(BinOp::Offset, &Val::usize_val(0), &Val::usize_val(1)),
        "unsupported scalar binary operator",
    );
}

#[test]
fn bool_char_and_cross_variant_ops_enforce_exact_domains() {
    assert_eq!(
        eval_bin_op(BinOp::BitAnd, &Val::Bool(true), &Val::Bool(false)),
        Ok(Val::Bool(false))
    );
    assert_eq!(eval_bin_op(BinOp::BitOr, &Val::Bool(false), &Val::Bool(true)), Ok(Val::Bool(true)));
    assert_eq!(
        eval_bin_op(BinOp::BitXor, &Val::Bool(true), &Val::Bool(true)),
        Ok(Val::Bool(false))
    );
    assert_eq!(eval_bin_op(BinOp::Lt, &Val::Bool(false), &Val::Bool(true)), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Le, &Val::Bool(true), &Val::Bool(true)), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Gt, &Val::Bool(false), &Val::Bool(true)), Ok(Val::Bool(false)));
    assert_eq!(eval_bin_op(BinOp::Ge, &Val::Bool(true), &Val::Bool(false)), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Eq, &Val::Bool(false), &Val::Bool(false)), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Ne, &Val::Bool(false), &Val::Bool(true)), Ok(Val::Bool(true)));

    for op in [BinOp::Cmp, BinOp::Add, BinOp::Sub, BinOp::Shl, BinOp::Shr] {
        assert_unsupported(eval_bin_op(op, &Val::Bool(true), &Val::Bool(false)), "on bool");
    }

    let c_low = Val::Char('\0');
    let c_gap_lo = Val::Char('\u{D7FF}');
    let c_gap_hi = Val::Char('\u{E000}');
    let c_max = Val::Char('\u{10FFFF}');
    assert_eq!(eval_bin_op(BinOp::Lt, &c_gap_lo, &c_gap_hi), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Le, &c_max, &c_max), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Gt, &c_max, &c_low), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Ge, &c_low, &c_max), Ok(Val::Bool(false)));
    assert_eq!(eval_bin_op(BinOp::Eq, &c_max, &c_max), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Ne, &c_low, &c_max), Ok(Val::Bool(true)));
    assert_eq!(
        eval_bin_op(BinOp::Cmp, &c_gap_hi, &c_gap_lo),
        Ok(Val::Ordering(OrderingVal::Greater))
    );
    for op in [BinOp::BitAnd, BinOp::BitOr, BinOp::BitXor, BinOp::Add, BinOp::Shl] {
        assert_unsupported(eval_bin_op(op, &c_low, &c_max), "on char");
    }

    for (lhs, rhs) in [
        (Val::Unit, Val::Unit),
        (Val::Ordering(OrderingVal::Less), Val::Ordering(OrderingVal::Less)),
        (Val::u8(1), Val::Bool(true)),
        (Val::u32(65), Val::Char('A')),
        (Val::Bool(false), Val::Char('\0')),
        (Val::range_to(1), Val::range_to(1)),
    ] {
        assert_unsupported(eval_bin_op(BinOp::Eq, &lhs, &rhs), "non-primitive binary op");
    }
}

#[test]
fn unary_int_like_bits_and_int_to_int_cast_edges() {
    assert_eq!(eval_un_op(UnOp::Not, &Val::Bool(true)), Ok(Val::Bool(false)));
    assert_eq!(eval_un_op(UnOp::Not, &Val::i8(-1)), Ok(Val::i8(0)));
    assert_eq!(eval_un_op(UnOp::Not, &Val::i8(0)), Ok(Val::i8(-1)));
    assert_eq!(eval_un_op(UnOp::Not, &Val::i128(-1)), Ok(Val::i128(0)));
    assert_eq!(eval_un_op(UnOp::Not, &Val::u128(0)), Ok(Val::u128(u128::MAX)));

    assert_eq!(eval_un_op(UnOp::Neg, &Val::i8(i8::MIN)), Ok(Val::i8(i8::MIN)));
    assert_eq!(eval_un_op(UnOp::Neg, &Val::i16(i16::MIN)), Ok(Val::i16(i16::MIN)));
    assert_eq!(eval_un_op(UnOp::Neg, &Val::i128(i128::MIN)), Ok(Val::i128(i128::MIN)));
    assert_eq!(eval_un_op(UnOp::Neg, &Val::i8(42)), Ok(Val::i8(-42)));
    assert_unsupported(eval_un_op(UnOp::Neg, &Val::u8(1)), "requires a signed integer");
    assert_unsupported(eval_un_op(UnOp::Neg, &Val::Bool(true)), "unsupported unary");
    assert_unsupported(eval_un_op(UnOp::PtrMetadata, &Val::u64(1)), "unsupported unary");

    assert_eq!(int_like_bits(&Val::i8(-1)), Some(u128::MAX));
    assert_eq!(int_like_bits(&Val::i16(-2)), Some((-2i128) as u128));
    assert_eq!(int_like_bits(&Val::i128(i128::MIN)), Some(1u128 << 127));
    assert_eq!(int_like_bits(&Val::Bool(false)), Some(0));
    assert_eq!(int_like_bits(&Val::Bool(true)), Some(1));
    assert_eq!(int_like_bits(&Val::Char('\u{10FFFF}')), Some(0x0010_FFFF));
    assert_eq!(int_like_bits(&Val::Unit), None);
    assert_eq!(int_like_bits(&Val::Ordering(OrderingVal::Equal)), None);
    assert_eq!(int_like_bits(&Val::range_to(1)), None);

    // Sign extension, zero extension, and truncation through IntToInt casts.
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::i8(-1), &int_ty(IntWidth::I128, false)),
        Ok(Val::u128(u128::MAX))
    );
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::i8(-1), &int_ty(IntWidth::I128, true)),
        Ok(Val::i128(-1))
    );
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::u8(0xFF), &int_ty(IntWidth::I16, true)),
        Ok(Val::i16(255))
    );
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::Bool(true), &int_ty(IntWidth::I128, true)),
        Ok(Val::i128(1))
    );
    assert_eq!(
        eval_int_to_int_cast(
            CastKind::IntToInt,
            &Val::Char('\u{10FFFF}'),
            &int_ty(IntWidth::I32, false)
        ),
        Ok(Val::u32(0x0010_FFFF))
    );
    assert_eq!(
        eval_int_to_int_cast(
            CastKind::IntToInt,
            &Val::Char('\u{10FFFF}'),
            &int_ty(IntWidth::I8, false)
        ),
        Ok(Val::u8(0xFF))
    );
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::i16(-2), &int_ty(IntWidth::I8, false)),
        Ok(Val::u8(0xFE))
    );

    // Target Ty::Char accepts 0..=255 and rejects negative sign-extended
    // values or values > 255.
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::i8(0), &Ty::Char),
        Ok(Val::Char('\0'))
    );
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::u128(255), &Ty::Char),
        Ok(Val::Char('\u{FF}'))
    );
    assert_eq!(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::Bool(true), &Ty::Char),
        Ok(Val::Char('\u{1}'))
    );
    assert_unsupported(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::i8(-1), &Ty::Char),
        "u8-range",
    );
    assert_unsupported(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::u16(256), &Ty::Char),
        "u8-range",
    );
    assert_unsupported(
        eval_int_to_int_cast(CastKind::IntToInt, &Val::Char('\u{10FFFF}'), &Ty::Char),
        "u8-range",
    );

    for kind in [CastKind::PtrToPtr, CastKind::IntToPtr, CastKind::Unsize, CastKind::Unsupported] {
        assert_unsupported(
            eval_int_to_int_cast(kind, &Val::u8(1), &int_ty(IntWidth::I32, false)),
            "cast kind outside IntToInt",
        );
    }
    let src_err = eval_int_to_int_cast(
        CastKind::IntToInt,
        &Val::Ordering(OrderingVal::Less),
        &int_ty(IntWidth::I8, true),
    )
    .expect_err("expected Unsupported fault for Ordering cast source");
    assert_eq!(src_err.kind, FaultKind::Unsupported);
    for target in [Ty::Unit, Ty::Ordering, Ty::Str] {
        let tgt_err = eval_int_to_int_cast(CastKind::IntToInt, &Val::u8(1), &target)
            .expect_err("expected Unsupported fault for non-int cast target");
        assert_eq!(tgt_err.kind, FaultKind::Unsupported);
    }
}
