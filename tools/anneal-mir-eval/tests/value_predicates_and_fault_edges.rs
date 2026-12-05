// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests mirroring `Trusted.MirSemantics` value predicates
//! (`enumAdmitted`, `checkVal`/`checkValV2`, `isSupportedV2LocalTy`,
//! `isOptionPayloadSupportedV2`), `evalConstLit`, and `UbClass` witness
//! classification.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    AllocByte, CallerMemory, ConstLit, EnumTagRepr, EnumTy, FaultDetail, FaultKind, IntTy,
    IntWidth, Mutability, OrderingVal, Outcome, PtrVal, RodataByte, ScalarVal, TerminalOut, Ty,
    UbClass, Val, WitnessClass, check_args_match, check_val, enum_admitted, eval_const_lit,
    is_int_like_ty, is_primitive_readable_ty, is_supported_local_ty, is_supported_v1_local_ty,
    is_supported_v2_local_ty, is_undefined_fault, is_unicode_scalar, is_zst_enum_ty, val_ty,
    value::{find_discr_variant, is_option_payload_supported_v2, tag_bits_to_discr_bits},
};

fn int_ty(width: IntWidth, signed: bool) -> Ty {
    Ty::Int(IntTy { width, signed })
}

fn ref_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}

fn ptr_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}

fn opt_ty(elem: Ty) -> Ty {
    Ty::Option { elem: Box::new(elem) }
}

fn slice_ty(elem: Ty) -> Ty {
    Ty::Slice { elem: Box::new(elem) }
}

fn tup_ty(fields: Vec<Ty>) -> Ty {
    Ty::Tuple { fields }
}

fn zst_enum(discriminants: Vec<u128>) -> EnumTy {
    EnumTy {
        id: 1,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::ZeroSized,
        discriminants,
    }
}

fn scalar_enum(tag: IntTy, discr_width: IntWidth, discr_signed: bool, discrs: Vec<u128>) -> EnumTy {
    EnumTy {
        id: 2,
        discr_width,
        discr_signed,
        tag_repr: EnumTagRepr::Scalar(tag),
        discriminants: discrs,
    }
}

#[test]
fn ty_predicates_table_and_unicode_scalar_edges() {
    assert!([0u128, 0xD7FF, 0xE000, 0x10_FFFF].into_iter().all(is_unicode_scalar));
    assert!([0xD800u128, 0xDFFF, 0x11_0000, u128::MAX].into_iter().all(|b| !is_unicode_scalar(b)));

    let u8_ty = int_ty(IntWidth::I8, false);
    let usize_ty = int_ty(IntWidth::Isize, false);
    let i32_ity = IntTy { width: IntWidth::I32, signed: true };
    let zst_ok = zst_enum(vec![0]);
    let zst_two = zst_enum(vec![0, 1]);
    let u8_tag = IntTy { width: IntWidth::I8, signed: false };
    let scalar_ok = scalar_enum(u8_tag, IntWidth::I8, false, vec![0, 2]);
    let ref_u8 = ref_ty(Mutability::Shared, u8_ty.clone());
    let ptr_u8 = ptr_ty(Mutability::Shared, u8_ty.clone());
    let rto = |elem: Ty| Ty::RangeTo { elem: Box::new(elem) };
    let rfrom = |elem: Ty| Ty::RangeFrom { elem: Box::new(elem) };

    assert!(is_zst_enum_ty(&zst_ok) && !is_zst_enum_ty(&zst_two));
    assert!(!is_zst_enum_ty(&zst_enum(vec![])) && !is_zst_enum_ty(&scalar_ok));

    // Table: (ty, v1, v2, primitive_readable, int_like, option_payload_v2).
    let rows: Vec<(Ty, bool, bool, bool, bool, bool)> = vec![
        (Ty::Bool, true, true, true, true, true),
        (Ty::Char, true, true, true, true, false),
        (u8_ty.clone(), true, true, true, true, true),
        (Ty::Ordering, true, true, false, false, false),
        (Ty::Unit, true, true, false, false, true),
        (Ty::Never, true, true, false, false, false),
        (Ty::Enum(zst_ok), true, true, false, false, false),
        (Ty::Enum(scalar_ok), true, true, false, false, false),
        (Ty::Enum(zst_two), false, false, false, false, false),
        (Ty::OverflowPair(i32_ity), true, true, true, false, false),
        (tup_ty(vec![Ty::Int(i32_ity), Ty::Bool]), true, true, true, false, false),
        (tup_ty(vec![u8_ty.clone(), Ty::Bool, Ty::Unit]), false, true, false, false, false),
        (tup_ty(vec![Ty::Str]), false, false, false, false, false),
        (ref_ty(Mutability::Shared, Ty::Str), false, true, false, false, true),
        (ref_ty(Mutability::Mut, Ty::Str), false, false, false, false, true),
        (ptr_ty(Mutability::Shared, Ty::Str), false, false, false, false, true),
        (ref_u8.clone(), false, true, false, false, true),
        (ptr_u8.clone(), false, true, false, false, true),
        (ref_ty(Mutability::Shared, Ty::OverflowPair(i32_ity)), false, false, false, false, true),
        (ptr_ty(Mutability::Mut, slice_ty(u8_ty.clone())), false, true, false, false, true),
        (ref_ty(Mutability::Shared, slice_ty(Ty::Bool)), false, false, false, false, true),
        (slice_ty(u8_ty.clone()), false, false, false, false, false),
        (Ty::Str, false, false, false, false, false),
        (rto(usize_ty.clone()), false, true, false, false, false),
        (rto(u8_ty.clone()), false, false, false, false, false),
        (rfrom(usize_ty), false, true, false, false, false),
        (rfrom(u8_ty.clone()), false, false, false, false, false),
        (Ty::Range { elem: Box::new(u8_ty.clone()) }, false, false, false, false, false),
        (opt_ty(Ty::Unit), false, true, false, false, false),
        (opt_ty(Ty::Bool), false, true, false, false, false),
        (opt_ty(ref_u8), false, true, false, false, false),
        (opt_ty(u8_ty.clone()), false, true, false, false, false),
        (opt_ty(ptr_u8), false, true, false, false, false),
        (opt_ty(Ty::Char), false, false, false, false, false),
        (opt_ty(opt_ty(Ty::Unit)), false, false, false, false, false),
        (Ty::Array { elem: Box::new(u8_ty), len: 4 }, false, false, false, false, false),
        (Ty::Unsupported, false, false, false, false, false),
    ];
    for (ty, v1, v2, prim, int_like, opt_payload) in rows {
        assert_eq!(is_supported_v1_local_ty(&ty), v1, "v1: {ty:?}");
        assert_eq!(is_supported_v2_local_ty(&ty), v2, "v2: {ty:?}");
        assert_eq!(is_supported_local_ty(&ty, false), v1, "local v1: {ty:?}");
        assert_eq!(is_supported_local_ty(&ty, true), v2, "local v2: {ty:?}");
        assert_eq!(is_primitive_readable_ty(&ty), prim, "prim: {ty:?}");
        assert_eq!(is_int_like_ty(&ty), int_like, "int_like: {ty:?}");
        assert_eq!(is_option_payload_supported_v2(&ty), opt_payload, "opt_payload: {ty:?}");
    }
}

#[test]
fn val_ty_check_val_args_and_enum_admitted_edges() {
    let i8_s = IntTy { width: IntWidth::I8, signed: true };
    let i8_u = IntTy { width: IntWidth::I8, signed: false };
    assert_eq!(tag_bits_to_discr_bits(i8_s, IntWidth::I32, 0xff), 0xffff_ffff);
    assert_eq!(tag_bits_to_discr_bits(i8_u, IntWidth::I32, 0xff), 0xff);
    assert_eq!(find_discr_variant(7, &[3, 7, 9]), Some(1));
    assert_eq!(find_discr_variant(5, &[3, 7, 9]), None);

    let signed_ok = scalar_enum(i8_s, IntWidth::I32, true, vec![0, 0xffff_ffff]);
    let signed_bad = scalar_enum(i8_s, IntWidth::I32, false, vec![0, 0xff]);
    assert!(enum_admitted(&signed_ok) && !enum_admitted(&signed_bad));
    assert!(!enum_admitted(&zst_enum(vec![])) && !enum_admitted(&zst_enum(vec![256])));
    for discrs in [vec![], vec![1, 1], vec![256]] {
        assert!(!enum_admitted(&scalar_enum(i8_u, IntWidth::I8, false, discrs)));
    }

    let raw_bad = ScalarVal::from_raw_untruncated(IntWidth::I8, false, 0x100);
    assert!(!raw_bad.wf() && raw_bad.truncated_bits() == 0);
    assert_eq!(ScalarVal::new(IntWidth::I8, true, 0xfe).to_signed_i128(), -2);
    assert_eq!(
        [OrderingVal::Less, OrderingVal::Equal, OrderingVal::Greater].map(OrderingVal::tag_bits),
        [255, 0, 1]
    );
    assert_eq!(OrderingVal::from_tag_bits(2), None);

    let u8_ty = int_ty(IntWidth::I8, false);
    let i32_ity = IntTy { width: IntWidth::I32, signed: true };
    let ptr64 = PtrVal { alloc_id: Some(1), offset_bytes: 4, width: IntWidth::Isize };
    let ptr32 = PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::I32 };
    let ov_pair = Val::overflow_pair(ScalarVal::new(IntWidth::I32, true, 7), true);
    let ov_tuple_ty = tup_ty(vec![int_ty(IntWidth::I32, true), Ty::Bool]);

    // val_ty accepts well-formed Profile v1 values and rejects others.
    let v1_scalars = [
        (Val::u8(1), IntWidth::I8, false),
        (Val::u16(2), IntWidth::I16, false),
        (Val::u32(3), IntWidth::I32, false),
        (Val::u64(4), IntWidth::I64, false),
        (Val::u128(5), IntWidth::I128, false),
        (Val::usize_val(6), IntWidth::Isize, false),
        (Val::i8(-1), IntWidth::I8, true),
        (Val::i16(-2), IntWidth::I16, true),
        (Val::i32(-3), IntWidth::I32, true),
        (Val::i64(-4), IntWidth::I64, true),
        (Val::i128(-5), IntWidth::I128, true),
        (Val::isize_val(-6), IntWidth::Isize, true),
    ];
    let mut v1_cases: Vec<(Val, Ty)> =
        v1_scalars.into_iter().map(|(v, w, s)| (v, int_ty(w, s))).collect();
    v1_cases.extend([
        (Val::Bool(true), Ty::Bool),
        (Val::Char('a'), Ty::Char),
        (Val::Ordering(OrderingVal::Equal), Ty::Ordering),
        (Val::Unit, Ty::Unit),
        (Val::EnumVal { ty: signed_ok.clone(), variant: 1 }, Ty::Enum(signed_ok.clone())),
        (ov_pair.clone(), Ty::OverflowPair(i32_ity)),
    ]);
    for (val, expected_ty) in &v1_cases {
        assert_eq!(val_ty(val).as_ref(), Some(expected_ty), "{val:?}");
        assert!(check_val(val, expected_ty, false) && check_val(val, expected_ty, true));
    }
    assert!(check_val(&ov_pair, &ov_tuple_ty, false) && check_val(&ov_pair, &ov_tuple_ty, true));

    let bad_v1 = [
        Val::Scalar(raw_bad),
        Val::EnumVal { ty: signed_ok.clone(), variant: 2 },
        Val::EnumVal { ty: signed_bad, variant: 0 },
        Val::Tuple(vec![Val::u8(1)]),
        Val::Tuple(vec![Val::u8(1), Val::u8(2)]),
        Val::Ptr(ptr64),
        Val::slice_ptr(ptr64, 2),
        Val::range_to(4),
        Val::range_from(1),
        Val::OptionVal(None),
        Val::Bytes(vec![AllocByte::Uninit]),
    ];
    for val in &bad_v1 {
        assert_eq!(val_ty(val), None, "expected None for {val:?}");
    }

    // Profile v2 accept and reject edges for composite and pointer values.
    let usize_ty = int_ty(IntWidth::Isize, false);
    let ref_u8 = ref_ty(Mutability::Shared, u8_ty.clone());
    let ref_str = ref_ty(Mutability::Shared, Ty::Str);
    let mut_str = ref_ty(Mutability::Mut, Ty::Str);
    let raw_slice = ptr_ty(Mutability::Mut, slice_ty(u8_ty.clone()));
    let opt_u8 = opt_ty(u8_ty.clone());
    let tup_u8_unit = tup_ty(vec![u8_ty.clone(), Ty::Unit]);
    let v2_checks = [
        (Val::Ptr(ptr64), ref_u8.clone(), true),
        (Val::Ptr(ptr32), ref_u8.clone(), false),
        (Val::Ptr(ptr64), ref_str.clone(), false),
        (Val::slice_ptr(ptr64, 3), ref_str.clone(), true),
        (Val::slice_ptr(ptr32, 3), ref_str, false),
        (Val::slice_ptr(ptr64, 3), mut_str, false),
        (Val::slice_ptr(ptr64, 3), raw_slice, true),
        (Val::slice_ptr(ptr64, 3), ref_u8.clone(), false),
        (Val::range_to(5), Ty::RangeTo { elem: Box::new(usize_ty.clone()) }, true),
        (Val::range_to(5), Ty::RangeTo { elem: Box::new(u8_ty.clone()) }, false),
        (Val::range_from(2), Ty::RangeFrom { elem: Box::new(usize_ty) }, true),
        (Val::range_from(2), Ty::RangeFrom { elem: Box::new(u8_ty.clone()) }, false),
        (Val::Tuple(vec![Val::u8(1), Val::Unit]), tup_u8_unit.clone(), true),
        (Val::Tuple(vec![Val::u8(1)]), tup_u8_unit.clone(), false),
        (Val::Tuple(vec![Val::Bool(true), Val::Unit]), tup_u8_unit, false),
        (Val::Tuple(vec![Val::Bool(true), Val::Bool(false)]), Ty::OverflowPair(i32_ity), false),
        (Val::OptionVal(None), opt_u8.clone(), true),
        (Val::OptionVal(Some(Box::new(Val::u8(9)))), opt_u8.clone(), true),
        (Val::OptionVal(Some(Box::new(Val::Bool(false)))), opt_u8, false),
        (Val::i8(1), u8_ty.clone(), false),
        (Val::u16(1), u8_ty.clone(), false),
        (Val::EnumVal { ty: zst_enum(vec![0]), variant: 0 }, Ty::Enum(signed_ok), false),
        (Val::Bytes(vec![]), Ty::Unit, false),
    ];
    for (val, ty, expected) in v2_checks {
        assert_eq!(check_val(&val, &ty, true), expected, "{val:?} vs {ty:?}");
    }

    assert!(check_args_match(&[], &[], false));
    assert!(check_args_match(
        &[Val::u8(1), Val::Ptr(ptr64)],
        &[u8_ty.clone(), ref_u8.clone()],
        true
    ));
    assert!(!check_args_match(&[Val::u8(1)], &[u8_ty.clone(), ref_u8], true));
    assert!(!check_args_match(&[Val::u8(1), Val::Unit], &[u8_ty, Ty::Bool], true));
}

#[test]
fn fault_detail_ub_class_witness_and_is_undefined_edges() {
    assert_eq!(FaultKind::Undefined.to_string(), "undefined");
    assert_eq!(FaultKind::Unsupported.to_string(), "unsupported");
    assert_eq!(WitnessClass::ReplayableMiriUb.to_string(), "replayable_miri_ub");
    assert_eq!(WitnessClass::ModelOnlyUnreplayed.to_string(), "model_only_unreplayed");

    type Ub = UbClass;
    let expected_witness = |class: Ub| -> WitnessClass {
        match class {
            Ub::DivByZero
            | Ub::SignedDivOverflow
            | Ub::UncheckedArithOverflow
            | Ub::UncheckedShiftOverflow
            | Ub::UnreachableExecuted
            | Ub::DeadLocalAccess
            | Ub::UninitLocalRead
            | Ub::UninitMemoryRead
            | Ub::InvalidMemoryValue
            | Ub::NullOrNoProvPtrAccess
            | Ub::DanglingOrUnknownAllocAccess
            | Ub::OutOfBoundsMemoryAccess
            | Ub::MisalignedMemoryAccess
            | Ub::WriteToReadOnlyMemory
            | Ub::PtrOffsetOverflowOrOob
            | Ub::SliceGetUncheckedOutOfBounds
            | Ub::OverlappingMemoryCopy
            | Ub::InvalidReferenceProduced
            | Ub::StackRefEscaped
            | Ub::OverlappingMutRefsReturned
            | Ub::InactiveOptionPayloadRead => WitnessClass::ReplayableMiriUb,
            Ub::ZeroOffsetDeadOrOobPtr
            | Ub::ZstNullRawPtrDeref
            | Ub::ZstProvenanceDeadOrOob
            | Ub::RefPointeeUninitOrInvalid
            | Ub::MoveDeinitLocalRead
            | Ub::CheckPtrAssertOnly
            | Ub::ZstStackRefEscape
            | Ub::SymbolicAllocAlignment
            | Ub::DivergingCallReturned
            | Ub::ConservativeOverlappingAssignCopy
            | Ub::ZstOptionNonePayloadRead
            | Ub::EntryInvalidRefArg
            | Ub::SyntheticInvalidConstOrSwitch => WitnessClass::ModelOnlyUnreplayed,
        }
    };
    let all_classes = [
        Ub::DivByZero,
        Ub::SignedDivOverflow,
        Ub::UncheckedArithOverflow,
        Ub::UncheckedShiftOverflow,
        Ub::UnreachableExecuted,
        Ub::DeadLocalAccess,
        Ub::UninitLocalRead,
        Ub::UninitMemoryRead,
        Ub::InvalidMemoryValue,
        Ub::NullOrNoProvPtrAccess,
        Ub::DanglingOrUnknownAllocAccess,
        Ub::OutOfBoundsMemoryAccess,
        Ub::MisalignedMemoryAccess,
        Ub::WriteToReadOnlyMemory,
        Ub::PtrOffsetOverflowOrOob,
        Ub::SliceGetUncheckedOutOfBounds,
        Ub::OverlappingMemoryCopy,
        Ub::InvalidReferenceProduced,
        Ub::StackRefEscaped,
        Ub::OverlappingMutRefsReturned,
        Ub::InactiveOptionPayloadRead,
        Ub::ZeroOffsetDeadOrOobPtr,
        Ub::ZstNullRawPtrDeref,
        Ub::ZstProvenanceDeadOrOob,
        Ub::RefPointeeUninitOrInvalid,
        Ub::MoveDeinitLocalRead,
        Ub::CheckPtrAssertOnly,
        Ub::ZstStackRefEscape,
        Ub::SymbolicAllocAlignment,
        Ub::DivergingCallReturned,
        Ub::ConservativeOverlappingAssignCopy,
        Ub::ZstOptionNonePayloadRead,
        Ub::EntryInvalidRefArg,
        Ub::SyntheticInvalidConstOrSwitch,
    ];
    for class in all_classes {
        let want = expected_witness(class);
        let detail = FaultDetail::undefined_classified(class, "boom");
        assert_eq!(class.witness_class(), want, "{class:?}");
        assert_eq!(detail.witness_class(), Some(want), "{class:?}");
        assert_eq!(class.model_only_note(), detail.model_only_note(), "{class:?}");
        assert_eq!(
            class.model_only_note().is_some_and(|n| !n.is_empty()),
            want == WitnessClass::ModelOnlyUnreplayed,
            "{class:?}"
        );
        assert!(is_undefined_fault(&Outcome::Fault(detail)));
    }

    let unclass = FaultDetail::undefined("generic ub");
    assert_eq!(unclass.to_string(), "undefined: generic ub");
    assert_eq!(unclass.witness_class(), Some(WitnessClass::ModelOnlyUnreplayed));
    assert!(unclass.model_only_note().unwrap().contains("fail-closed"));
    assert!(is_undefined_fault(&Outcome::Fault(unclass)));

    let unsup = FaultDetail::unsupported("not modeled");
    assert_eq!(unsup.to_string(), "unsupported: not modeled");
    assert_eq!((unsup.witness_class(), unsup.model_only_note()), (None, None));
    assert!(!is_undefined_fault(&Outcome::Fault(unsup)));
    assert!(!is_undefined_fault(&Outcome::OutOfFuel));
    assert!(!is_undefined_fault(&Outcome::Aborted { caller_mem: CallerMemory::default() }));
    let ret = TerminalOut::Returned { ret: Val::Unit, caller_mem: CallerMemory::default() };
    assert!(!is_undefined_fault(&Outcome::Returned(ret)));
}

#[test]
fn eval_const_lit_all_variants_and_rejections() {
    let eval_sc = |ty: &Ty, bits: u128| eval_const_lit(ty, &ConstLit::Scalar { bits });
    let sc_ub = UbClass::SyntheticInvalidConstOrSwitch;
    let synth_ub = |msg: &str| Err(FaultDetail::undefined_classified(sc_ub, msg));
    let unsup = |msg: &str| Err(FaultDetail::unsupported(msg));
    let i8_ty = int_ty(IntWidth::I8, true);
    let u8_ty = int_ty(IntWidth::I8, false);

    assert_eq!(eval_sc(&i8_ty, 0x80), Ok(Val::i8(i8::MIN)));
    assert_eq!(eval_sc(&i8_ty, 0x7f), Ok(Val::i8(i8::MAX)));
    assert_eq!(eval_sc(&u8_ty, 0xff), Ok(Val::u8(u8::MAX)));
    assert_eq!(eval_sc(&int_ty(IntWidth::I128, true), i128::MIN as u128), Ok(Val::i128(i128::MIN)));
    assert_eq!(eval_sc(&int_ty(IntWidth::I128, false), u128::MAX), Ok(Val::u128(u128::MAX)));
    assert_eq!(eval_sc(&u8_ty, 0x100), unsup("scalar constant exceeds declared width"));

    assert_eq!(eval_sc(&Ty::Bool, 0), Ok(Val::Bool(false)));
    assert_eq!(eval_sc(&Ty::Bool, 1), Ok(Val::Bool(true)));
    assert_eq!(eval_sc(&Ty::Bool, 2), synth_ub("invalid boolean bit pattern"));
    assert_eq!(eval_sc(&Ty::Bool, 0x100), unsup("bool constant exceeds 8-bit scalar"));

    assert_eq!(eval_const_lit(&Ty::Unit, &ConstLit::ZeroSized), Ok(Val::Unit));
    assert_eq!(eval_sc(&Ty::Char, 0x10_FFFF), Ok(Val::Char('\u{10FFFF}')));
    assert_eq!(eval_sc(&Ty::Char, 0xD7FF), Ok(Val::Char('\u{D7FF}')));
    for bad in [0xD800u128, 0xDFFF, 0x11_0000] {
        assert_eq!(eval_sc(&Ty::Char, bad), synth_ub("surrogate or out-of-range char scalar"));
    }
    assert_eq!(eval_sc(&Ty::Char, 0x1_0000_0000), unsup("char constant exceeds 32 bits"));

    assert_eq!(eval_sc(&Ty::Ordering, 255), Ok(Val::Ordering(OrderingVal::Less)));
    assert_eq!(eval_sc(&Ty::Ordering, 0), Ok(Val::Ordering(OrderingVal::Equal)));
    assert_eq!(eval_sc(&Ty::Ordering, 1), Ok(Val::Ordering(OrderingVal::Greater)));
    assert_eq!(eval_sc(&Ty::Ordering, 2), synth_ub("invalid Ordering discriminant tag"));
    assert_eq!(eval_sc(&Ty::Ordering, 256), unsup("Ordering constant exceeds 8 bits"));

    let zst_ok = zst_enum(vec![0]);
    let z_ty = Ty::Enum(zst_ok.clone());
    let z_bad_ty = Ty::Enum(zst_enum(vec![0, 1]));
    let s_enum = scalar_enum(
        IntTy { width: IntWidth::I8, signed: true },
        IntWidth::I32,
        true,
        vec![0, 0xffff_ffff],
    );
    let s_ty = Ty::Enum(s_enum.clone());
    assert_eq!(
        eval_const_lit(&z_ty, &ConstLit::ZeroSized),
        Ok(Val::EnumVal { ty: zst_ok, variant: 0 })
    );
    assert_eq!(
        eval_const_lit(&z_bad_ty, &ConstLit::ZeroSized),
        unsup("ZeroSized constant on non-ZST or unadmitted enum")
    );
    assert_eq!(eval_sc(&z_ty, 0), unsup("scalar constant for zero-sized enum"));
    assert_eq!(eval_sc(&s_ty, 0xff), Ok(Val::EnumVal { ty: s_enum, variant: 1 }));
    assert_eq!(eval_sc(&s_ty, 0x100), unsup("unadmitted enum or constant exceeding tag width"));
    assert_eq!(eval_sc(&s_ty, 3), synth_ub("invalid fieldless enum tag"));

    let ro_bytes =
        ConstLit::RodataBytes { bytes: vec![RodataByte::Init { byte: 0x41 }, RodataByte::Uninit] };
    let ro_ref = ConstLit::RodataRef {
        bytes: vec![RodataByte::Init { byte: 0 }, RodataByte::Uninit],
        align_log2: 0,
        offset_bytes: 0,
        slice_len: Some(2),
    };
    let bad_combo = unsup("unsupported constant type/literal combination");
    for (ty, lit) in
        [(&Ty::Unit, &ro_bytes), (&Ty::Unit, &ro_ref), (&Ty::Never, &ConstLit::ZeroSized)]
    {
        assert_eq!(eval_const_lit(ty, lit), bad_combo);
    }
}
