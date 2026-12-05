// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Unit edge-case tests for `anneal_mir_eval::memory`: `encode_val`,
//! `decode_val`, indirect load/store/deinit layout errors, `ref_valid_in_mem`,
//! `refs_valid_in_mem`, and `refs_valid_in_mem_list`.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    AllocByte, Allocation, EnumTagRepr, EnumTy, FaultDetail, FaultKind, IntTy, IntWidth, MemPlace,
    MemoryState, Mutability, OrderingVal, PtrVal, ScalarVal, TargetEndian, Ty, UbClass, Val,
    decode_val, deinit_indirect, encode_val, load_indirect, ref_valid_in_mem, refs_valid_in_mem,
    refs_valid_in_mem_list, store_indirect,
};

const U8_INT: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U32_INT: IntTy = IntTy { width: IntWidth::I32, signed: false };
const U8_TY: Ty = Ty::Int(U8_INT);
const U32_TY: Ty = Ty::Int(U32_INT);
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const LE: TargetEndian = TargetEndian::Little;
const BE: TargetEndian = TargetEndian::Big;

fn ref_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}

fn ptr_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}

fn init_bytes(raw: &[u8], prov: Option<u64>) -> Vec<AllocByte> {
    raw.iter().copied().map(|byte| AllocByte::Init { byte, prov }).collect()
}

fn make_alloc(
    id: u64,
    align_log2: u32,
    mutability: Mutability,
    bytes: Vec<AllocByte>,
    live: bool,
) -> Allocation {
    Allocation { alloc_id: id, align_log2, mutability, bytes, live }
}

fn scalar_enum(id: u32, discriminants: Vec<u128>) -> EnumTy {
    EnumTy {
        id,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::Scalar(U8_INT),
        discriminants,
    }
}

fn assert_fault<T: std::fmt::Debug>(
    res: Result<T, FaultDetail>,
    kind: FaultKind,
    ub_class: Option<UbClass>,
    needle: &str,
) {
    let err = res.expect_err("expected fault");
    assert_eq!(err.kind, kind);
    assert_eq!(err.ub_class, ub_class);
    assert!(err.reason.contains(needle), "unexpected reason: {}", err.reason);
}

fn assert_unsup<T: std::fmt::Debug>(res: Result<T, FaultDetail>, needle: &str) {
    assert_fault(res, FaultKind::Unsupported, None, needle);
}

fn assert_ub<T: std::fmt::Debug>(res: Result<T, FaultDetail>, ub_class: UbClass, needle: &str) {
    assert_fault(res, FaultKind::Undefined, Some(ub_class), needle);
}

#[test]
fn encode_val_covers_roundtrips_padding_and_error_guards() {
    // `!check_val` rejects type mismatches, unsized thin ptrs, and OOB enum.
    let mismatch = "does not match declared storage type";
    assert_unsup(encode_val(LE, &U8_TY, &Val::Bool(true), true), mismatch);
    let thin = Val::Ptr(PtrVal { alloc_id: Some(3), offset_bytes: 4, width: IntWidth::Isize });
    assert_unsup(encode_val(LE, &ref_ty(Mutability::Shared, Ty::Str), &thin, true), mismatch);

    // Thin and wide slice/`&str` pointers preserve offset, len, and prov.
    let mut_ptr_u8 = ptr_ty(Mutability::Mut, U8_TY);
    let thin_bytes = encode_val(LE, &mut_ptr_u8, &thin, true).unwrap();
    assert_eq!(thin_bytes.len(), 8);
    assert_eq!(decode_val(LE, &mut_ptr_u8, &thin_bytes, true).unwrap(), Some(thin));

    let wide = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(7), offset_bytes: 2, width: IntWidth::Isize },
        len: 5,
    };
    let slice_ptr = ptr_ty(Mutability::Mut, Ty::Slice { elem: Box::new(U8_TY) });
    for wide_ty in [ref_ty(Mutability::Shared, Ty::Str), slice_ptr] {
        let wide_bytes = encode_val(BE, &wide_ty, &wide, true).unwrap();
        assert_eq!(wide_bytes.len(), 16);
        assert_eq!(decode_val(BE, &wide_ty, &wide_bytes, true).unwrap(), Some(wide.clone()));
    }

    // `RangeTo`/`RangeFrom` encode in both endians; non-`usize` fails closed.
    let rt_ty = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let rf_ty = Ty::RangeFrom { elem: Box::new(USIZE_TY) };
    for endian in [LE, BE] {
        let rt_bytes = encode_val(endian, &rt_ty, &Val::RangeTo(0x1234), true).unwrap();
        let rf_bytes = encode_val(endian, &rf_ty, &Val::RangeFrom(0xabcd), true).unwrap();
        assert_eq!(rt_bytes.len(), 8);
        assert_eq!(
            decode_val(endian, &rt_ty, &rt_bytes, true).unwrap(),
            Some(Val::RangeTo(0x1234))
        );
        let dec_rf = decode_val(endian, &rf_ty, &rf_bytes, true).unwrap();
        assert_eq!(dec_rf, Some(Val::RangeFrom(0xabcd)));
    }
    assert_unsup(
        encode_val(LE, &Ty::RangeTo { elem: Box::new(U8_TY) }, &Val::RangeTo(1), true),
        mismatch,
    );

    // `OverflowPair(u32)` encodes 4 int bytes + 1 bool + 3 `Uninit` pad bytes.
    let pair_u32 = Ty::OverflowPair(U32_INT);
    let pair_val = Val::overflow_pair(ScalarVal::new(IntWidth::I32, false, 0x0102_0304), true);
    let pair_bytes = encode_val(LE, &pair_u32, &pair_val, false).unwrap();
    let tail = [
        AllocByte::Init { byte: 1, prov: None },
        AllocByte::Uninit,
        AllocByte::Uninit,
        AllocByte::Uninit,
    ];
    assert_eq!(pair_bytes.len(), 8);
    assert_eq!(pair_bytes[..4], init_bytes(&[4, 3, 2, 1], None)[..]);
    assert_eq!(pair_bytes[4..8], tail);
    assert_eq!(decode_val(LE, &pair_u32, &pair_bytes, false).unwrap(), Some(pair_val));

    // `Ordering`, `Unit`, `Enum` (ZST, scalar, and OOB variant).
    let ord_gt = Val::Ordering(OrderingVal::Greater);
    assert_eq!(encode_val(LE, &Ty::Ordering, &ord_gt, false).unwrap(), init_bytes(&[1], None));
    let ord_lt = Val::Ordering(OrderingVal::Less);
    assert_eq!(encode_val(LE, &Ty::Ordering, &ord_lt, false).unwrap(), init_bytes(&[0xff], None));
    assert!(encode_val(LE, &Ty::Unit, &Val::Unit, false).unwrap().is_empty());

    let zst_ety = EnumTy {
        id: 1,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::ZeroSized,
        discriminants: vec![0],
    };
    let zst_enum = Ty::Enum(zst_ety.clone());
    let zst_bytes = encode_val(LE, &zst_enum, &Val::EnumVal { ty: zst_ety, variant: 0 }, false);
    assert!(zst_bytes.unwrap().is_empty());

    let sc_ety = scalar_enum(2, vec![7, 9]);
    let sc_ty = Ty::Enum(sc_ety.clone());
    assert_eq!(
        encode_val(LE, &sc_ty, &Val::EnumVal { ty: sc_ety.clone(), variant: 1 }, false).unwrap(),
        init_bytes(&[9], None)
    );
    assert_unsup(
        encode_val(LE, &sc_ty, &Val::EnumVal { ty: sc_ety, variant: 5 }, false),
        "does not match declared storage type",
    );
}

#[test]
fn decode_val_and_indirect_layout_errors() {
    // Wide `&mut str` and bad lengths fail `decode_val`; uninit returns `None`.
    assert_unsup(
        decode_val(LE, &ref_ty(Mutability::Mut, Ty::Str), &init_bytes(&[0; 16], None), true),
        "unsupported unsized pointer pointee",
    );
    let mut_slice_u8 = ref_ty(Mutability::Mut, Ty::Slice { elem: Box::new(U8_TY) });
    assert_unsup(
        decode_val(LE, &mut_slice_u8, &init_bytes(&[0; 15], None), true),
        "wide slice pointer byte length mismatch",
    );
    let mut half_uninit = init_bytes(&[0; 16], None);
    half_uninit[15] = AllocByte::Uninit;
    assert_eq!(decode_val(LE, &mut_slice_u8, &half_uninit, true).unwrap(), None);

    let thin_ptr = ptr_ty(Mutability::Shared, U8_TY);
    assert_unsup(
        decode_val(LE, &thin_ptr, &init_bytes(&[0; 7], None), true),
        "thin pointer byte length mismatch",
    );
    assert_eq!(decode_val(LE, &thin_ptr, &[AllocByte::Uninit; 8], true).unwrap(), None);

    // `RangeTo`, `RangeFrom`, `Never`, `OverflowPair`, `Unit`, `Tuple`, `Enum`.
    let rt_ty = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let rf_ty = Ty::RangeFrom { elem: Box::new(USIZE_TY) };
    assert_unsup(
        decode_val(LE, &rt_ty, &init_bytes(&[0; 7], None), true),
        "RangeTo byte length mismatch",
    );
    assert_unsup(
        decode_val(LE, &rf_ty, &init_bytes(&[0; 7], None), true),
        "RangeFrom byte length mismatch",
    );
    assert_eq!(decode_val(LE, &rt_ty, &[AllocByte::Uninit; 8], true).unwrap(), None);
    assert_eq!(decode_val(LE, &Ty::Never, &[], false).unwrap(), None);

    let pair_u8 = Ty::OverflowPair(U8_INT);
    assert_unsup(
        decode_val(LE, &pair_u8, &init_bytes(&[0; 3], None), false),
        "overflow pair byte length mismatch",
    );
    let uninit_int = [AllocByte::Uninit, AllocByte::Init { byte: 0, prov: None }];
    let uninit_bool = [AllocByte::Init { byte: 5, prov: None }, AllocByte::Uninit];
    assert_eq!(decode_val(LE, &pair_u8, &uninit_int, false).unwrap(), None);
    assert_eq!(decode_val(LE, &pair_u8, &uninit_bool, false).unwrap(), None);
    assert_ub(
        decode_val(LE, &pair_u8, &init_bytes(&[5, 2], None), false),
        UbClass::InvalidMemoryValue,
        "invalid boolean bit pattern",
    );

    assert_eq!(decode_val(LE, &Ty::Unit, &[], false).unwrap(), Some(Val::Unit));
    assert_unsup(
        decode_val(LE, &Ty::Tuple { fields: vec![U8_TY] }, &init_bytes(&[1], None), false),
        "type has no layout",
    );
    assert_unsup(
        decode_val(LE, &U32_TY, &init_bytes(&[1, 2], None), false),
        "byte length differs from type layout",
    );
    let enum_ty = Ty::Enum(scalar_enum(3, vec![1, 4]));
    assert_ub(
        decode_val(LE, &enum_ty, &init_bytes(&[99], None), false),
        UbClass::InvalidMemoryValue,
        "invalid fieldless enum tag",
    );

    // `load`/`store`/`deinit_indirect` refuse types with no layout.
    let mem = &mut MemoryState::empty();
    let place = MemPlace { alloc_id: 1, offset: 0 };
    let no_layouts =
        [Ty::Str, Ty::Slice { elem: Box::new(U8_TY) }, Ty::RangeTo { elem: Box::new(U8_TY) }];
    for no_lay in no_layouts {
        assert_unsup(load_indirect(mem, LE, &no_lay, place, true), "cannot load indirect");
        assert_unsup(
            store_indirect(mem, LE, &no_lay, place, &Val::Unit, true),
            "cannot store indirect",
        );
        assert_unsup(deinit_indirect(mem, &no_lay, place, true), "cannot deinitialize indirect");
    }
}

#[test]
fn ref_valid_in_mem_matrix_covers_all_alloc_and_pointee_guards() {
    let dangling =
        |off| Val::Ptr(PtrVal { alloc_id: None, offset_bytes: off, width: IntWidth::Isize });
    let ptr_to = |aid, off| {
        Val::Ptr(PtrVal { alloc_id: Some(aid), offset_bytes: off, width: IntWidth::Isize })
    };
    let sl_val = |aid, len| Val::SlicePtr {
        ptr: PtrVal { alloc_id: aid, offset_bytes: 0, width: IntWidth::Isize },
        len,
    };
    let mem = MemoryState {
        next_alloc_id: 100,
        allocations: vec![
            make_alloc(1, 0, Mutability::Shared, init_bytes(&[1, 2, 3, 4], None), true),
            make_alloc(2, 2, Mutability::Mut, init_bytes(&[1, 2, 3, 4], None), false),
            make_alloc(3, 2, Mutability::Mut, init_bytes(&[1, 2, 3, 4, 5, 6, 7, 8], None), true),
            make_alloc(4, 0, Mutability::Mut, vec![AllocByte::Uninit], true),
            make_alloc(5, 0, Mutability::Shared, init_bytes(&[2], None), true),
        ],
    };
    let check_ref = |m, pt: &Ty, val: &Val| ref_valid_in_mem(&mem, LE, m, pt, val);
    let check_sh = |pt: &Ty, val: &Val| check_ref(Mutability::Shared, pt, val);

    // Unsupported `&str` and slice variants inside `ref_valid_in_mem`.
    assert_unsup(check_ref(Mutability::Mut, &Ty::Str, &sl_val(Some(1), 1)), "Profile v2");
    assert_unsup(check_sh(&Ty::Str, &Val::Unit), "SlicePtr runtime value");
    let bool_sl = Ty::Slice { elem: Box::new(Ty::Bool) };
    assert_unsup(check_sh(&bool_sl, &sl_val(Some(1), 1)), "integer slice references");
    let u8_sl = Ty::Slice { elem: Box::new(U8_TY) };
    assert_unsup(check_sh(&u8_sl, &ptr_to(1, 0)), "slice reference requires a SlicePtr");

    // Non-`Ptr` value and no-layout pointee (`Ty::Tuple`).
    assert_unsup(check_sh(&Ty::Tuple { fields: vec![U8_TY] }, &ptr_to(1, 0)), "Profile v2 layout");
    assert_unsup(check_sh(&U8_TY, &Val::Bool(true)), "pointer runtime value");

    // `alloc_id == None`: null ZST, dangling non-ZST, valid ZST, `&!`.
    let invalid_ref = UbClass::InvalidReferenceProduced;
    let uninit_ref = UbClass::RefPointeeUninitOrInvalid;
    let zst_oob = UbClass::ZstProvenanceDeadOrOob;
    assert_ub(check_sh(&Ty::Unit, &dangling(0)), invalid_ref, "null or non-ZST");
    assert_ub(check_sh(&U8_TY, &dangling(4)), invalid_ref, "null or non-ZST");
    assert!(check_ref(Mutability::Mut, &Ty::Unit, &dangling(1)).is_ok());
    assert_ub(check_sh(&Ty::Never, &dangling(1)), uninit_ref, "uninhabited or invalid ZST");

    // Unknown, dead, and OOB allocations distinguish ZST vs non-ZST `UbClass`.
    assert_ub(check_sh(&Ty::Unit, &ptr_to(99, 0)), zst_oob, "unknown allocation");
    assert_ub(check_sh(&U8_TY, &ptr_to(99, 0)), invalid_ref, "unknown allocation");
    assert_ub(check_sh(&Ty::Unit, &ptr_to(2, 0)), zst_oob, "dangling or out of bounds");
    assert_ub(check_sh(&U8_TY, &ptr_to(2, 0)), invalid_ref, "dangling or out of bounds");
    assert_ub(check_sh(&U8_TY, &ptr_to(1, 5)), invalid_ref, "dangling or out of bounds");

    // Alignment splits `SymbolicAllocAlignment` vs `InvalidReferenceProduced`.
    assert_ub(check_sh(&U32_TY, &ptr_to(1, 0)), UbClass::SymbolicAllocAlignment, "misaligned");
    assert_ub(check_sh(&U32_TY, &ptr_to(3, 1)), invalid_ref, "misaligned");

    // `&mut` to `Shared` rejects non-ZST while allowing ZST.
    assert_ub(check_ref(Mutability::Mut, &U8_TY, &ptr_to(1, 0)), invalid_ref, "immutable alloc");
    assert!(check_ref(Mutability::Mut, &Ty::Unit, &ptr_to(1, 0)).is_ok());

    // Uninit and invalid pointee bytes classify as `RefPointeeUninitOrInvalid`.
    assert_ub(check_sh(&U8_TY, &ptr_to(4, 0)), uninit_ref, "uninitialized or uninhabited");
    assert_ub(check_sh(&Ty::Bool, &ptr_to(5, 0)), uninit_ref, "invalid boolean bit pattern");
}

#[test]
fn refs_valid_in_mem_and_list_check_nesting_and_conversion() {
    let mem = MemoryState {
        next_alloc_id: 10,
        allocations: vec![make_alloc(1, 0, Mutability::Shared, init_bytes(&[1], None), true)],
    };
    let ok_ref = Val::Ptr(PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize });
    let bad_ref = Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize });
    let bad_sl = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
        len: 1,
    };

    // `refs_valid_in_mem` turns `Unsupported` into `FaultKind::Undefined`.
    assert_fault(
        refs_valid_in_mem(&mem, LE, &ref_ty(Mutability::Mut, Ty::Str), &bad_sl),
        FaultKind::Undefined,
        None,
        "unsupported in Profile v2",
    );

    // `Option(None/Some)`, `Tuple`, and non-reference passthrough.
    let opt_ty = Ty::Option { elem: Box::new(ref_ty(Mutability::Shared, U8_TY)) };
    assert!(refs_valid_in_mem(&mem, LE, &opt_ty, &Val::OptionVal(None)).is_ok());
    assert!(
        refs_valid_in_mem(&mem, LE, &opt_ty, &Val::OptionVal(Some(Box::new(ok_ref.clone()))))
            .is_ok()
    );
    assert_ub(
        refs_valid_in_mem(&mem, LE, &opt_ty, &Val::OptionVal(Some(Box::new(bad_ref.clone())))),
        UbClass::InvalidReferenceProduced,
        "null or non-ZST",
    );

    let tup_ty = Ty::Tuple {
        fields: vec![ref_ty(Mutability::Shared, U8_TY), ref_ty(Mutability::Shared, Ty::Bool)],
    };
    let tup_val = Val::Tuple(vec![ok_ref, bad_ref.clone()]);
    assert_ub(
        refs_valid_in_mem(&mem, LE, &tup_ty, &tup_val),
        UbClass::InvalidReferenceProduced,
        "null or non-ZST",
    );
    assert!(
        refs_valid_in_mem(&mem, LE, &U8_TY, &Val::Scalar(ScalarVal::new(IntWidth::I8, false, 7)))
            .is_ok()
    );

    // `refs_valid_in_mem_list` enforces arity and inspects every argument.
    assert_fault(
        refs_valid_in_mem_list(&mem, LE, &[U8_TY, U8_TY], &[Val::Unit]),
        FaultKind::Undefined,
        None,
        "arity mismatch",
    );
    assert_ub(
        refs_valid_in_mem_list(
            &mem,
            LE,
            &[U8_TY, ref_ty(Mutability::Shared, U8_TY)],
            &[Val::Scalar(ScalarVal::new(IntWidth::I8, false, 1)), bad_ref],
        ),
        UbClass::InvalidReferenceProduced,
        "null or non-ZST",
    );
}
