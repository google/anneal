// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::BTreeSet;

use super::body::*;
use super::rvalues::*;
use super::serialize::*;
use super::terminators::*;
use super::types::*;

/// `AdtEnumTy::try_new` mirrors `Trusted.MirSemantics.adtEnumHeadWfV2`
/// and `adtVariantsWfV2`.
#[test]
fn adt_enum_try_new_mirrors_lean_well_formedness() {
    let u16_ty = IntTy { width: IntWidth::I16, signed: false };
    let isize_ty = IntTy { width: IntWidth::Isize, signed: true };
    let u32_field = |off: usize| {
        Ty::Struct(
            StructTy::try_new(9, 8, 2, vec![off], vec![Ty::Int(IntTy {
                width: IntWidth::I32,
                signed: false,
            })])
            .unwrap(),
        )
    };
    let unit_variant = || Ty::Struct(StructTy::try_new(8, 8, 2, vec![], vec![]).unwrap());
    // `enum { A(u32), B }` with a direct `u16` tag at 0.
    let direct = |variants: Vec<Ty>, discrs: Vec<u128>, tag_offset: usize| {
        AdtEnumTy::try_new(
            1,
            true,
            8,
            2,
            isize_ty,
            discrs,
            tag_offset,
            u16_ty,
            (0, 1),
            AdtTagEncoding::Direct,
            variants,
        )
    };
    assert!(direct(vec![u32_field(4), unit_variant()], vec![0, 1], 0).is_ok());
    // A tagged variant's field may not overlap the tag.
    assert!(direct(vec![u32_field(0), unit_variant()], vec![0, 1], 0).is_err());
    // The tag must lie inside the enum.
    assert!(direct(vec![u32_field(0), unit_variant()], vec![0, 1], 7).is_err());
    // One discriminant per variant, pairwise distinct.
    assert!(direct(vec![u32_field(4), unit_variant()], vec![0], 0).is_err());
    assert!(direct(vec![u32_field(4), unit_variant()], vec![1, 1], 0).is_err());
    // A direct discriminant must survive truncation to the tag.
    assert!(direct(vec![u32_field(4), unit_variant()], vec![0, 1 << 16], 0).is_err());
    // Variants must be struct payloads with the enum's layout.
    assert!(direct(vec![Ty::Bool, unit_variant()], vec![0, 1], 0).is_err());
    let niche = |discrs: Vec<u128>, untagged: u32| {
        AdtEnumTy::try_new(
            2,
            false,
            8,
            2,
            isize_ty,
            discrs,
            0,
            u16_ty,
            (65535, 2),
            AdtTagEncoding::Niche { untagged, first: 0, last: 0, start: 65535 },
            vec![unit_variant(), u32_field(4)],
        )
    };
    assert!(niche(vec![0, 1], 1).is_ok());
    // Niche discriminants are the variant indices.
    assert!(niche(vec![0, 7], 1).is_err());
    // The untagged variant must exist.
    assert!(niche(vec![0, 1], 2).is_err());
}

#[test]
fn vec_layout_check_accepts_only_the_model_word_order() {
    assert!(check_vec_layout(24, 3, 0, 8, 16, [8; 3]).is_ok());
    assert!(check_vec_layout(24, 3, 0, 8, 16, [8, 4, 8]).is_err());
    // The model's former `{ptr, cap, len}` order.
    assert!(check_vec_layout(24, 3, 8, 0, 16, [8; 3]).is_err());
    assert!(check_vec_layout(24, 3, 0, 16, 8, [8; 3]).is_err());
    assert!(check_vec_layout(32, 3, 0, 8, 16, [8; 3]).is_err());
    assert!(check_vec_layout(24, 2, 0, 8, 16, [8; 3]).is_err());
}

/// Mirrors of `recAdtHeadOkV2`, `adtVariantsV2`, and `recAdmitWalkV2` on
/// `enum T { Leaf(u8), Node(Box<T>) }`.
#[test]
fn recursive_payload_enum_mirrors_lean() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let defn = |layout_id: u32, back: u32| {
        Ty::AdtEnum(Box::new(
            AdtEnumTy::try_new(
                layout_id,
                true,
                16,
                3,
                IntTy { width: IntWidth::Isize, signed: true },
                vec![0, 1],
                0,
                IntTy { width: IntWidth::I8, signed: false },
                (0, 1),
                AdtTagEncoding::Direct,
                vec![
                    Ty::Struct(StructTy::try_new(51, 16, 3, vec![1], vec![u8_ty.clone()]).unwrap()),
                    Ty::Struct(
                        StructTy::try_new(
                            52,
                            16,
                            3,
                            vec![8],
                            vec![Ty::Box { pointee: Box::new(Ty::RecSelf { id: back }) }],
                        )
                        .unwrap(),
                    ),
                ],
            )
            .unwrap(),
        ))
    };
    let t = Ty::RecAdt { id: 5, defn: Box::new(defn(5, 5)) };
    assert!(t.rec_ty_wf(None));
    // The binder id must be the enum's layout id.
    assert!(!Ty::RecAdt { id: 6, defn: Box::new(defn(5, 6)) }.rec_ty_wf(None));
    // The variants are those of the unfolding: the back edge is closed.
    let aty = t.as_adt_enum().unwrap();
    let node = aty.variant(1).unwrap();
    assert_eq!(node.fields()[0], Ty::Box { pointee: Box::new(t.clone()) });
    assert!(defn(5, 5).as_adt_enum().is_some());
    assert!(u8_ty.as_adt_enum().is_none());
    assert!(check_rec_tys([&t]).is_ok());
    // A plain payload enum reusing the binder's id is incoherent.
    let plain = Ty::AdtEnum(Box::new(AdtEnumTy {
        layout: aty.layout().clone(),
        local: true,
        variants: vec![aty.variants()[0].clone(), aty.variants()[0].clone()],
    }));
    assert!(check_rec_tys([&t, &plain]).is_err());
}

#[test]
fn niche_option_handle_layout_check_enforces_tag_niche_and_payload_offset() {
    // Valid Box<T>/Box<[T]> (null niche at offset 0) and Vec<T>
    // (exact VEC_NONE_NICHE = u64::MAX).
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Box,
            8,
            0,
            1,
            (0, 0),
            0,
            Some(0),
        )
        .is_ok()
    );
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            0,
            1,
            (0, 0),
            VEC_NONE_NICHE,
            Some(0),
        )
        .is_ok()
    );
    // Any other high-bit value (such as 2^63) disagrees with
    // vecNoneNicheV2 = u64::MAX and must be rejected.
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            0,
            1,
            (0, 0),
            1u128 << 63,
            Some(0),
        )
        .is_err()
    );
    // Wrong untagged/niche variants.
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Box,
            8,
            0,
            0,
            (1, 1),
            0,
            Some(0),
        )
        .is_err()
    );
    // Wrong tag size or offset.
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            4,
            0,
            1,
            (0, 0),
            u64::MAX as u128,
            Some(0),
        )
        .is_err()
    );
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            8,
            1,
            (0, 0),
            u64::MAX as u128,
            Some(0),
        )
        .is_err()
    );
    // Wrong niche_start (non-zero for Box; <= isize::MAX for Vec).
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Box,
            8,
            0,
            1,
            (0, 0),
            1,
            Some(0),
        )
        .is_err()
    );
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            0,
            1,
            (0, 0),
            (1u128 << 63) - 1,
            Some(0),
        )
        .is_err()
    );
    // Wrong Some payload offset (must be 0 to match optionSomeOffsetV2).
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Box,
            8,
            0,
            1,
            (0, 0),
            0,
            Some(8),
        )
        .is_err()
    );
    assert!(
        check_niche_option_handle_layout(
            OptionHandleNicheKind::Vec,
            8,
            0,
            1,
            (0, 0),
            u64::MAX as u128,
            None,
        )
        .is_err()
    );
}

#[test]
fn validate_local_tys_rejects_mixed_refs_and_raw_ptrs() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let shared_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty.clone()),
    };
    let raw_ptr = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty.clone()),
    };
    assert!(validate_local_tys(&[Ty::Unit, shared_ref.clone()]).is_ok());
    assert!(validate_local_tys(&[Ty::Unit, raw_ptr.clone()]).is_ok());
    let mixed = validate_local_tys(&[Ty::Unit, shared_ref.clone(), raw_ptr.clone()]);
    assert!(mixed.unwrap_err().contains("body mixes reference and raw-pointer locals"));
    let nested_array_ref = Ty::Array {
        elem: Box::new(shared_ref.clone()),
        len: 2,
    };
    let nested_array_raw = Ty::Array {
        elem: Box::new(raw_ptr.clone()),
        len: 2,
    };
    assert!(nested_array_ref.has_ref_v2());
    assert!(!nested_array_ref.has_raw_ptr_v2());
    assert!(nested_array_raw.has_raw_ptr_v2());
    assert!(!nested_array_raw.has_ref_v2());
    let nested = validate_local_tys(&[
        Ty::Tuple {
            fields: vec![shared_ref.clone(), u8_ty.clone()],
        },
        raw_ptr.clone(),
    ]);
    assert!(nested.unwrap_err().contains("body mixes reference and raw-pointer locals"));
    let opt_raw = validate_local_tys(&[
        shared_ref.clone(),
        Ty::Option {
            elem: Box::new(raw_ptr.clone()),
        },
    ]);
    assert!(opt_raw.unwrap_err().contains("body mixes reference and raw-pointer locals"));
    let opt_ref = validate_local_tys(&[
        Ty::Option { elem: Box::new(shared_ref.clone()) },
        raw_ptr.clone(),
    ]);
    assert!(opt_ref.unwrap_err().contains("body mixes reference and raw-pointer locals"));
    assert!(Ty::Vec { elem: Box::new(shared_ref.clone()) }.has_ref_v2());
    assert!(Ty::Box { pointee: Box::new(shared_ref) }.has_ref_v2());
    assert!(Ty::Vec { elem: Box::new(raw_ptr.clone()) }.has_raw_ptr_v2());
    assert!(Ty::Box { pointee: Box::new(raw_ptr.clone()) }.has_raw_ptr_v2());
    assert!(!Ty::Box { pointee: Box::new(u8_ty.clone()) }.has_raw_ptr_v2());
    // A `Vec` of scalars counts as a reference, like a `Box`.
    let scalar_vec = Ty::Vec { elem: Box::new(u8_ty) };
    assert!(scalar_vec.has_ref_v2());
    let vec_raw = validate_local_tys(&[scalar_vec, raw_ptr]);
    assert!(vec_raw.unwrap_err().contains("body mixes reference and raw-pointer locals"));
}

#[test]
fn body_try_new_checks_box_as_ref_cast_mutability() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let box_u8 = Ty::Box {
        pointee: Box::new(u8_ty.clone()),
    };
    let shared_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty.clone()),
    };
    let mut_ref = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty),
    };
    assert!(
        Body::try_new(
            1,
            false,
            vec![shared_ref.clone(), box_u8.clone()],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Cast {
                        cast_kind: CastKind::BoxAsRef,
                        operand: Operand::Copy { local: 1 },
                        ty: shared_ref,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "box_as_ref_ok".into(),
        )
        .is_ok()
    );
    assert!(
        Body::try_new(
            1,
            false,
            vec![mut_ref.clone(), box_u8],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Cast {
                        cast_kind: CastKind::BoxAsRef,
                        operand: Operand::Copy { local: 1 },
                        ty: mut_ref,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "box_as_ref_mut_err".into(),
        )
        .is_err()
    );
}

#[test]
fn ptr_to_ptr_casts_admit_raw_sources_and_refuse_reference_and_const_to_mut() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let raw = |mutability, pointee: &Ty| Ty::RawPtr {
        mutability,
        pointee: Box::new(pointee.clone()),
    };
    let const_u8 = raw(Mutability::Shared, &u8_ty);
    let mut_u8 = raw(Mutability::Mut, &u8_ty);
    check_cast_types(CastKind::PtrToPtr, &mut_u8, &const_u8, &const_u8).unwrap();
    check_cast_types(CastKind::PtrToPtr, &mut_u8, &mut_u8, &mut_u8).unwrap();
    check_cast_types(CastKind::PtrToPtr, &const_u8, &const_u8, &const_u8).unwrap();
    let err = check_cast_types(CastKind::PtrToPtr, &const_u8, &mut_u8, &mut_u8).unwrap_err();
    assert!(err.contains("`*const T` to `*mut T`"), "{err}");
    let u8_slice = Ty::Slice {
        elem: Box::new(u8_ty.clone()),
    };
    let slice = |mutability| raw(mutability, &u8_slice);
    for (src, dst) in [
        (Mutability::Mut, Mutability::Shared),
        (Mutability::Mut, Mutability::Mut),
        (Mutability::Shared, Mutability::Shared),
    ] {
        check_cast_types(CastKind::PtrToPtr, &slice(src), &slice(dst), &slice(dst)).unwrap();
    }
    let err = check_cast_types(
        CastKind::PtrToPtr,
        &slice(Mutability::Shared),
        &slice(Mutability::Mut),
        &slice(Mutability::Mut),
    )
    .unwrap_err();
    assert!(err.contains("`*const T` to `*mut T`"), "{err}");
    // Wide-to-thin metadata drop (`*const/*mut [T]` -> sized thin ptr).
    check_cast_types(CastKind::PtrToPtr, &slice(Mutability::Shared), &const_u8, &const_u8)
        .unwrap();
    check_cast_types(CastKind::PtrToPtr, &slice(Mutability::Mut), &const_u8, &const_u8).unwrap();
    check_cast_types(CastKind::PtrToPtr, &slice(Mutability::Mut), &mut_u8, &mut_u8).unwrap();
    let err =
        check_cast_types(CastKind::PtrToPtr, &slice(Mutability::Shared), &mut_u8, &mut_u8)
            .unwrap_err();
    assert!(err.contains("`*const T` to `*mut T`"), "{err}");
    for mutability in [Mutability::Shared, Mutability::Mut] {
        let reference = Ty::Ref {
            mutability,
            pointee: Box::new(u8_ty.clone()),
        };
        let err =
            check_cast_types(CastKind::PtrToPtr, &reference, &const_u8, &const_u8).unwrap_err();
        assert!(err.contains("PtrToPtr cast from reference"), "{err}");
    }
}

#[test]
fn body_try_new_rejects_mismatched_use_and_discriminant_destination_types() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let unit_into_u8 = Body::try_new(
        0,
        false,
        vec![u8_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Constant {
                        ty: Ty::Unit,
                        lit: ConstLit::ZeroSized,
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::unit_into_u8".into(),
    )
    .unwrap_err();
    assert!(unit_into_u8.contains("disagrees with destination local"));

    let copy_mismatch = Body::try_new(
        1,
        false,
        vec![Ty::Unit, u8_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 1 },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::copy_mismatch".into(),
    )
    .unwrap_err();
    assert!(copy_mismatch.contains("disagrees with destination local"));

    assert!(
        Body::try_new(
            0,
            false,
            vec![Ty::Unit],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::Constant {
                            ty: Ty::Unit,
                            lit: ConstLit::ZeroSized,
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::unit_into_unit".into(),
        )
        .is_ok()
    );

    let ety = EnumTy::try_new(
        1,
        IntTy {
            width: IntWidth::Isize,
            signed: true,
        },
        EnumTagRepr::ZeroSized,
        vec![42],
    )
    .unwrap();
    let discr_mismatch = Body::try_new(
        1,
        false,
        vec![u8_ty, Ty::Enum(ety.clone())],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Discriminant {
                    place: Place {
                        local: 1,
                        projection: vec![],
                    },
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::discr_mismatch".into(),
    )
    .unwrap_err();
    assert!(discr_mismatch.contains("disagrees with enum discriminant"));

    assert!(
        Body::try_new(
            0,
            false,
            vec![Ty::Enum(ety.clone())],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::Constant {
                            ty: Ty::Enum(ety),
                            lit: ConstLit::ZeroSized,
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::zst_enum_ok".into(),
        )
        .is_ok()
    );
}

/// A fieldless enum variant aggregate mirrors
/// `Trusted.MirSemantics.evalFieldlessEnumAggregateV2`: no operands, the
/// enum as destination, and an in-range variant.
#[test]
fn body_try_new_checks_fieldless_enum_aggregates() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let ety = EnumTy::try_new(
        1,
        IntTy {
            width: IntWidth::I8,
            signed: false,
        },
        EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: false,
        }),
        vec![3, 7],
    )
    .unwrap();
    let body = |dst: Ty, variant_idx: usize, fields: Vec<Operand>| {
        Body::try_new(
            0,
            false,
            vec![dst],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::AggregateAdtEnum {
                        ty: Ty::Enum(ety.clone()),
                        variant_idx,
                        fields,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::make".into(),
        )
    };
    assert!(body(Ty::Enum(ety.clone()), 1, vec![]).is_ok());
    let dst = body(u8_ty.clone(), 1, vec![]).unwrap_err();
    assert!(dst.contains("disagrees with destination"), "{dst}");
    let range = body(Ty::Enum(ety.clone()), 2, vec![]).unwrap_err();
    assert!(range.contains("out of range"), "{range}");
    let field = Operand::Constant {
        ty: u8_ty,
        lit: ConstLit::Scalar { bits: 0 },
    };
    let fields = body(Ty::Enum(ety.clone()), 1, vec![field]).unwrap_err();
    assert!(fields.contains("has fields"), "{fields}");
}

#[test]
fn body_try_new_refuses_raw_borrow_mut_through_const_pointer() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let raw = |mutability| Ty::RawPtr {
        mutability,
        pointee: Box::new(u8_ty.clone()),
    };
    let body = |mutability: Mutability, dst: Ty| {
        Body::try_new(
            1,
            true,
            vec![dst, raw(Mutability::Shared)],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::AddressOf {
                        mutability,
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::raw_borrow_through_const".into(),
        )
    };
    let err = body(Mutability::Mut, raw(Mutability::Mut)).unwrap_err();
    assert!(err.contains("`&raw mut` through a `*const`"), "{err}");
    body(Mutability::Shared, raw(Mutability::Shared)).unwrap();
}

#[test]
fn body_try_new_admits_only_local_field_chain_moves() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let range_from = Ty::RangeFrom {
        elem: Box::new(usize_ty.clone()),
    };
    let body = |locals: Vec<Ty>, operand: Operand| {
        Body::try_new(
            1,
            true,
            locals,
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand,
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::projected_move".into(),
        )
    };
    // `move (_1.0)` out of a `(RangeFrom<usize>, usize)` tuple local is
    // admitted: Profile v2 deinitializes just that field.
    let tuple_locals = vec![
        range_from.clone(),
        Ty::Tuple {
            fields: vec![range_from.clone(), usize_ty.clone()],
        },
    ];
    let field = Place {
        local: 1,
        projection: vec![PlaceElem::Field {
            index: 0,
            ty: range_from.clone(),
        }],
    };
    body(tuple_locals.clone(), Operand::MovePlace { place: field.clone() }).unwrap();
    // `move ((_1 as Some).0)` out of an immediate `Option<Box<u8>>` local
    // is admitted, while the same move on an `Option` local whose address
    // is taken in the body is refused.
    let box_u8 = Ty::Box {
        pointee: Box::new(u8_ty.clone()),
    };
    let opt_box_u8 = Ty::Option {
        elem: Box::new(box_u8.clone()),
    };
    let opt_downcast = Place {
        local: 1,
        projection: vec![
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field {
                index: 0,
                ty: box_u8.clone(),
            },
        ],
    };
    body(
        vec![box_u8.clone(), opt_box_u8.clone()],
        Operand::MovePlace {
            place: opt_downcast.clone(),
        },
    )
    .unwrap();
    let promoted_opt_err = Body::try_new(
        1,
        false,
        vec![
            box_u8,
            opt_box_u8.clone(),
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(opt_box_u8),
            },
        ],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    value: Rvalue::Ref {
                        mutability: Mutability::Shared,
                        place: Place {
                            local: 1,
                            projection: vec![],
                        },
                    },
                },
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::MovePlace { place: opt_downcast },
                        with_retag: false,
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::promoted_opt_move".into(),
    )
    .unwrap_err();
    assert!(
        promoted_opt_err.contains("projected move operands"),
        "{promoted_opt_err}"
    );
    // `move ((_1.1).0)` out of a struct local nested in a struct local is
    // admitted: it runs in the local's stack allocation.
    let inner_struct =
        Ty::Struct(StructTy::try_new(81, 8, 3, vec![0], vec![usize_ty.clone()]).unwrap());
    let outer_struct = Ty::Struct(
        StructTy::try_new(82, 16, 3, vec![8, 0], vec![u8_ty.clone(), inner_struct.clone()])
            .unwrap(),
    );
    let struct_field = Place {
        local: 1,
        projection: vec![
            PlaceElem::Field { index: 1, ty: inner_struct },
            PlaceElem::Field { index: 0, ty: usize_ty.clone() },
        ],
    };
    body(
        vec![usize_ty.clone(), outer_struct],
        Operand::MovePlace { place: struct_field },
    )
    .unwrap();
    // Refused: `move (*_1)` through a `*const u8`, a nested non-downcast
    // field move `move ((_1.0).0)` out of a tuple, and a nested move
    // `move ((_1.0)[0])` out of a tuple through a constant index, which
    // `moveTuplePathV2` does not model. Admitted: a nested variant field
    // move `move ((_1.1 as Some).0)` out of a tuple (`moveTuplePathV2`),
    // and a field move out of a non-tuple `RangeFrom<usize>` local, which
    // runs in its stack allocation.
    let ptr_locals = vec![
        u8_ty.clone(),
        Ty::RawPtr {
            mutability: Mutability::Shared,
            pointee: Box::new(u8_ty.clone()),
        },
    ];
    let deref = Place {
        local: 1,
        projection: vec![PlaceElem::Deref],
    };
    let inner = Ty::Tuple {
        fields: vec![usize_ty.clone(), usize_ty.clone()],
    };
    let nested_locals = vec![
        usize_ty.clone(),
        Ty::Tuple {
            fields: vec![inner.clone(), usize_ty.clone()],
        },
    ];
    let nested = Place {
        local: 1,
        projection: vec![
            PlaceElem::Field {
                index: 0,
                ty: inner,
            },
            PlaceElem::Field {
                index: 0,
                ty: usize_ty.clone(),
            },
        ],
    };
    let range_locals = vec![usize_ty.clone(), range_from.clone()];
    let range_field = Place {
        local: 1,
        projection: vec![PlaceElem::Field {
            index: 0,
            ty: usize_ty.clone(),
        }],
    };
    let err =
        body(ptr_locals.clone(), Operand::MovePlace { place: deref.clone() }).unwrap_err();
    assert!(err.contains("projected move operands"), "{err}");
    let err =
        body(nested_locals.clone(), Operand::MovePlace { place: nested.clone() }).unwrap_err();
    assert!(err.contains("projected move operands"), "{err}");
    // `move ((_1.1 as Some).0)` out of a `(usize, Option<usize>)` tuple,
    // the shape of a `match` on a tuple temporary, is admitted too.
    let opt_usize = Ty::Option {
        elem: Box::new(usize_ty.clone()),
    };
    let opt_locals = vec![
        usize_ty.clone(),
        Ty::Tuple {
            fields: vec![usize_ty.clone(), opt_usize.clone()],
        },
    ];
    let payload = Place {
        local: 1,
        projection: vec![
            PlaceElem::Field { index: 1, ty: opt_usize },
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field { index: 0, ty: usize_ty.clone() },
        ],
    };
    body(opt_locals, Operand::MovePlace { place: payload }).unwrap();
    let arr = Ty::Array {
        elem: Box::new(usize_ty.clone()),
        len: 2,
    };
    let arr_locals = vec![
        usize_ty.clone(),
        Ty::Tuple {
            fields: vec![arr.clone(), usize_ty.clone()],
        },
    ];
    let arr_elem = Place {
        local: 1,
        projection: vec![
            PlaceElem::Field { index: 0, ty: arr },
            PlaceElem::ConstantIndex {
                offset: 0,
                min_length: 2,
                from_end: false,
            },
        ],
    };
    let err = body(arr_locals, Operand::MovePlace { place: arr_elem }).unwrap_err();
    assert!(err.contains("projected move operands"), "{err}");
    body(range_locals.clone(), Operand::MovePlace { place: range_field.clone() }).unwrap();
    // Copying the same places stays admitted.
    body(tuple_locals, Operand::CopyPlace { place: field }).unwrap();
    body(ptr_locals, Operand::CopyPlace { place: deref }).unwrap();
    body(nested_locals, Operand::CopyPlace { place: nested }).unwrap();
    body(range_locals, Operand::CopyPlace { place: range_field }).unwrap();
}

#[test]
fn validate_constant_checks_all_ty_and_lit_combinations() {
    let zst_enum = Ty::Enum(
        EnumTy::try_new(
            1,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            EnumTagRepr::ZeroSized,
            vec![0],
        )
        .unwrap(),
    );
    let scalar_enum = Ty::Enum(
        EnumTy::try_new(
            2,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            EnumTagRepr::Scalar(IntTy {
                width: IntWidth::I8,
                signed: true,
            }),
            vec![u128::from(u64::MAX), 1],
        )
        .unwrap(),
    );
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u128_ty = Ty::Int(IntTy {
        width: IntWidth::I128,
        signed: false,
    });
    let ovf_u8 = Ty::OverflowPair(IntTy {
        width: IntWidth::I8,
        signed: false,
    });

    assert_eq!(IntWidth::I128.bits(), 128);
    assert_eq!(IntWidth::I128.mask(), u128::MAX);
    assert_eq!(IntWidth::I128.lean_name(), "i128");

    assert!(validate_constant(&Ty::Unit, &ConstLit::ZeroSized).is_ok());
    assert!(validate_constant(&Ty::Unit, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&Ty::Never, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&Ty::Never, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&ovf_u8, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&ovf_u8, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&Ty::Bool, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&Ty::Bool, &ConstLit::Scalar { bits: 0 }).is_ok());
    assert!(validate_constant(&Ty::Bool, &ConstLit::Scalar { bits: 1 }).is_ok());
    assert!(validate_constant(&Ty::Bool, &ConstLit::Scalar { bits: 2 }).is_err());
    assert!(validate_constant(&Ty::Char, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0 }).is_ok());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0xD7FF }).is_ok());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0xD800 }).is_err());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0xDFFF }).is_err());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0xE000 }).is_ok());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0x10_FFFF }).is_ok());
    assert!(validate_constant(&Ty::Char, &ConstLit::Scalar { bits: 0x11_0000 }).is_err());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 0 }).is_ok());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 1 }).is_ok());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 0xff }).is_ok());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 2 }).is_err());
    assert!(validate_constant(&Ty::Ordering, &ConstLit::Scalar { bits: 0x1ff }).is_err());
    assert!(validate_constant(&u8_ty, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&u8_ty, &ConstLit::Scalar { bits: 255 }).is_ok());
    assert!(validate_constant(&u8_ty, &ConstLit::Scalar { bits: 256 }).is_err());
    assert!(validate_constant(&u128_ty, &ConstLit::Scalar { bits: u128::MAX }).is_ok());
    assert!(validate_constant(&zst_enum, &ConstLit::ZeroSized).is_ok());
    assert!(validate_constant(&zst_enum, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&scalar_enum, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&scalar_enum, &ConstLit::Scalar { bits: 0xff }).is_ok());
    assert!(validate_constant(&scalar_enum, &ConstLit::Scalar { bits: 1 }).is_ok());
    assert!(validate_constant(&scalar_enum, &ConstLit::Scalar { bits: 2 }).is_err());

    // `Ty::AdtEnum`: non-ZST accepts `RodataBytes` of exact size, ZST
    // accepts `ZeroSized`, and heap-owning payload enums stay refused.
    let isize_ty = IntTy { width: IntWidth::Isize, signed: true };
    let u16_ty = IntTy { width: IntWidth::I16, signed: false };
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let plain_adt = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            10,
            true,
            8,
            2,
            isize_ty,
            vec![0, 1],
            0,
            u16_ty,
            (0, 1),
            AdtTagEncoding::Direct,
            vec![
                Ty::Struct(StructTy::try_new(11, 8, 2, vec![4], vec![u32_ty.clone()]).unwrap()),
                Ty::Struct(StructTy::try_new(12, 8, 2, vec![], vec![]).unwrap()),
            ],
        )
        .unwrap(),
    ));
    let zst_adt = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            13,
            true,
            0,
            0,
            isize_ty,
            vec![0],
            0,
            IntTy { width: IntWidth::I8, signed: false },
            (0, 0),
            AdtTagEncoding::Single,
            vec![Ty::Struct(StructTy::try_new(14, 0, 0, vec![0], vec![Ty::Unit]).unwrap())],
        )
        .unwrap(),
    ));
    let heap_adt = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            15,
            true,
            16,
            3,
            isize_ty,
            vec![0, 1],
            0,
            u16_ty,
            (0, 1),
            AdtTagEncoding::Direct,
            vec![
                Ty::Struct(
                    StructTy::try_new(
                        16,
                        16,
                        3,
                        vec![8],
                        vec![Ty::Box { pointee: Box::new(u32_ty.clone()) }],
                    )
                    .unwrap(),
                ),
                Ty::Struct(StructTy::try_new(17, 16, 3, vec![], vec![]).unwrap()),
            ],
        )
        .unwrap(),
    ));
    assert!(
        validate_constant(
            &plain_adt,
            &ConstLit::RodataBytes {
                bytes: vec![RodataByte::Init { byte: 0 }; 8],
            },
        )
        .is_ok()
    );
    assert!(
        validate_constant(
            &plain_adt,
            &ConstLit::RodataBytes {
                bytes: vec![RodataByte::Init { byte: 0 }; 4],
            },
        )
        .is_err()
    );
    assert!(validate_constant(&plain_adt, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&plain_adt, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&zst_adt, &ConstLit::ZeroSized).is_ok());
    assert!(validate_constant(&zst_adt, &ConstLit::RodataBytes { bytes: vec![] }).is_err());
    assert!(
        validate_constant(
            &heap_adt,
            &ConstLit::RodataBytes {
                bytes: vec![RodataByte::Init { byte: 0 }; 16],
            },
        )
        .is_err()
    );

    // `Body::try_new` refuses direct-local `AssignPlace` through a downcast
    // on `Ty::AdtEnum` and `Ty::Option` (matching `resolvePlaceDestV2`).
    for (label, local_ty, variant_idx) in [
        ("adt_enum_direct_downcast_assign", plain_adt, 0usize),
        (
            "option_direct_downcast_assign",
            Ty::Option { elem: Box::new(u32_ty.clone()) },
            1usize,
        ),
    ] {
        let err = Body::try_new(
            1,
            false,
            vec![Ty::Unit, local_ty],
            vec![Block {
                statements: vec![Statement::AssignPlace {
                    place: Place {
                        local: 1,
                        projection: vec![
                            PlaceElem::Downcast { variant_idx },
                            PlaceElem::Field {
                                index: 0,
                                ty: u32_ty.clone(),
                            },
                        ],
                    },
                    value: Rvalue::Use {
                        operand: Operand::Constant {
                            ty: u32_ty.clone(),
                            lit: ConstLit::Scalar { bits: 1 },
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::direct_downcast_assign".into(),
        )
        .unwrap_err();
        assert!(err.contains("write through a downcast"), "{label}: {err}");
    }
}

#[test]
fn retag_guard_refuses_erasing_an_effective_retag() {
    let refusal = admit_retag(false, true).unwrap_err();
    assert!(
        refusal.contains("retagging Use rvalues on reference-bearing types are unsupported"),
        "{refusal}"
    );
    assert!(admit_retag(false, false).is_ok());
    assert!(admit_retag(true, true).is_ok());
    assert!(admit_retag(true, false).is_ok());
    for ref_ty in [
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Bool),
        },
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Str),
        },
        Ty::Tuple {
            fields: vec![
                Ty::Bool,
                Ty::Ref {
                    mutability: Mutability::Shared,
                    pointee: Box::new(Ty::Str),
                },
            ],
        },
    ] {
        assert!(!ref_ty.is_retag_noop(), "{ref_ty:?}");
        assert!(check_use_retag(&ref_ty, true).is_err(), "{ref_ty:?}");
        assert!(check_use_retag(&ref_ty, false).is_ok(), "{ref_ty:?}");
    }
    for ty in [
        Ty::Bool,
        Ty::Char,
        Ty::Str,
        Ty::Ordering,
        Ty::Unit,
        Ty::Never,
        Ty::Int(IntTy {
            width: IntWidth::Isize,
            signed: true,
        }),
        Ty::Int(IntTy {
            width: IntWidth::I128,
            signed: false,
        }),
        Ty::OverflowPair(IntTy {
            width: IntWidth::I64,
            signed: false,
        }),
    ] {
        assert!(ty.is_retag_noop(), "{ty:?}");
        assert!(check_use_retag(&ty, true).is_ok(), "{ty:?}");
    }
}

#[test]
fn body_try_new_enforces_operator_cast_discriminant_and_switch_typing() {
    let u8_ity = IntTy {
        width: IntWidth::I8,
        signed: false,
    };
    let i8_ity = IntTy {
        width: IntWidth::I8,
        signed: true,
    };
    let u32_ity = IntTy {
        width: IntWidth::I32,
        signed: false,
    };
    let i128_ity = IntTy {
        width: IntWidth::I128,
        signed: true,
    };
    let u8_ty = Ty::Int(u8_ity);
    let i8_ty = Ty::Int(i8_ity);
    let u32_ty = Ty::Int(u32_ity);
    let i128_ty = Ty::Int(i128_ity);
    let ovf_u32 = Ty::OverflowPair(u32_ity);

    let one_stmt_body = |locals: Vec<Ty>, value: Rvalue| {
        Body::try_new(
            locals.len() - 1,
            false,
            locals,
            vec![Block {
                statements: vec![Statement::Assign { local: 0, value }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::stmt_check".into(),
        )
    };

    // Overflowing arithmetic requires matching `Int` operands and
    // `OverflowPair(ity)` destination.
    assert!(
        one_stmt_body(
            vec![ovf_u32.clone(), u32_ty.clone(), u32_ty.clone()],
            Rvalue::Binary {
                op: BinOp::AddWithOverflow,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![u32_ty.clone(), u32_ty.clone(), u32_ty.clone()],
            Rvalue::Binary {
                op: BinOp::AddWithOverflow,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_err()
    );

    // `Cmp` admits `Int` and `Char` -> `Ordering`, rejecting `Bool` and
    // `Ordering`; relational ops admit `Char` and reject `Ordering`.
    assert!(
        one_stmt_body(
            vec![Ty::Ordering, Ty::Char, Ty::Char],
            Rvalue::Binary {
                op: BinOp::Cmp,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Ordering, Ty::Bool, Ty::Bool],
            Rvalue::Binary {
                op: BinOp::Cmp,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_err()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Bool, Ty::Char, Ty::Char],
            Rvalue::Binary {
                op: BinOp::Lt,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Bool, Ty::Ordering, Ty::Ordering],
            Rvalue::Binary {
                op: BinOp::Eq,
                left: Operand::Copy { local: 1 },
                right: Operand::Copy { local: 2 },
            },
        )
        .is_err()
    );

    // `Unary`: `Not` admits `Bool` and `Int` (rejects `Char`), `Neg` admits
    // signed `Int` (rejects unsigned `Int` and `Bool`).
    assert!(
        one_stmt_body(
            vec![i128_ty.clone(), i128_ty.clone()],
            Rvalue::Unary {
                op: UnOp::Neg,
                operand: Operand::Copy { local: 1 },
            },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![u32_ty.clone(), u32_ty.clone()],
            Rvalue::Unary {
                op: UnOp::Neg,
                operand: Operand::Copy { local: 1 },
            },
        )
        .is_err()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Char, Ty::Char],
            Rvalue::Unary {
                op: UnOp::Not,
                operand: Operand::Copy { local: 1 },
            },
        )
        .is_err()
    );

    // `Cast(IntToInt)`: `{int, bool, char} -> int` and `u8 -> char` only,
    // with `cast_ty == dst_ty`.
    assert!(
        one_stmt_body(
            vec![Ty::Char, u8_ty.clone()],
            Rvalue::Cast {
                cast_kind: CastKind::IntToInt,
                operand: Operand::Copy { local: 1 },
                ty: Ty::Char,
            },
        )
        .is_ok()
    );
    for bad_src in [i8_ty.clone(), u32_ty.clone(), Ty::Bool, Ty::Char] {
        assert!(
            one_stmt_body(
                vec![Ty::Char, bad_src],
                Rvalue::Cast {
                    cast_kind: CastKind::IntToInt,
                    operand: Operand::Copy { local: 1 },
                    ty: Ty::Char,
                },
            )
            .is_err()
        );
    }
    assert!(
        one_stmt_body(
            vec![u32_ty.clone(), Ty::Char],
            Rvalue::Cast {
                cast_kind: CastKind::IntToInt,
                operand: Operand::Copy { local: 1 },
                ty: u8_ty.clone(),
            },
        )
        .is_err()
    );
    assert!(
        one_stmt_body(
            vec![Ty::Bool, u8_ty.clone()],
            Rvalue::Cast {
                cast_kind: CastKind::IntToInt,
                operand: Operand::Copy { local: 1 },
                ty: Ty::Bool,
            },
        )
        .is_err()
    );

    // `Discriminant` on `Ordering` requires `i8` destination.
    assert!(
        one_stmt_body(
            vec![i8_ty.clone(), Ty::Ordering],
            Rvalue::Discriminant {
                place: Place {
                    local: 1,
                    projection: vec![],
                },
            },
        )
        .is_ok()
    );
    assert!(
        one_stmt_body(
            vec![u8_ty.clone(), Ty::Ordering],
            Rvalue::Discriminant {
                place: Place {
                    local: 1,
                    projection: vec![],
                },
            },
        )
        .is_err()
    );

    // `SwitchInt` checks operand switchability and case bounds.
    let switch_body = |discr_ty: Ty, targets: Vec<(u128, u32)>| {
        Body::try_new(
            1,
            false,
            vec![Ty::Unit, discr_ty],
            vec![Block {
                statements: vec![],
                terminator: Terminator::SwitchInt {
                    operand: Operand::Copy { local: 1 },
                    targets,
                    otherwise: 0,
                },
            }],
            "rust-path-v1::switch_check".into(),
        )
    };
    assert!(switch_body(i128_ty, vec![(u128::MAX, 0)]).is_ok());
    assert!(switch_body(u8_ty, vec![(256, 0)]).is_err());
    assert!(switch_body(Ty::Bool, vec![(0, 0), (1, 0)]).is_ok());
    assert!(switch_body(Ty::Bool, vec![(2, 0)]).is_err());
    assert!(switch_body(Ty::Char, vec![(0x1F600, 0)]).is_ok());
    assert!(switch_body(Ty::Char, vec![(0xD800, 0)]).is_err());
    assert!(switch_body(ovf_u32.clone(), vec![]).is_ok());
    assert!(switch_body(ovf_u32, vec![(0, 0)]).is_err());
    assert!(switch_body(Ty::Ordering, vec![]).is_err());

    // Decimal string serialization for 128-bit values round-trips via
    // standard `serde_json::Value` without `arbitrary_precision`.
    let i128_enum = EnumTy::try_new(
        9,
        i128_ity,
        EnumTagRepr::Scalar(i128_ity),
        vec![u128::MAX, 0, 1],
    )
    .unwrap();
    let json_val = serde_json::to_value(&i128_enum).unwrap();
    assert_eq!(
        json_val["discriminants"],
        serde_json::json!(["340282366920938463463374607431768211455", "0", "1"])
    );
}

#[test]
fn place_mention_guard_checks_local_bounds_and_sizedness() {
    assert!(admit_place_mention(true).is_ok());
    assert!(
        admit_place_mention(false)
            .unwrap_err()
            .contains("PlaceMention on unsized locals is unsupported")
    );

    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    assert!(check_place_mention(&u64_ty).is_ok());
    assert!(check_place_mention(&Ty::Unit).is_ok());

    let valid = Body::try_new(
        1,
        false,
        vec![Ty::Unit, u64_ty.clone()],
        vec![Block {
            statements: vec![Statement::PlaceMention { local: 1 }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::place_mention_ok".into(),
    )
    .unwrap();
    let json = serde_json::to_value(&valid).unwrap();
    assert_eq!(
        json["blocks"][0]["statements"][0],
        serde_json::json!({ "kind": "place_mention", "local": 1 })
    );

    let oob = Body::try_new(
        1,
        false,
        vec![Ty::Unit, u64_ty],
        vec![Block {
            statements: vec![Statement::PlaceMention { local: 9 }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::place_mention_oob".into(),
    )
    .unwrap_err();
    assert!(oob.contains("place mention local 9 out of bounds"), "{oob}");
}

#[test]
fn projected_place_mention_is_checked_as_a_read() {
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let mention = |local_ty: Ty, projection: Vec<PlaceElem>| {
        Body::try_new(
            1,
            false,
            vec![Ty::Unit, local_ty],
            vec![Block {
                statements: vec![Statement::PlaceMentionPlace {
                    place: Place { local: 1, projection },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::place_mention_place".into(),
        )
    };
    let shared_ref = |pointee: Ty| Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(pointee),
    };

    let valid = mention(shared_ref(u64_ty.clone()), vec![PlaceElem::Deref]).unwrap();
    assert!(valid.uses_profile_v2());
    let json = serde_json::to_value(&valid).unwrap();
    assert_eq!(json["blocks"][0]["statements"][0]["kind"], "place_mention_place");

    let unprojected = mention(u64_ty.clone(), vec![]).unwrap_err();
    assert!(unprojected.contains("requires a projected place"), "{unprojected}");

    let unsized_deref = mention(
        shared_ref(Ty::Slice { elem: Box::new(u64_ty.clone()) }),
        vec![PlaceElem::Deref],
    )
    .unwrap_err();
    assert!(unsized_deref.contains("unsized deref"), "{unsized_deref}");

    let non_pointer = mention(u64_ty, vec![PlaceElem::Deref]).unwrap_err();
    assert!(non_pointer.contains("cannot deref non-pointer"), "{non_pointer}");
}

#[test]
fn body_collect_enum_ids_visits_locals_and_constant_operands() {
    let isize_discr = IntTy {
        width: IntWidth::Isize,
        signed: true,
    };
    let enum_a = EnumTy::try_new(101, isize_discr, EnumTagRepr::ZeroSized, vec![0]).unwrap();
    let enum_b = EnumTy::try_new(
        202,
        isize_discr,
        EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: false,
        }),
        vec![0, 1],
    )
    .unwrap();
    let body = Body::try_new(
        0,
        false,
        vec![Ty::Enum(enum_a.clone()), Ty::Enum(enum_b.clone())],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::Constant {
                            ty: Ty::Enum(enum_a),
                            lit: ConstLit::ZeroSized,
                        },
                        with_retag: false,
                    },
                },
                Statement::Assign {
                    local: 1,
                    value: Rvalue::Use {
                        operand: Operand::Constant {
                            ty: Ty::Enum(enum_b),
                            lit: ConstLit::Scalar { bits: 1 },
                        },
                        with_retag: false,
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::enum_ids_body".into(),
    )
    .unwrap();
    let mut ids = BTreeSet::new();
    body.collect_enum_ids(&mut ids);
    assert_eq!(ids, BTreeSet::from([101, 202]));

    // `size_of::<E>()` lowers to a `CoreCall` with no local or constant
    // of type `E`, so the `MemSizeOf` type operand must register `E`'s id.
    let enum_c = EnumTy::try_new(303, isize_discr, EnumTagRepr::ZeroSized, vec![0]).unwrap();
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let size_of_body = Body::try_new(
        0,
        false,
        vec![usize_ty],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::MemSizeOf {
                        ty: Ty::Enum(enum_c),
                    },
                    args: vec![],
                    dst: Place {
                        local: 0,
                        projection: vec![],
                    },
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::size_of_enum_ids_body".into(),
    )
    .unwrap();
    let mut size_of_ids = BTreeSet::new();
    size_of_body.collect_enum_ids(&mut size_of_ids);
    assert_eq!(size_of_ids, BTreeSet::from([303]));

    let unsupported_term = Body::try_new(
        0,
        false,
        vec![Ty::Never],
        vec![Block {
            statements: vec![],
            terminator: Terminator::Unsupported,
        }],
        "rust-path-v1::diverging_call".into(),
    )
    .unwrap();
    let term_json = serde_json::to_value(&unsupported_term).unwrap();
    assert_eq!(
        term_json["blocks"][0]["terminator"],
        serde_json::json!({ "kind": "unsupported" })
    );
}

#[test]
fn call_sysroot_call_and_unchecked_arith_validation() {
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });
    let isize_discr = IntTy {
        width: IntWidth::Isize,
        signed: true,
    };
    let enum_a = EnumTy::try_new(303, isize_discr, EnumTagRepr::ZeroSized, vec![0]).unwrap();
    let enum_ty = Ty::Enum(enum_a);

    // Unchecked integer arithmetic admits matching IntTy
    // operands/destination.
    for op in [
        BinOp::AddUnchecked,
        BinOp::SubUnchecked,
        BinOp::MulUnchecked,
    ] {
        assert!(Body::try_new(
            2,
            false,
            vec![u16_ty.clone(), u16_ty.clone(), u16_ty.clone()],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Binary {
                        op,
                        left: Operand::Copy { local: 1 },
                        right: Operand::Copy { local: 2 },
                    },
                }],
                terminator: Terminator::Ret,
            }],
            format!("rust-path-v1::unchecked_{op:?}"),
        )
        .is_ok());
    }

    // Duplicate Move operand or Move aliasing dst fails closed.
    let dup_move = Body::try_new(
        1,
        false,
        vec![u16_ty.clone(), u16_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::SysrootCall {
                    op: SysrootNumOp {
                        kind: SysrootNumKind::UncheckedAdd,
                        ty: IntTy {
                            width: IntWidth::I16,
                            signed: false,
                        },
                    },
                    args: vec![Operand::Move { local: 1 }, Operand::Move { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::dup_move".into(),
    )
    .unwrap_err();
    assert!(dup_move.contains("duplicate Move operand"), "{dup_move}");

    let alias_dst = Body::try_new(
        1,
        false,
        vec![u16_ty.clone(), u16_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::Call {
                    callee: 0,
                    args: vec![Operand::Move { local: 0 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::alias_dst".into(),
    )
    .unwrap_err();
    assert!(alias_dst.contains("aliases a Move operand"), "{alias_dst}");

    // Cross-body Program::try_new rejects oob callee, arity mismatch, and
    // argument/return type mismatch, while admitting matching signatures.
    let callee_body = Body::try_new(
        1,
        false,
        vec![enum_ty.clone(), enum_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Move { local: 1 },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::callee_enum".into(),
    )
    .unwrap();
    let caller_ok = Body::try_new(
        1,
        false,
        vec![enum_ty.clone(), enum_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::Call {
                    callee: 1,
                    args: vec![Operand::Copy { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::caller_ok".into(),
    )
    .unwrap();
    let prog_ok = Program::try_new(
        Scope::Crate {
            excluded_traits: BTreeSet::new(),
        },
        vec![caller_ok, callee_body.clone()],
    )
    .unwrap();
    let mut ids = BTreeSet::new();
    prog_ok.bodies()[0].collect_enum_ids(&mut ids);
    assert!(ids.contains(&303));

    let caller_bad_type = Body::try_new(
        1,
        false,
        vec![u32_ty.clone(), u32_ty],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::Call {
                    callee: 1,
                    args: vec![Operand::Copy { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::caller_bad_type".into(),
    )
    .unwrap();
    let mismatch = Program::try_new(
        Scope::Crate {
            excluded_traits: BTreeSet::new(),
        },
        vec![caller_bad_type, callee_body],
    )
        .unwrap_err();
    assert!(mismatch.contains("disagrees with callee"), "{mismatch}");
}

#[test]
fn array_eq_rejects_enum_elements() {
    let enum_ty = EnumTy::try_new(
        303,
        IntTy {
            width: IntWidth::I8,
            signed: false,
        },
        EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: false,
        }),
        vec![0, 1],
    )
    .unwrap();
    let arr_ty = Ty::Array {
        elem: Box::new(Ty::Enum(enum_ty.clone())),
        len: 2,
    };
    let ref_arr_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(arr_ty),
    };
    let err = Body::try_new(
        2,
        false,
        vec![Ty::Bool, ref_arr_ty.clone(), ref_arr_ty],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::ArrayEq {
                        elem: Ty::Enum(enum_ty),
                        len: 2,
                    },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                    dst: Place {
                        local: 0,
                        projection: vec![],
                    },
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::enum_array_eq".into(),
    )
    .unwrap_err();
    assert!(err.contains("invalid CoreCall ArrayEq"), "{err}");
}

#[test]
fn constant_index_honors_from_end_matching_lean_semantics() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    for len in 0..=4usize {
        let arr_ty = Ty::Array {
            elem: Box::new(u8_ty.clone()),
            len,
        };
        for min_length in 0..=5usize {
            for offset in 0..=5usize {
                for from_end in [false, true] {
                    let expected_ok = len >= min_length
                        && if from_end {
                            offset >= 1 && offset <= len
                        } else {
                            offset < len
                        };
                    let res = Body::try_new(
                        1,
                        false,
                        vec![u8_ty.clone(), arr_ty.clone()],
                        vec![Block {
                            statements: vec![Statement::Assign {
                                local: 0,
                                value: Rvalue::Use {
                                    operand: Operand::CopyPlace {
                                        place: Place {
                                            local: 1,
                                            projection: vec![PlaceElem::ConstantIndex {
                                                offset,
                                                min_length,
                                                from_end,
                                            }],
                                        },
                                    },
                                    with_retag: false,
                                },
                            }],
                            terminator: Terminator::Ret,
                        }],
                        "rust-path-v1::const_idx_bounds".into(),
                    );
                    assert_eq!(
                        res.is_ok(),
                        expected_ok,
                        "len={len} min_length={min_length} offset={offset} from_end={from_end}: {res:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn fake_address_of_enforces_metadata_only_temporary_invariants() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let slice_u8 = Ty::Slice {
        elem: Box::new(u8_ty.clone()),
    };
    let mut_slice_ref = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(slice_u8.clone()),
    };
    let const_slice_ptr = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(slice_u8.clone()),
    };
    let mut_slice_ptr = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(slice_u8),
    };
    let const_u8_ptr = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty.clone()),
    };
    let mut_u8_ref = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty.clone()),
    };

    // 1. Valid metadata-only temporary on `&mut [u8]` succeeds and selects
    //    Profile v2.
    let valid = Body::try_new(
        1,
        false,
        vec![
            usize_ty.clone(),
            mut_slice_ref.clone(),
            const_slice_ptr.clone(),
        ],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                },
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Unary {
                        op: UnOp::PtrMetadata,
                        operand: Operand::Move { local: 2 },
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::valid_fake_ptr_metadata".into(),
    )
    .expect("valid FakeAddressOf + PtrMetadata body must pass");
    assert!(valid.uses_profile_v2());

    // 2. Adding an unrelated real `*const u8` local alongside `&mut [u8]`
    //    is still rejected by `validate_local_tys_with_exemptions`.
    let mixed_err = Body::try_new(
        1,
        false,
        vec![
            usize_ty.clone(),
            mut_slice_ref.clone(),
            const_slice_ptr.clone(),
            const_u8_ptr.clone(),
        ],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                },
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Unary {
                        op: UnOp::PtrMetadata,
                        operand: Operand::Move { local: 2 },
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::mixed_fake_and_real_raw".into(),
    )
    .unwrap_err();
    assert!(
        mixed_err.contains("body mixes reference and raw-pointer locals"),
        "{mixed_err}"
    );

    // 3. Parameter local (`lid <= arg_count`) cannot be exempted as a fake
    //    metadata temporary.
    let arg_err = Body::try_new(
        2,
        false,
        vec![
            usize_ty.clone(),
            mut_slice_ref.clone(),
            const_slice_ptr.clone(),
        ],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                },
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Unary {
                        op: UnOp::PtrMetadata,
                        operand: Operand::Move { local: 2 },
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::fake_meta_param".into(),
    )
    .unwrap_err();
    assert!(
        arg_err.contains("body mixes reference and raw-pointer locals"),
        "{arg_err}"
    );

    // Return place (`_0`, `lid < arg_count`) cannot be exempted either
    // (kills `lid <= arg_count -> lid == arg_count`).
    let ret_err = Body::try_new(
        1,
        false,
        vec![const_slice_ptr.clone(), mut_slice_ref.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::FakeAddressOf {
                    place: Place {
                        local: 1,
                        projection: vec![PlaceElem::Deref],
                    },
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::fake_meta_return_place".into(),
    )
    .unwrap_err();
    assert!(
        ret_err.contains("body mixes reference and raw-pointer locals"),
        "{ret_err}"
    );

    // 4. `*mut [u8]` destination is rejected.
    let mut_dst_err = Body::try_new(
        1,
        false,
        vec![usize_ty, mut_slice_ref, mut_slice_ptr],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::fake_meta_mut_dst".into(),
    )
    .unwrap_err();
    assert!(
        mut_dst_err.contains("body mixes reference and raw-pointer locals"),
        "{mut_dst_err}"
    );

    // 5. Dereferencing the fake temporary (`*_2`) in a ref body fails the
    //    mixed-locals guard, and copying `_2` in a raw-pointer-only body
    //    fails the unconditional `FakeAddressOf` discipline check.
    let deref_err = Body::try_new(
        1,
        false,
        vec![u8_ty, mut_u8_ref, const_u8_ptr.clone()],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                },
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::CopyPlace {
                            place: Place {
                                local: 2,
                                projection: vec![PlaceElem::Deref],
                            },
                        },
                        with_retag: false,
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::deref_fake_meta".into(),
    )
    .unwrap_err();
    assert!(
        deref_err.contains("body mixes reference and raw-pointer locals"),
        "{deref_err}"
    );

    let raw_escape_err = Body::try_new(
        1,
        true,
        vec![
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
        ],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                },
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::Copy { local: 2 },
                        with_retag: false,
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::raw_only_escape_fake_meta".into(),
    )
    .unwrap_err();
    assert!(
        raw_escape_err.contains("read exclusively by UnOp::PtrMetadata"),
        "{raw_escape_err}"
    );

    // 6. Passing a fake-metadata local as a `Terminator::CoreCall` argument
    //    (without mentioning it in `dst`) or overwriting it as a `CoreCall`
    //    destination (without mentioning it in `args`) must both fail
    //    closed (kills `|| -> &&` in `terminator_mentions_local_v2`).
    let core_call_arg_escape_err = Body::try_new(
        1,
        true,
        vec![
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
        ],
        vec![
            Block {
                statements: vec![Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                }],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::PtrAdd {
                        mutability: Mutability::Shared,
                        pointee: Ty::Int(IntTy {
                            width: IntWidth::I8,
                            signed: false,
                        }),
                    },
                    args: vec![
                        Operand::Copy { local: 2 },
                        Operand::Constant {
                            ty: Ty::Int(IntTy {
                                width: IntWidth::Isize,
                                signed: false,
                            }),
                            lit: ConstLit::Scalar { bits: 0 },
                        },
                    ],
                    dst: Place {
                        local: 0,
                        projection: vec![],
                    },
                    target: Some(1),
                    unwind: UnwindAction::Unreachable,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::core_call_arg_escape_fake_meta".into(),
    )
    .unwrap_err();
    assert!(
        core_call_arg_escape_err.contains("read exclusively by UnOp::PtrMetadata"),
        "{core_call_arg_escape_err}"
    );

    let core_call_dst_escape_err = Body::try_new(
        1,
        true,
        vec![
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
        ],
        vec![
            Block {
                statements: vec![Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                }],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::PtrAdd {
                        mutability: Mutability::Shared,
                        pointee: Ty::Int(IntTy {
                            width: IntWidth::I8,
                            signed: false,
                        }),
                    },
                    args: vec![
                        Operand::Copy { local: 1 },
                        Operand::Constant {
                            ty: Ty::Int(IntTy {
                                width: IntWidth::Isize,
                                signed: false,
                            }),
                            lit: ConstLit::Scalar { bits: 0 },
                        },
                    ],
                    dst: Place {
                        local: 2,
                        projection: vec![],
                    },
                    target: Some(1),
                    unwind: UnwindAction::Unreachable,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::core_call_dst_escape_fake_meta".into(),
    )
    .unwrap_err();
    assert!(
        core_call_dst_escape_err.contains("read exclusively by UnOp::PtrMetadata"),
        "{core_call_dst_escape_err}"
    );

    // 7. Self-referential `_2 = FakeAddressOf(*_2)` must fail closed
    //    (kills `fake_address_of_types_match_v2 -> true`).
    let self_assign_err = Body::try_new(
        1,
        true,
        vec![
            Ty::Unit,
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
        ],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 2,
                value: Rvalue::FakeAddressOf {
                    place: Place {
                        local: 2,
                        projection: vec![PlaceElem::Deref],
                    },
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::self_assign_fake_meta".into(),
    )
    .unwrap_err();
    assert!(
        self_assign_err.contains("read exclusively by UnOp::PtrMetadata"),
        "{self_assign_err}"
    );

    // 8. `Statement::AssignPlace` reading `PtrMetadata(move _3)` into a
    //    projected destination (`*_2`) is admitted, while copying `_3` into
    //    a projected destination is rejected.
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let mut_usize_ref = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(usize_ty.clone()),
    };
    let mut_slice_ref = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(Ty::Int(IntTy {
                width: IntWidth::I8,
                signed: false,
            })),
        }),
    };
    let assign_place_ok = Body::try_new(
        2,
        false,
        vec![
            Ty::Unit,
            mut_slice_ref.clone(),
            mut_usize_ref.clone(),
            const_slice_ptr.clone(),
        ],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 3,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                },
                Statement::AssignPlace {
                    place: Place {
                        local: 2,
                        projection: vec![PlaceElem::Deref],
                    },
                    value: Rvalue::Unary {
                        op: UnOp::PtrMetadata,
                        operand: Operand::Move { local: 3 },
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::assign_place_ptr_metadata_ok".into(),
    )
    .expect("AssignPlace reading PtrMetadata of fake temp must pass");
    assert!(assign_place_ok.uses_profile_v2());

    let assign_place_bad_err = Body::try_new(
        2,
        false,
        vec![
            Ty::Unit,
            mut_slice_ref,
            mut_usize_ref,
            const_slice_ptr,
        ],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 3,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                },
                Statement::AssignPlace {
                    place: Place {
                        local: 2,
                        projection: vec![PlaceElem::Deref],
                    },
                    value: Rvalue::Use {
                        operand: Operand::Copy { local: 3 },
                        with_retag: false,
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::assign_place_copy_fake_meta_bad".into(),
    )
    .unwrap_err();
    assert!(
        assign_place_bad_err.contains("body mixes reference and raw-pointer locals"),
        "{assign_place_bad_err}"
    );

    // 9. Escaping a fake-metadata temporary through `Rvalue::Binary`
    //    (`BinOp::Offset`) in a raw-pointer-only body must fail closed
    //    (kills `|| -> &&` in `rvalue_mentions_local_v2`).
    let isize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: true,
    });
    let binary_offset_escape_err = Body::try_new(
        1,
        true,
        vec![
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
        ],
        vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                },
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Binary {
                        op: BinOp::Offset,
                        left: Operand::Move { local: 2 },
                        right: Operand::Constant {
                            ty: isize_ty.clone(),
                            lit: ConstLit::Scalar { bits: 0 },
                        },
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::binary_offset_escape_fake_meta".into(),
    )
    .unwrap_err();
    assert!(
        binary_offset_escape_err.contains("read exclusively by UnOp::PtrMetadata"),
        "{binary_offset_escape_err}"
    );

    // 10. Passing a fake-metadata local as a `Terminator::Call` argument
    //     or overwriting it as a `Terminator::Call` destination must both
    //     fail closed (kills `|| -> &&` and each disjunct in
    //     `terminator_mentions_local_v2` for `Terminator::Call`).
    let call_arg_escape_err = Body::try_new(
        1,
        true,
        vec![
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
        ],
        vec![
            Block {
                statements: vec![Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                }],
                terminator: Terminator::Call {
                    callee: 0,
                    args: vec![Operand::Copy { local: 2 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::call_arg_escape_fake_meta".into(),
    )
    .unwrap_err();
    assert!(
        call_arg_escape_err.contains("read exclusively by UnOp::PtrMetadata"),
        "{call_arg_escape_err}"
    );

    let call_dst_escape_err = Body::try_new(
        1,
        true,
        vec![
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
            const_u8_ptr.clone(),
        ],
        vec![
            Block {
                statements: vec![Statement::Assign {
                    local: 2,
                    value: Rvalue::FakeAddressOf {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Deref],
                        },
                    },
                }],
                terminator: Terminator::Call {
                    callee: 0,
                    args: vec![Operand::Copy { local: 1 }],
                    dst: 2,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::call_dst_escape_fake_meta".into(),
    )
    .unwrap_err();
    assert!(
        call_dst_escape_err.contains("read exclusively by UnOp::PtrMetadata"),
        "{call_dst_escape_err}"
    );

    // 11. Other well-typed escapes (`Cast`, `AggregateTuple`, `AddressOf`,
    //     distinct-dst `FakeAddressOf`, non-`FakeAddressOf` second
    //     assignment, and `PlaceMention`) must all fail closed. (`Repeat`
    //     and `AggregateArray` cannot hold raw-pointer elements in the
    //     Profile v2 type fragment and are covered directly in
    //     `fake_ptr_metadata_predicates_cover_every_arm`.)
    let fake_assign_2 = Statement::Assign {
        local: 2,
        value: Rvalue::FakeAddressOf {
            place: Place {
                local: 1,
                projection: vec![PlaceElem::Deref],
            },
        },
    };
    let ptr_pair_ty = Ty::Tuple {
        fields: vec![const_u8_ptr.clone(), const_u8_ptr.clone()],
    };
    let escape_cases: Vec<(&str, Vec<Ty>, Statement)> = vec![
        (
            "cast_escape",
            vec![
                const_u8_ptr.clone(),
                const_u8_ptr.clone(),
                const_u8_ptr.clone(),
            ],
            Statement::Assign {
                local: 0,
                value: Rvalue::Cast {
                    cast_kind: CastKind::PtrToPtr,
                    operand: Operand::Move { local: 2 },
                    ty: const_u8_ptr.clone(),
                },
            },
        ),
        (
            "tuple_escape",
            vec![ptr_pair_ty, const_u8_ptr.clone(), const_u8_ptr.clone()],
            Statement::Assign {
                local: 0,
                value: Rvalue::AggregateTuple {
                    fields: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                },
            },
        ),
        (
            "address_of_escape",
            vec![
                const_u8_ptr.clone(),
                const_u8_ptr.clone(),
                const_u8_ptr.clone(),
            ],
            Statement::Assign {
                local: 0,
                value: Rvalue::AddressOf {
                    mutability: Mutability::Shared,
                    place: Place {
                        local: 2,
                        projection: vec![PlaceElem::Deref],
                    },
                },
            },
        ),
        (
            "chained_fake_address_of_escape",
            vec![
                Ty::Unit,
                const_u8_ptr.clone(),
                const_u8_ptr.clone(),
                const_u8_ptr.clone(),
            ],
            Statement::Assign {
                local: 3,
                value: Rvalue::FakeAddressOf {
                    place: Place {
                        local: 2,
                        projection: vec![PlaceElem::Deref],
                    },
                },
            },
        ),
        (
            "second_non_fake_assign",
            vec![Ty::Unit, const_u8_ptr.clone(), const_u8_ptr.clone()],
            Statement::Assign {
                local: 2,
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 1 },
                    with_retag: false,
                },
            },
        ),
        (
            "place_mention_escape",
            vec![Ty::Unit, const_u8_ptr.clone(), const_u8_ptr.clone()],
            Statement::PlaceMention { local: 2 },
        ),
    ];
    for (name, locals, stmt) in escape_cases {
        let err = Body::try_new(
            1,
            true,
            locals,
            vec![Block {
                statements: vec![fake_assign_2.clone(), stmt],
                terminator: Terminator::Ret,
            }],
            format!("rust-path-v1::{name}"),
        )
        .unwrap_err();
        assert!(
            err.contains("read exclusively by UnOp::PtrMetadata"),
            "{name}: {err}"
        );
    }

    // 12. Unprojected `CopyPlace` read by `UnOp::PtrMetadata` is admitted.
    let slice_u8 = Ty::Slice {
        elem: Box::new(Ty::Int(IntTy {
            width: IntWidth::I8,
            signed: false,
        })),
    };
    let mut_slice_ref = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(slice_u8.clone()),
    };
    let const_slice_ptr = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(slice_u8),
    };
    let ok = Body::try_new(
        1,
        false,
        vec![usize_ty, mut_slice_ref, const_slice_ptr],
        vec![Block {
            statements: vec![
                fake_assign_2,
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Unary {
                        op: UnOp::PtrMetadata,
                        operand: Operand::CopyPlace {
                            place: Place {
                                local: 2,
                                projection: vec![],
                            },
                        },
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::ptr_metadata_unprojected_copy_place_ok".into(),
    )
    .expect("unprojected CopyPlace PtrMetadata must pass");
    assert!(ok.uses_profile_v2());
}

#[test]
fn fake_ptr_metadata_predicates_cover_every_arm() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let const_u8_ptr = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty.clone()),
    };
    let mut_u8_ptr = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty.clone()),
    };
    let const_usize_ptr = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(usize_ty.clone()),
    };
    let overflow_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::OverflowPair(IntTy {
            width: IntWidth::I8,
            signed: false,
        })),
    };
    let overflow_ptr = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::OverflowPair(IntTy {
            width: IntWidth::I8,
            signed: false,
        })),
    };
    let p2 = Place {
        local: 2,
        projection: vec![],
    };
    let p2_deref = Place {
        local: 2,
        projection: vec![PlaceElem::Deref],
    };
    let p1 = Place {
        local: 1,
        projection: vec![],
    };
    let c0 = Operand::Constant {
        ty: usize_ty.clone(),
        lit: ConstLit::Scalar { bits: 0 },
    };

    // `operand_mentions_local_v2`
    assert!(operand_mentions_local_v2(&Operand::Copy { local: 2 }, 2));
    assert!(!operand_mentions_local_v2(&Operand::Copy { local: 1 }, 2));
    assert!(operand_mentions_local_v2(&Operand::Move { local: 2 }, 2));
    assert!(!operand_mentions_local_v2(&Operand::Move { local: 1 }, 2));
    assert!(operand_mentions_local_v2(
        &Operand::CopyPlace { place: p2.clone() },
        2
    ));
    assert!(!operand_mentions_local_v2(
        &Operand::CopyPlace { place: p1.clone() },
        2
    ));
    assert!(operand_mentions_local_v2(
        &Operand::MovePlace { place: p2.clone() },
        2
    ));
    assert!(!operand_mentions_local_v2(
        &Operand::MovePlace { place: p1.clone() },
        2
    ));
    assert!(!operand_mentions_local_v2(&c0, 2));

    // `rvalue_mentions_local_v2` across every Rvalue arm (including both
    // sides of Binary).
    let rv_true = [
        Rvalue::Use {
            operand: Operand::Copy { local: 2 },
            with_retag: false,
        },
        Rvalue::UseRetag {
            operand: Operand::Move { local: 2 },
        },
        Rvalue::Unary {
            op: UnOp::PtrMetadata,
            operand: Operand::Copy { local: 2 },
        },
        Rvalue::Cast {
            cast_kind: CastKind::PtrToPtr,
            operand: Operand::Copy { local: 2 },
            ty: const_u8_ptr.clone(),
        },
        Rvalue::Repeat {
            operand: Operand::Copy { local: 2 },
            elem_ty: const_u8_ptr.clone(),
            count: 2,
        },
        Rvalue::AggregateRangeTo {
            elem_ty: usize_ty.clone(),
            end: Operand::Copy { local: 2 },
        },
        Rvalue::AggregateRangeFrom {
            elem_ty: usize_ty.clone(),
            start: Operand::Copy { local: 2 },
        },
        Rvalue::Binary {
            op: BinOp::Offset,
            left: Operand::Copy { local: 2 },
            right: c0.clone(),
        },
        Rvalue::Binary {
            op: BinOp::Add,
            left: c0.clone(),
            right: Operand::Copy { local: 2 },
        },
        Rvalue::Discriminant { place: p2.clone() },
        Rvalue::Ref {
            mutability: Mutability::Shared,
            place: p2.clone(),
        },
        Rvalue::AddressOf {
            mutability: Mutability::Shared,
            place: p2_deref.clone(),
        },
        Rvalue::FakeAddressOf {
            place: p2_deref.clone(),
        },
        Rvalue::AggregateTuple {
            fields: vec![c0.clone(), Operand::Copy { local: 2 }],
        },
        Rvalue::AggregateArray {
            elem_ty: const_u8_ptr.clone(),
            elems: vec![c0.clone(), Operand::Copy { local: 2 }],
        },
        Rvalue::AggregateAdtEnum {
            ty: Ty::Unit,
            variant_idx: 0,
            fields: vec![c0.clone(), Operand::Copy { local: 2 }],
        },
    ];
    for rv in &rv_true {
        assert!(rvalue_mentions_local_v2(rv, 2), "expected mention: {rv:?}");
        assert!(
            !rvalue_mentions_local_v2(rv, 3),
            "unexpected mention of 3: {rv:?}"
        );
    }

    // `terminator_mentions_local_v2` across every Terminator arm
    let sys_op = SysrootNumOp {
        kind: SysrootNumKind::WrappingAdd,
        ty: IntTy {
            width: IntWidth::Isize,
            signed: false,
        },
    };
    let term_false = [
        Terminator::Goto { block: 0 },
        Terminator::Ret,
        Terminator::Unreachable,
        Terminator::Unsupported,
        Terminator::SwitchInt {
            operand: Operand::Copy { local: 1 },
            targets: vec![],
            otherwise: 0,
        },
        Terminator::Assert {
            cond: Operand::Copy { local: 1 },
            expected: true,
            msg: AssertKind::BoundsCheck,
            target: 0,
            unwind: UnwindAction::Continue,
        },
        Terminator::SysrootCall {
            op: sys_op,
            args: vec![Operand::Copy { local: 1 }, c0.clone()],
            dst: 0,
            target: Some(0),
            unwind: UnwindAction::Continue,
        },
    ];
    for term in &term_false {
        assert!(
            !terminator_mentions_local_v2(term, 2),
            "unexpected mention: {term:?}"
        );
    }
    let term_true = [
        Terminator::SwitchInt {
            operand: Operand::Copy { local: 2 },
            targets: vec![],
            otherwise: 0,
        },
        Terminator::Assert {
            cond: Operand::Copy { local: 2 },
            expected: true,
            msg: AssertKind::BoundsCheck,
            target: 0,
            unwind: UnwindAction::Continue,
        },
        Terminator::CoreCall {
            op: CoreCallOp::SliceLen,
            args: vec![Operand::Copy { local: 2 }],
            dst: Place {
                local: 0,
                projection: vec![],
            },
            target: Some(0),
            unwind: UnwindAction::Continue,
        },
        Terminator::CoreCall {
            op: CoreCallOp::SliceLen,
            args: vec![Operand::Copy { local: 1 }],
            dst: p2.clone(),
            target: Some(0),
            unwind: UnwindAction::Continue,
        },
        Terminator::Call {
            callee: 0,
            args: vec![Operand::Copy { local: 2 }],
            dst: 0,
            target: Some(0),
            unwind: UnwindAction::Continue,
        },
        Terminator::Call {
            callee: 0,
            args: vec![Operand::Copy { local: 1 }],
            dst: 2,
            target: Some(0),
            unwind: UnwindAction::Continue,
        },
        Terminator::SysrootCall {
            op: sys_op,
            args: vec![Operand::Copy { local: 2 }, c0.clone()],
            dst: 0,
            target: Some(0),
            unwind: UnwindAction::Continue,
        },
        Terminator::SysrootCall {
            op: sys_op,
            args: vec![Operand::Copy { local: 1 }, c0.clone()],
            dst: 2,
            target: Some(0),
            unwind: UnwindAction::Continue,
        },
    ];
    for term in &term_true {
        assert!(
            terminator_mentions_local_v2(term, 2),
            "expected mention: {term:?}"
        );
    }

    // `fake_address_of_types_match_v2` rejection branches
    let base_locals = vec![Ty::Unit, const_u8_ptr.clone(), const_u8_ptr.clone()];
    assert!(fake_address_of_types_match_v2(
        &base_locals,
        2,
        &Place {
            local: 1,
            projection: vec![PlaceElem::Deref],
        }
    ));
    assert!(!fake_address_of_types_match_v2(&base_locals, 2, &p2_deref));
    assert!(!fake_address_of_types_match_v2(&base_locals, 2, &p1));
    assert!(!fake_address_of_types_match_v2(
        &base_locals,
        2,
        &Place {
            local: 1,
            projection: vec![PlaceElem::Deref, PlaceElem::Deref],
        }
    ));
    assert!(!fake_address_of_types_match_v2(
        &[Ty::Unit, u8_ty.clone(), const_u8_ptr.clone()],
        2,
        &Place {
            local: 1,
            projection: vec![PlaceElem::Deref],
        }
    ));
    assert!(!fake_address_of_types_match_v2(
        &[Ty::Unit, overflow_ref, overflow_ptr],
        2,
        &Place {
            local: 1,
            projection: vec![PlaceElem::Deref],
        }
    ));
    assert!(!fake_address_of_types_match_v2(
        &[Ty::Unit, const_u8_ptr.clone(), mut_u8_ptr],
        2,
        &Place {
            local: 1,
            projection: vec![PlaceElem::Deref],
        }
    ));
    assert!(!fake_address_of_types_match_v2(
        &[Ty::Unit, const_u8_ptr.clone(), const_usize_ptr],
        2,
        &Place {
            local: 1,
            projection: vec![PlaceElem::Deref],
        }
    ));

    // `is_fake_ptr_metadata_local_v2` structural rejections unreachable via
    // MIR typing rules alone (projected `PtrMetadata` operand,
    // `AssignPlace` writing through `*_2`, and `SysrootCall` mention).
    let fake_assign = Statement::Assign {
        local: 2,
        value: Rvalue::FakeAddressOf {
            place: Place {
                local: 1,
                projection: vec![PlaceElem::Deref],
            },
        },
    };
    let proj_ptr_meta = Rvalue::Unary {
        op: UnOp::PtrMetadata,
        operand: Operand::CopyPlace {
            place: p2_deref.clone(),
        },
    };
    assert!(is_fake_ptr_metadata_local_v2(
        1,
        &base_locals,
        &[Block {
            statements: vec![
                fake_assign.clone(),
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Unary {
                        op: UnOp::PtrMetadata,
                        operand: Operand::MovePlace { place: p2.clone() },
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        2,
    ));
    assert!(is_fake_ptr_metadata_local_v2(
        1,
        &base_locals,
        &[Block {
            statements: vec![
                fake_assign.clone(),
                Statement::AssignPlace {
                    place: Place {
                        local: 0,
                        projection: vec![PlaceElem::Deref],
                    },
                    value: Rvalue::Unary {
                        op: UnOp::PtrMetadata,
                        operand: Operand::MovePlace { place: p2 },
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        2,
    ));
    assert!(!is_fake_ptr_metadata_local_v2(
        1,
        &base_locals,
        &[Block {
            statements: vec![
                fake_assign.clone(),
                Statement::Assign {
                    local: 0,
                    value: proj_ptr_meta.clone(),
                },
            ],
            terminator: Terminator::Ret,
        }],
        2,
    ));
    assert!(!is_fake_ptr_metadata_local_v2(
        1,
        &base_locals,
        &[Block {
            statements: vec![
                fake_assign.clone(),
                Statement::AssignPlace {
                    place: Place {
                        local: 0,
                        projection: vec![PlaceElem::Deref],
                    },
                    value: proj_ptr_meta,
                },
            ],
            terminator: Terminator::Ret,
        }],
        2,
    ));
    assert!(!is_fake_ptr_metadata_local_v2(
        1,
        &base_locals,
        &[Block {
            statements: vec![
                fake_assign.clone(),
                Statement::AssignPlace {
                    place: p2_deref.clone(),
                    value: Rvalue::Use {
                        operand: c0.clone(),
                        with_retag: false,
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        2,
    ));
    assert!(!is_fake_ptr_metadata_local_v2(
        1,
        &base_locals,
        &[Block {
            statements: vec![
                fake_assign.clone(),
                Statement::Assign {
                    local: 0,
                    value: Rvalue::Repeat {
                        operand: Operand::Copy { local: 2 },
                        elem_ty: const_u8_ptr.clone(),
                        count: 2,
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        2,
    ));
    assert!(!is_fake_ptr_metadata_local_v2(
        1,
        &base_locals,
        &[Block {
            statements: vec![
                fake_assign.clone(),
                Statement::Assign {
                    local: 0,
                    value: Rvalue::AggregateArray {
                        elem_ty: const_u8_ptr,
                        elems: vec![c0.clone(), Operand::Copy { local: 2 }],
                    },
                },
            ],
            terminator: Terminator::Ret,
        }],
        2,
    ));
    assert!(!is_fake_ptr_metadata_local_v2(
        1,
        &base_locals,
        &[Block {
            statements: vec![
                fake_assign.clone(),
                Statement::PlaceMentionPlace {
                    place: p2_deref,
                },
            ],
            terminator: Terminator::Ret,
        }],
        2,
    ));
    assert!(!is_fake_ptr_metadata_local_v2(
        1,
        &base_locals,
        &[Block {
            statements: vec![fake_assign],
            terminator: Terminator::SysrootCall {
                op: sys_op,
                args: vec![Operand::Copy { local: 2 }, c0],
                dst: 0,
                target: Some(0),
                unwind: UnwindAction::Continue,
            },
        }],
        2,
    ));
}

#[test]
fn profile_v2_option_range_and_core_call_type_guards() {
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let range_ty = Ty::Range {
        elem: Box::new(usize_ty.clone()),
    };
    let opt_u64 = Ty::Option {
        elem: Box::new(u64_ty.clone()),
    };
    let opt_ref = Ty::Option {
        elem: Box::new(Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(u64_ty.clone()),
        }),
    };
    let opt_opt = Ty::Option {
        elem: Box::new(opt_u64.clone()),
    };
    assert!(range_ty.is_supported_v2_local());
    assert!(opt_u64.is_supported_v2_local());
    assert!(opt_u64.is_retag_noop());
    assert!(opt_ref.is_supported_v2_local());
    assert!(!opt_ref.is_retag_noop());
    assert!(!opt_opt.is_supported_v2_local());

    // Local tuples and `Range*` are supported, whereas pointee/slice
    // elements and `Option` payloads reject `#[repr(Rust)]` tuples (and
    // `OverflowPair`), `Range*`, and nested `Option<Option<_>>`.
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });
    let reordered_tuple = Ty::Tuple {
        fields: vec![u8_ty.clone(), u32_ty.clone(), u8_ty.clone()],
    };
    let overflow_pair = Ty::OverflowPair(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    assert!(reordered_tuple.is_supported_v2_local());
    assert!(overflow_pair.is_supported_v2_local());
    assert!(!reordered_tuple.is_sized_no_ref());
    assert!(!overflow_pair.is_sized_no_ref());
    assert!(!range_ty.is_sized_no_ref());

    let mut_opt_u64 = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(opt_u64.clone()),
    };
    assert!(mut_opt_u64.is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(reordered_tuple.clone()),
    }
    .is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(overflow_pair.clone()),
    }
    .is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(Ty::Tuple {
                fields: vec![u8_ty.clone(), u32_ty],
            }),
        }),
    }
    .is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(range_ty.clone()),
    }
    .is_supported_v2_local());
    assert!(!Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Option {
            elem: Box::new(Ty::Option {
                elem: Box::new(u8_ty),
            }),
        }),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(reordered_tuple),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(overflow_pair),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(range_ty),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(Ty::RangeFrom {
            elem: Box::new(usize_ty.clone()),
        }),
    }
    .is_supported_v2_local());
    assert!(!Ty::Option {
        elem: Box::new(Ty::RangeTo {
            elem: Box::new(usize_ty),
        }),
    }
    .is_supported_v2_local());

    // Downcast on Option must be variant 1 -> field 0 of inner type.
    let ok_body = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), opt_u64.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Downcast { variant_idx: 1 },
                                PlaceElem::Field {
                                    index: 0,
                                    ty: u64_ty.clone(),
                                },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::option_downcast".into(),
    );
    assert!(ok_body.is_ok(), "{ok_body:?}");

    let dangling_downcast = Body::try_new(
        1,
        false,
        vec![opt_u64.clone(), opt_u64],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Downcast { variant_idx: 1 }],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::dangling_downcast".into(),
    )
    .unwrap_err();
    assert!(dangling_downcast.contains("must be followed by field projection"));

    // Through a reference, a downcast may be read
    // (`Trusted.MirSemantics.projectMemoryPlaceV2`) but not written.
    let u32_int = IntTy { width: IntWidth::I32, signed: false };
    let u32_ty = Ty::Int(u32_int);
    let opt_u32 = Ty::Option { elem: Box::new(u32_ty.clone()) };
    let payload = Place {
        local: 1,
        projection: vec![
            PlaceElem::Deref,
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field { index: 0, ty: u32_ty.clone() },
        ],
    };
    let ref_to = |mutability| Ty::Ref { mutability, pointee: Box::new(opt_u32.clone()) };
    let read = Body::try_new(
        1,
        false,
        vec![u32_ty.clone(), ref_to(Mutability::Shared)],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace { place: payload.clone() },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::option_downcast_through_ref".into(),
    );
    assert!(read.is_ok(), "{read:?}");
    let write = Body::try_new(
        1,
        false,
        vec![Ty::Unit, ref_to(Mutability::Mut)],
        vec![Block {
            statements: vec![Statement::AssignPlace {
                place: payload,
                value: Rvalue::Use {
                    operand: Operand::Constant { ty: u32_ty.clone(), lit: ConstLit::Scalar { bits: 1 } },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::option_downcast_write_through_ref".into(),
    )
    .unwrap_err();
    assert!(write.contains("write through a downcast"), "{write}");

    // A downcast within a slice element is refused: `sliceElemAddrV2`
    // resolves element places without downcasts.
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let slice_elem = Body::try_new(
        2,
        false,
        vec![
            u32_ty.clone(),
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(opt_u32.clone()) }),
            },
            usize_ty,
        ],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Deref,
                                PlaceElem::Index { local: 2 },
                                PlaceElem::Downcast { variant_idx: 1 },
                                PlaceElem::Field { index: 0, ty: u32_ty.clone() },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::option_downcast_in_slice_element".into(),
    )
    .unwrap_err();
    assert!(slice_elem.contains("in-memory downcast"), "{slice_elem}");
}

#[test]
fn is_sized_and_place_projection_guards_cover_unsized_downcast_and_range() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let slice_u8 = Ty::Slice { elem: Box::new(u8_ty.clone()) };
    let ref_slice_u8 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(slice_u8.clone()),
    };
    let ptr_slice_u8 = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(slice_u8.clone()),
    };
    let opt_u64 = Ty::Option { elem: Box::new(u64_ty.clone()) };
    let range_usize = Ty::Range { elem: Box::new(usize_ty.clone()) };
    let range_u32 = Ty::Range { elem: Box::new(u32_ty.clone()) };

    // Ty::is_sized must return false on unsized slices and unsized
    // composite tuples, and true on sized references/pointers.
    assert!(!slice_u8.is_sized());
    assert!(!Ty::Tuple { fields: vec![u8_ty.clone(), slice_u8.clone()] }.is_sized());
    assert!(u8_ty.is_sized());
    assert!(ref_slice_u8.is_sized());
    assert!(ptr_slice_u8.is_sized());
    assert!(opt_u64.is_sized());
    assert!(range_usize.is_sized());

    // Unsized deref in a non-PtrMetadata place must fail closed via
    // is_sized.
    let unsized_deref = Body::try_new(
        1,
        false,
        vec![u8_ty.clone(), ref_slice_u8.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place { local: 1, projection: vec![PlaceElem::Deref] },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::unsized_deref".into(),
    )
    .unwrap_err();
    assert!(unsized_deref.contains("unsized deref"), "{unsized_deref}");

    // PtrAdd on an unsized slice pointee must fail closed via is_sized.
    let unsized_ptr_add = Body::try_new(
        2,
        false,
        vec![ptr_slice_u8.clone(), ptr_slice_u8.clone(), usize_ty.clone()],
        vec![Block {
            statements: vec![],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::PtrAdd {
                    mutability: Mutability::Shared,
                    pointee: slice_u8.clone(),
                },
                args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                dst: Place { local: 0, projection: vec![] },
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
        },
        Block {
            statements: vec![],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::unsized_ptr_add".into(),
    )
    .unwrap_err();
    assert!(unsized_ptr_add.contains("invalid CoreCall PtrAdd"), "{unsized_ptr_add}");

    // Downcast(1) on a non-Option type must fail closed.
    let non_opt_downcast = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), u64_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Downcast { variant_idx: 1 },
                                PlaceElem::Field { index: 0, ty: u64_ty.clone() },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::non_opt_downcast".into(),
    )
    .unwrap_err();
    assert!(non_opt_downcast.contains("unsupported downcast variant"), "{non_opt_downcast}");

    // Downcast(0) (None) on Option must fail closed.
    let none_downcast = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), opt_u64.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Downcast { variant_idx: 0 },
                                PlaceElem::Field { index: 0, ty: u64_ty.clone() },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::none_downcast".into(),
    )
    .unwrap_err();
    assert!(none_downcast.contains("unsupported downcast variant"), "{none_downcast}");

    // [Downcast(1), Field(1)] on Option must fail closed.
    let bad_downcast_field = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), opt_u64.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![
                                PlaceElem::Downcast { variant_idx: 1 },
                                PlaceElem::Field { index: 1, ty: u64_ty.clone() },
                            ],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::bad_downcast_field".into(),
    )
    .unwrap_err();
    assert!(bad_downcast_field.contains("unsupported downcast field"), "{bad_downcast_field}");

    // Positive Range<usize> .start (0) and .end (1) projections.
    for field_idx in [0usize, 1usize] {
        let ok_range = Body::try_new(
            1,
            false,
            vec![usize_ty.clone(), range_usize.clone()],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::CopyPlace {
                            place: Place {
                                local: 1,
                                projection: vec![PlaceElem::Field {
                                    index: field_idx,
                                    ty: usize_ty.clone(),
                                }],
                            },
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            format!("rust-path-v1::range_field_{field_idx}"),
        );
        assert!(ok_range.is_ok(), "field {field_idx}: {ok_range:?}");
    }

    // Out-of-bounds field 2 on Range<usize> must fail closed.
    let bad_range_idx = Body::try_new(
        1,
        false,
        vec![usize_ty.clone(), range_usize],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Field {
                                index: 2,
                                ty: usize_ty.clone(),
                            }],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::bad_range_idx".into(),
    )
    .unwrap_err();
    assert!(bad_range_idx.contains("unsupported field 2"), "{bad_range_idx}");

    // Field 0 on non-usize Range<u32> must fail closed.
    let bad_range_elem = Body::try_new(
        1,
        false,
        vec![u32_ty.clone(), range_u32],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place {
                            local: 1,
                            projection: vec![PlaceElem::Field {
                                index: 0,
                                ty: u32_ty.clone(),
                            }],
                        },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::bad_range_elem".into(),
    )
    .unwrap_err();
    assert!(
        bad_range_elem.contains("outside the Profile v2 type fragment"),
        "{bad_range_elem}"
    );
}

#[test]
fn v2_layout_covers_all_variants_and_rejects_non_zst_as_zero() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let u32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: false,
    });
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let u128_ty = Ty::Int(IntTy {
        width: IntWidth::I128,
        signed: false,
    });
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let isize_ty = IntTy {
        width: IntWidth::Isize,
        signed: true,
    };
    let zst_enum = Ty::Enum(
        EnumTy::try_new(11, isize_ty, EnumTagRepr::ZeroSized, vec![0]).unwrap(),
    );
    let u16_enum = Ty::Enum(
        EnumTy::try_new(
            12,
            isize_ty,
            EnumTagRepr::Scalar(IntTy {
                width: IntWidth::I16,
                signed: false,
            }),
            vec![0, 1],
        )
        .unwrap(),
    );

    assert_eq!(Ty::Bool.v2_layout(), Some((1, 0)));
    assert_eq!(Ty::Ordering.v2_layout(), Some((1, 0)));
    assert_eq!(u8_ty.v2_layout(), Some((1, 0)));
    assert_eq!(u16_ty.v2_layout(), Some((2, 1)));
    assert_eq!(u32_ty.v2_layout(), Some((4, 2)));
    assert_eq!(u64_ty.v2_layout(), Some((8, 3)));
    assert_eq!(usize_ty.v2_layout(), Some((8, 3)));
    assert_eq!(u128_ty.v2_layout(), Some((16, 4)));
    assert_eq!(Ty::Char.v2_layout(), Some((4, 2)));
    assert_eq!(Ty::Unit.v2_layout(), Some((0, 0)));
    assert_eq!(Ty::Never.v2_layout(), Some((0, 0)));
    assert_eq!(zst_enum.v2_layout(), Some((0, 0)));
    assert_eq!(u16_enum.v2_layout(), Some((2, 1)));
    assert_eq!(
        Ty::OverflowPair(IntTy {
            width: IntWidth::I32,
            signed: false
        })
        .v2_layout(),
        Some((8, 2))
    );
    assert_eq!(
        Ty::Array {
            elem: Box::new(u32_ty.clone()),
            len: 3
        }
        .v2_layout(),
        Some((12, 2))
    );
    assert_eq!(
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(u64_ty.clone())
        }
        .v2_layout(),
        Some((8, 3))
    );
    assert_eq!(
        Ty::Ref {
            mutability: Mutability::Mut,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        Some((16, 3))
    );
    assert_eq!(
        Ty::RawPtr {
            mutability: Mutability::Shared,
            pointee: Box::new(u64_ty.clone())
        }
        .v2_layout(),
        Some((8, 3))
    );
    assert_eq!(
        Ty::RawPtr {
            mutability: Mutability::Mut,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        Some((16, 3))
    );
    assert_eq!(
        Ty::RangeTo {
            elem: Box::new(usize_ty.clone())
        }
        .v2_layout(),
        Some((8, 3))
    );
    assert_eq!(
        Ty::RangeFrom {
            elem: Box::new(usize_ty.clone())
        }
        .v2_layout(),
        Some((8, 3))
    );
    assert_eq!(
        Ty::Range {
            elem: Box::new(usize_ty)
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Bool)
        }
        .v2_layout(),
        Some((1, 0))
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Unit)
        }
        .v2_layout(),
        Some((1, 0))
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(u64_ty.clone())
        }
        .v2_layout(),
        Some((16, 3))
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice {
                    elem: Box::new(u8_ty.clone())
                })
            })
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::RawPtr {
                mutability: Mutability::Shared,
                pointee: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Option {
            elem: Box::new(Ty::Option {
                elem: Box::new(u8_ty.clone())
            })
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Tuple {
            fields: vec![u8_ty.clone(), u64_ty]
        }
        .v2_layout(),
        None
    );
    assert_eq!(
        Ty::Slice {
            elem: Box::new(u8_ty)
        }
        .v2_layout(),
        None
    );
}

#[test]
fn profile_v2_validators_and_gating_reject_malformed_ir() {
    let u8_ity = IntTy {
        width: IntWidth::I8,
        signed: false,
    };
    let u64_ity = IntTy {
        width: IntWidth::I64,
        signed: false,
    };
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let isize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: true,
    });
    let u8_ty = Ty::Int(u8_ity);
    let u64_ty = Ty::Int(u64_ity);
    let range_usize = Ty::Range {
        elem: Box::new(usize_ty.clone()),
    };
    let opt_u64 = Ty::Option {
        elem: Box::new(u64_ty.clone()),
    };
    let mut_ref_u64 = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(u64_ty.clone()),
    };
    let enum_ty = Ty::Enum(
        EnumTy::try_new(
            404,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            EnumTagRepr::ZeroSized,
            vec![0],
        )
        .unwrap(),
    );

    // Positive and negative is_array_eq_elem_supported coverage.
    assert!(u8_ty.is_array_eq_elem_supported());
    assert!(Ty::Bool.is_array_eq_elem_supported());
    assert!(Ty::Char.is_array_eq_elem_supported());
    assert!(Ty::Ordering.is_array_eq_elem_supported());
    assert!(Ty::Unit.is_array_eq_elem_supported());
    assert!(Ty::Array {
        elem: Box::new(u8_ty.clone()),
        len: 2,
    }
    .is_array_eq_elem_supported());
    assert!(!Ty::Never.is_array_eq_elem_supported());
    assert!(!enum_ty.is_array_eq_elem_supported());
    assert!(!opt_u64.is_array_eq_elem_supported());
    assert!(!range_usize.is_array_eq_elem_supported());
    assert!(!mut_ref_u64.is_array_eq_elem_supported());

    // Ty::is_profile_v2 gates Range and Option.
    assert!(range_usize.is_profile_v2());
    assert!(opt_u64.is_profile_v2());
    assert!(!u64_ty.is_profile_v2());

    // AggregateRange: positive, wrong dst_ty, and half-ill-typed bounds.
    let agg_range_ok = Body::try_new(
        2,
        false,
        vec![range_usize.clone(), usize_ty.clone(), usize_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateRange {
                    elem_ty: usize_ty.clone(),
                    start: Operand::Copy { local: 1 },
                    end: Operand::Copy { local: 2 },
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::agg_range_ok".into(),
    )
    .unwrap();
    assert!(agg_range_ok.uses_profile_v2());

    let agg_range_bad_dst = Body::try_new(
        2,
        false,
        vec![usize_ty.clone(), usize_ty.clone(), usize_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateRange {
                    elem_ty: usize_ty.clone(),
                    start: Operand::Copy { local: 1 },
                    end: Operand::Copy { local: 2 },
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::agg_range_bad_dst".into(),
    )
    .unwrap_err();
    assert!(
        agg_range_bad_dst.contains("AggregateRange"),
        "{agg_range_bad_dst}"
    );

    let agg_range_bad_end = Body::try_new(
        2,
        false,
        vec![range_usize.clone(), usize_ty.clone(), u8_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateRange {
                    elem_ty: usize_ty.clone(),
                    start: Operand::Copy { local: 1 },
                    end: Operand::Copy { local: 2 },
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::agg_range_bad_end".into(),
    )
    .unwrap_err();
    assert!(
        agg_range_bad_end.contains("AggregateRange"),
        "{agg_range_bad_end}"
    );

    let agg_range_bad_start = Body::try_new(
        2,
        false,
        vec![range_usize.clone(), u8_ty.clone(), usize_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateRange {
                    elem_ty: usize_ty.clone(),
                    start: Operand::Copy { local: 1 },
                    end: Operand::Copy { local: 2 },
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::agg_range_bad_start".into(),
    )
    .unwrap_err();
    assert!(
        agg_range_bad_start.contains("AggregateRange"),
        "{agg_range_bad_start}"
    );

    // Option Discriminant: positive isize dst, negative non-isize dst.
    let opt_discr_ok = Body::try_new(
        1,
        false,
        vec![isize_ty.clone(), opt_u64.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Discriminant {
                    place: Place {
                        local: 1,
                        projection: vec![],
                    },
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::opt_discr_ok".into(),
    )
    .unwrap();
    assert!(opt_discr_ok.uses_profile_v2());

    let opt_discr_bad = Body::try_new(
        1,
        false,
        vec![u8_ty.clone(), opt_u64.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Discriminant {
                    place: Place {
                        local: 1,
                        projection: vec![],
                    },
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::opt_discr_bad".into(),
    )
    .unwrap_err();
    assert!(opt_discr_bad.contains("discriminant"), "{opt_discr_bad}");

    // NumOverflowingAdd/Sub: positive + negative r_ty/dst_ty/l_ty checks.
    for op in [
        CoreCallOp::NumOverflowingAdd(u64_ity),
        CoreCallOp::NumOverflowingSub(u64_ity),
    ] {
        let ovf_ok = Body::try_new(
            2,
            false,
            vec![Ty::OverflowPair(u64_ity), u64_ty.clone(), u64_ty.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op: op.clone(),
                        args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                        dst: Place {
                            local: 0,
                            projection: vec![],
                        },
                        target: Some(1),
                        unwind: UnwindAction::Unreachable,
                    },
                },
                Block {
                    statements: vec![],
                    terminator: Terminator::Ret,
                },
            ],
            "rust-path-v1::ovf_ok".into(),
        )
        .unwrap();
        assert!(ovf_ok.uses_profile_v2());

        // Valid l_ty + mismatched r_ty must still fail closed.
        let ovf_bad_rhs = Body::try_new(
            2,
            false,
            vec![Ty::OverflowPair(u64_ity), u64_ty.clone(), u8_ty.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op: op.clone(),
                        args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                        dst: Place {
                            local: 0,
                            projection: vec![],
                        },
                        target: Some(1),
                        unwind: UnwindAction::Unreachable,
                    },
                },
                Block {
                    statements: vec![],
                    terminator: Terminator::Ret,
                },
            ],
            "rust-path-v1::ovf_bad_rhs".into(),
        )
        .unwrap_err();
        assert!(ovf_bad_rhs.contains("invalid CoreCall"), "{ovf_bad_rhs}");

        // Valid l_ty + valid r_ty + wrong dst_ty must still fail closed.
        let ovf_bad_dst = Body::try_new(
            2,
            false,
            vec![u64_ty.clone(), u64_ty.clone(), u64_ty.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                        dst: Place {
                            local: 0,
                            projection: vec![],
                        },
                        target: Some(1),
                        unwind: UnwindAction::Unreachable,
                    },
                },
                Block {
                    statements: vec![],
                    terminator: Terminator::Ret,
                },
            ],
            "rust-path-v1::ovf_bad_dst".into(),
        )
        .unwrap_err();
        assert!(ovf_bad_dst.contains("invalid CoreCall"), "{ovf_bad_dst}");
    }

    // CoreCallOp::MemReplace: positive and mismatched src_ty rejection.
    let mem_replace_ok = Body::try_new(
        2,
        false,
        vec![u64_ty.clone(), mut_ref_u64.clone(), u64_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::MemReplace { ty: u64_ty.clone() },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                    dst: Place {
                        local: 0,
                        projection: vec![],
                    },
                    target: Some(1),
                    unwind: UnwindAction::Unreachable,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::mem_replace_ok".into(),
    )
    .unwrap();
    assert!(mem_replace_ok.uses_profile_v2());

    let mem_replace_bad_src = Body::try_new(
        2,
        false,
        vec![u64_ty.clone(), mut_ref_u64, u8_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::MemReplace { ty: u64_ty.clone() },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                    dst: Place {
                        local: 0,
                        projection: vec![],
                    },
                    target: Some(1),
                    unwind: UnwindAction::Unreachable,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::mem_replace_bad_src".into(),
    )
    .unwrap_err();
    assert!(
        mem_replace_bad_src.contains("invalid CoreCall"),
        "{mem_replace_bad_src}"
    );

    // CoreCallOp::MemReplace of a `Vec<u8>`, which owns a heap buffer:
    // the source must be moved, and the moved operands and destination
    // must be distinct locals.
    let vec_u8 = Ty::Vec {
        elem: Box::new(u8_ty.clone()),
    };
    let mut_ref_vec = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(vec_u8.clone()),
    };
    let mem_replace_vec = |args: Vec<Operand>, dst: u32| {
        Body::try_new(
            2,
            false,
            vec![vec_u8.clone(), mut_ref_vec.clone(), vec_u8.clone()],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op: CoreCallOp::MemReplace { ty: vec_u8.clone() },
                        args,
                        dst: Place {
                            local: dst,
                            projection: vec![],
                        },
                        target: Some(1),
                        unwind: UnwindAction::Unreachable,
                    },
                },
                Block {
                    statements: vec![],
                    terminator: Terminator::Ret,
                },
            ],
            "rust-path-v1::mem_replace_vec".into(),
        )
    };
    mem_replace_vec(vec![Operand::Move { local: 1 }, Operand::Move { local: 2 }], 0).unwrap();
    let copied =
        mem_replace_vec(vec![Operand::Move { local: 1 }, Operand::Copy { local: 2 }], 0)
            .unwrap_err();
    assert!(copied.contains("requires a moved or constant source operand"), "{copied}");
    let aliased =
        mem_replace_vec(vec![Operand::Move { local: 1 }, Operand::Move { local: 2 }], 2)
            .unwrap_err();
    assert!(aliased.contains("aliases a Move operand"), "{aliased}");

    // Program::try_new admits intra-crate `Call`s and `core::num`
    // `SysrootCall`s in a Profile v2 program.
    let v1_callee = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), u64_ty.clone()],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 1 },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::v1_callee".into(),
    )
    .unwrap();
    let v1_caller = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), u64_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::Call {
                    callee: 0,
                    args: vec![Operand::Copy { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::v1_caller".into(),
    )
    .unwrap();
    let sysroot_caller = Body::try_new(
        1,
        false,
        vec![u64_ty.clone(), u64_ty.clone()],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::SysrootCall {
                    op: SysrootNumOp {
                        kind: SysrootNumKind::WrappingAdd,
                        ty: IntTy { width: IntWidth::I64, signed: false },
                    },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 1 }],
                    dst: 0,
                    target: Some(1),
                    unwind: UnwindAction::Continue,
                },
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::sysroot_caller".into(),
    )
    .unwrap();
    // Profile v2 admits intra-crate `Call`s.
    let with_call = Program::try_new(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        vec![v1_callee.clone(), v1_caller, agg_range_ok.clone()],
    )
    .unwrap();
    assert_eq!(with_call.mir_profile_version(), 2);
    // It admits `core::num` sysroot calls too.
    let with_sysroot_call = Program::try_new(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        vec![v1_callee, sysroot_caller, agg_range_ok],
    )
    .unwrap();
    assert_eq!(with_sysroot_call.mir_profile_version(), 2);

    // `Rvalue::AggregateOption` validation: valid None/Some, bad dst,
    // mismatched Some payload, and invalid variant/payload combinations.
    let opt_u64_ty = Ty::Option {
        elem: Box::new(u64_ty.clone()),
    };
    let opt_u8_ty = Ty::Option {
        elem: Box::new(u8_ty.clone()),
    };
    let u32_ity = IntTy {
        width: IntWidth::I32,
        signed: false,
    };
    let u32_ty = Ty::Int(u32_ity);
    let i32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: true,
    });
    let i64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: true,
    });
    let check_agg_opt = |locals: Vec<Ty>, arg_count: usize, value: Rvalue| {
        Body::try_new(
            arg_count,
            false,
            locals,
            vec![Block {
                statements: vec![Statement::Assign { local: 0, value }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::agg_opt_check".into(),
        )
    };
    assert!(
        check_agg_opt(
            vec![opt_u64_ty.clone()],
            0,
            Rvalue::AggregateOption {
                variant_idx: 0,
                inner_ty: u64_ty.clone(),
                payload: None,
            },
        )
        .is_ok()
    );
    assert!(
        check_agg_opt(
            vec![opt_u64_ty.clone(), u64_ty.clone()],
            1,
            Rvalue::AggregateOption {
                variant_idx: 1,
                inner_ty: u64_ty.clone(),
                payload: Some(Box::new(Operand::Copy { local: 1 })),
            },
        )
        .is_ok()
    );
    let agg_opt_bad_dst = check_agg_opt(
        vec![opt_u8_ty],
        0,
        Rvalue::AggregateOption {
            variant_idx: 0,
            inner_ty: u64_ty.clone(),
            payload: None,
        },
    )
    .unwrap_err();
    assert!(
        agg_opt_bad_dst.contains("AggregateOption requires Option<inner_ty> destination"),
        "{agg_opt_bad_dst}"
    );
    let agg_opt_bad_some_ty = check_agg_opt(
        vec![opt_u64_ty.clone(), u8_ty.clone()],
        1,
        Rvalue::AggregateOption {
            variant_idx: 1,
            inner_ty: u64_ty.clone(),
            payload: Some(Box::new(Operand::Copy { local: 1 })),
        },
    )
    .unwrap_err();
    assert!(
        agg_opt_bad_some_ty.contains("AggregateOption Some payload type mismatch"),
        "{agg_opt_bad_some_ty}"
    );
    for (variant_idx, payload) in [
        (0, Some(Box::new(Operand::Copy { local: 1 }))),
        (1, None),
        (2, None),
    ] {
        let err = check_agg_opt(
            vec![opt_u64_ty.clone(), u64_ty.clone()],
            1,
            Rvalue::AggregateOption {
                variant_idx,
                inner_ty: u64_ty.clone(),
                payload,
            },
        )
        .unwrap_err();
        assert!(
            err.contains("invalid AggregateOption variant/payload"),
            "variant={variant_idx}: {err}"
        );
    }

    // `NumWrappingShl`, `NumWrappingShr`, and `NumLeadingZeros` operand and
    // destination type guards (positive + every individual mismatch).
    let check_core_call = |locals: Vec<Ty>, arg_count: usize, op: CoreCallOp, args: Vec<Operand>| {
        Body::try_new(
            arg_count,
            false,
            locals,
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args,
                        dst: Place {
                            local: 0,
                            projection: vec![],
                        },
                        target: Some(1),
                        unwind: UnwindAction::Unreachable,
                    },
                },
                Block {
                    statements: vec![],
                    terminator: Terminator::Ret,
                },
            ],
            "rust-path-v1::core_call_check".into(),
        )
    };
    for op in [
        CoreCallOp::NumWrappingShl(u64_ity),
        CoreCallOp::NumWrappingShr(u64_ity),
    ] {
        assert!(
            check_core_call(
                vec![u64_ty.clone(), u64_ty.clone(), u32_ty.clone()],
                2,
                op.clone(),
                vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
            )
            .is_ok()
        );
        for (label, locals) in [
            ("bad_l_ty", vec![u64_ty.clone(), u8_ty.clone(), u32_ty.clone()]),
            ("bad_r_ty_width", vec![u64_ty.clone(), u64_ty.clone(), u64_ty.clone()]),
            ("bad_r_ty_sign", vec![u64_ty.clone(), u64_ty.clone(), i32_ty.clone()]),
            ("bad_dst_width", vec![u32_ty.clone(), u64_ty.clone(), u32_ty.clone()]),
            ("bad_dst_sign", vec![i64_ty.clone(), u64_ty.clone(), u32_ty.clone()]),
        ] {
            let err = check_core_call(
                locals,
                2,
                op.clone(),
                vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
            )
            .unwrap_err();
            assert!(err.contains("invalid CoreCall"), "{label}: {err}");
        }
    }
    assert!(
        check_core_call(
            vec![u32_ty.clone(), u64_ty.clone()],
            1,
            CoreCallOp::NumLeadingZeros(u64_ity),
            vec![Operand::Copy { local: 1 }],
        )
        .is_ok()
    );
    for (label, locals) in [
        ("lz_bad_l_ty", vec![u32_ty.clone(), u8_ty.clone()]),
        ("lz_bad_dst_width", vec![u64_ty.clone(), u64_ty.clone()]),
        ("lz_bad_dst_sign", vec![i32_ty, u64_ty.clone()]),
    ] {
        let err = check_core_call(
            locals,
            1,
            CoreCallOp::NumLeadingZeros(u64_ity),
            vec![Operand::Copy { local: 1 }],
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall"), "{label}: {err}");
    }

    // `CoreCallOp::{SliceSplitAt, NumIsMultipleOf, OptionIsSome, OptionIsNone}`
    // signature checks (positive + negative cases).
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let slice_u8_shared = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    let slice_u8_mut = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    let slice_u32_shared = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u32_ty.clone()),
        }),
    };
    let split_shared_dst = Ty::Tuple {
        fields: vec![slice_u8_shared.clone(), slice_u8_shared.clone()],
    };
    let split_mut_dst = Ty::Tuple {
        fields: vec![slice_u8_mut.clone(), slice_u8_mut.clone()],
    };
    assert!(
        check_core_call(
            vec![
                split_shared_dst.clone(),
                slice_u8_shared.clone(),
                usize_ty.clone(),
            ],
            2,
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    assert!(
        check_core_call(
            vec![split_mut_dst.clone(), slice_u8_mut.clone(), usize_ty.clone()],
            2,
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Mut,
                elem: u8_ty.clone(),
            },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    for (label, locals, op) in [
        (
            "split_at_bad_mid_ty_with_valid_dst",
            vec![
                split_shared_dst.clone(),
                slice_u8_shared.clone(),
                u32_ty.clone(),
            ],
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
        ),
        (
            "split_at_bad_elem_with_valid_dst",
            vec![
                split_shared_dst.clone(),
                slice_u32_shared.clone(),
                usize_ty.clone(),
            ],
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
        ),
        (
            "split_at_bad_mut_with_valid_dst",
            vec![
                split_shared_dst.clone(),
                slice_u8_mut.clone(),
                usize_ty.clone(),
            ],
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
        ),
        (
            "split_at_bad_dst_ty",
            vec![
                split_mut_dst,
                slice_u8_shared.clone(),
                usize_ty.clone(),
            ],
            CoreCallOp::SliceSplitAt {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
        ),
    ] {
        let err = check_core_call(
            locals,
            2,
            op,
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall"), "{label}: {err}");
    }

    // `CoreCallOp::SliceIndexRangeFrom` checks the input mutability and
    // element against the destination, not just the destination.
    let range_from_usize = Ty::RangeFrom {
        elem: Box::new(usize_ty.clone()),
    };
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let slice_u16_shared = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u16_ty.clone()),
        }),
    };
    assert!(
        check_core_call(
            vec![
                slice_u8_shared.clone(),
                slice_u8_shared.clone(),
                range_from_usize.clone(),
            ],
            2,
            CoreCallOp::SliceIndexRangeFrom {
                mutability: Mutability::Shared,
                elem: u8_ty.clone(),
            },
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    for (label, locals, op) in [
        (
            "range_from_shared_to_mut",
            vec![
                slice_u8_mut.clone(),
                slice_u8_shared.clone(),
                range_from_usize.clone(),
            ],
            CoreCallOp::SliceIndexRangeFrom {
                mutability: Mutability::Mut,
                elem: u8_ty.clone(),
            },
        ),
        (
            "range_from_elem_mismatch",
            vec![
                slice_u16_shared.clone(),
                slice_u8_shared.clone(),
                range_from_usize.clone(),
            ],
            CoreCallOp::SliceIndexRangeFrom {
                mutability: Mutability::Shared,
                elem: u16_ty.clone(),
            },
        ),
    ] {
        let err = check_core_call(
            locals,
            2,
            op,
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall"), "{label}: {err}");
    }

    // `CoreCallOp::{NumCheckedAdd, NumCheckedMul, NumCheckedSub}` admit
    // `Option<T>` results over matching operands only.
    let u8_ity = IntTy {
        width: IntWidth::I8,
        signed: false,
    };
    let opt_u8_ty = Ty::Option {
        elem: Box::new(u8_ty.clone()),
    };
    for op in [
        CoreCallOp::NumCheckedAdd(u8_ity),
        CoreCallOp::NumCheckedMul(u8_ity),
        CoreCallOp::NumCheckedSub(u8_ity),
    ] {
        assert!(
            check_core_call(
                vec![opt_u8_ty.clone(), u8_ty.clone(), u8_ty.clone()],
                2,
                op.clone(),
                vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
            )
            .is_ok(),
            "{op:?}"
        );
        for (label, locals) in [
            (
                "checked_bad_dst",
                vec![u8_ty.clone(), u8_ty.clone(), u8_ty.clone()],
            ),
            (
                "checked_bad_rhs",
                vec![opt_u8_ty.clone(), u8_ty.clone(), u32_ty.clone()],
            ),
        ] {
            let err = check_core_call(
                locals,
                2,
                op.clone(),
                vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
            )
            .unwrap_err();
            assert!(err.contains("invalid CoreCall"), "{label} {op:?}: {err}");
        }
    }

    let i64_ity = IntTy {
        width: IntWidth::I64,
        signed: true,
    };
    let i64_ty = Ty::Int(i64_ity);
    assert!(
        check_core_call(
            vec![Ty::Bool, u64_ty.clone(), u64_ty.clone()],
            2,
            CoreCallOp::NumIsMultipleOf(u64_ity),
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .is_ok()
    );
    for (label, locals, op) in [
        (
            "is_multiple_of_bad_r_ty_width",
            vec![Ty::Bool, u64_ty.clone(), u32_ty.clone()],
            CoreCallOp::NumIsMultipleOf(u64_ity),
        ),
        (
            "is_multiple_of_bad_r_ty_sign",
            vec![Ty::Bool, u64_ty.clone(), i64_ty.clone()],
            CoreCallOp::NumIsMultipleOf(u64_ity),
        ),
        (
            "is_multiple_of_bad_l_ty",
            vec![Ty::Bool, u32_ty.clone(), u64_ty.clone()],
            CoreCallOp::NumIsMultipleOf(u64_ity),
        ),
        (
            "is_multiple_of_signed_rejected",
            vec![Ty::Bool, i64_ty.clone(), i64_ty],
            CoreCallOp::NumIsMultipleOf(i64_ity),
        ),
        (
            "is_multiple_of_bad_dst_ty",
            vec![u64_ty.clone(), u64_ty.clone(), u64_ty.clone()],
            CoreCallOp::NumIsMultipleOf(u64_ity),
        ),
    ] {
        let err = check_core_call(
            locals,
            2,
            op,
            vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall"), "{label}: {err}");
    }

    let ref_opt_u32 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Option {
            elem: Box::new(u32_ty.clone()),
        }),
    };
    let ref_opt_u64 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Option {
            elem: Box::new(u64_ty.clone()),
        }),
    };
    let ref_u32 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u32_ty.clone()),
    };
    for op_ctor in [
        |t| CoreCallOp::OptionIsSome { inner: t },
        |t| CoreCallOp::OptionIsNone { inner: t },
    ] {
        assert!(
            check_core_call(
                vec![Ty::Bool, ref_opt_u32.clone()],
                1,
                op_ctor(u32_ty.clone()),
                vec![Operand::Copy { local: 1 }],
            )
            .is_ok()
        );
        for (label, locals, op) in [
            (
                "opt_pred_mismatched_inner",
                vec![Ty::Bool, ref_opt_u64.clone()],
                op_ctor(u32_ty.clone()),
            ),
            (
                "opt_pred_non_option_pointee",
                vec![Ty::Bool, ref_u32.clone()],
                op_ctor(u32_ty.clone()),
            ),
            (
                "opt_pred_bad_dst_ty",
                vec![u32_ty.clone(), ref_opt_u32.clone()],
                op_ctor(u32_ty.clone()),
            ),
        ] {
            let err = check_core_call(locals, 1, op, vec![Operand::Copy { local: 1 }])
                .unwrap_err();
            assert!(err.contains("invalid CoreCall"), "{label}: {err}");
        }
    }

    // `check_place` rejects post-field, post-downcast, and nested `Deref`.
    let ref_u8_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty.clone()),
    };
    let mut_ref_u8_ty = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty.clone()),
    };
    let tuple_ref_u8 = Ty::Tuple {
        fields: vec![ref_u8_ty.clone(), u8_ty.clone()],
    };
    let tuple_mut_ref_u8 = Ty::Tuple {
        fields: vec![mut_ref_u8_ty.clone(), u8_ty.clone()],
    };
    let opt_ref_u8 = Ty::Option {
        elem: Box::new(ref_u8_ty.clone()),
    };
    for (label, arg_ty, projection) in [
        (
            "post_field_deref",
            tuple_ref_u8,
            vec![
                PlaceElem::Field {
                    index: 0,
                    ty: ref_u8_ty.clone(),
                },
                PlaceElem::Deref,
            ],
        ),
        (
            "post_downcast_field_deref",
            opt_ref_u8,
            vec![
                PlaceElem::Downcast { variant_idx: 1 },
                PlaceElem::Field {
                    index: 0,
                    ty: ref_u8_ty.clone(),
                },
                PlaceElem::Deref,
            ],
        ),
        (
            "nested_deref",
            ref_u8_ty,
            vec![PlaceElem::Deref, PlaceElem::Deref],
        ),
    ] {
        let err = Body::try_new(
            1,
            false,
            vec![u8_ty.clone(), arg_ty],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::CopyPlace {
                            place: Place {
                                local: 1,
                                projection,
                            },
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::bad_deref_read".into(),
        )
        .unwrap_err();
        assert!(
            err.contains("nested or post-field deref projections are unsupported"),
            "{label}: {err}"
        );
    }
    let post_field_write_err = Body::try_new(
        2,
        false,
        vec![Ty::Unit, tuple_mut_ref_u8, u8_ty.clone()],
        vec![Block {
            statements: vec![Statement::AssignPlace {
                place: Place {
                    local: 1,
                    projection: vec![
                        PlaceElem::Field {
                            index: 0,
                            ty: mut_ref_u8_ty,
                        },
                        PlaceElem::Deref,
                    ],
                },
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 2 },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::bad_deref_write".into(),
    )
    .unwrap_err();
    assert!(
        post_field_write_err.contains("nested or post-field deref projections are unsupported"),
        "{post_field_write_err}"
    );

    // `check_place` admits a read through a post-deref `Downcast`, which
    // `Trusted.MirSemantics.projectMemoryPlaceV2` models, and rejects a
    // nested `Downcast`.
    let opt_u8 = Ty::Option {
        elem: Box::new(u8_ty.clone()),
    };
    let ref_opt_u8 = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(opt_u8.clone()),
    };
    for (label, arg_ty, projection, refused) in [
        (
            "post_deref_downcast_read",
            ref_opt_u8,
            vec![
                PlaceElem::Deref,
                PlaceElem::Downcast { variant_idx: 1 },
                PlaceElem::Field {
                    index: 0,
                    ty: u8_ty.clone(),
                },
            ],
            false,
        ),
        (
            "nested_downcast",
            opt_u8,
            vec![
                PlaceElem::Downcast { variant_idx: 1 },
                PlaceElem::Downcast { variant_idx: 1 },
                PlaceElem::Field {
                    index: 0,
                    ty: u8_ty.clone(),
                },
            ],
            true,
        ),
    ] {
        let result = Body::try_new(
            1,
            false,
            vec![u8_ty.clone(), arg_ty],
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Use {
                        operand: Operand::CopyPlace {
                            place: Place {
                                local: 1,
                                projection,
                            },
                        },
                        with_retag: false,
                    },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::downcast_read".into(),
        );
        if refused {
            let err = result.unwrap_err();
            assert!(err.contains("nested downcast projections"), "{label}: {err}");
        } else {
            assert!(result.is_ok(), "{label}: {result:?}");
        }
    }
}

#[test]
fn core_panic_ops_validate_diverging_signatures() {
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let str_ref_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Str),
    };
    let valid_str_arg = Operand::Constant {
        ty: str_ref_ty.clone(),
        lit: ConstLit::RodataRef {
            bytes: vec![
                RodataByte::Init { byte: b'o' },
                RodataByte::Init { byte: b'k' },
            ],
            align_log2: 0,
            offset_bytes: 0,
            slice_len: Some(2),
        },
    };
    let never_dst = Place {
        local: 1,
        projection: vec![],
    };
    let unit_dst = Place {
        local: 0,
        projection: vec![],
    };

    // Valid `PanicAbort`: 1 `&str` rodata arg, `dst: !`, `target: None`.
    assert!(
        Body::try_new(
            0,
            false,
            vec![Ty::Unit, Ty::Never],
            vec![Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::PanicAbort,
                    args: vec![valid_str_arg.clone()],
                    dst: never_dst.clone(),
                    target: None,
                    unwind: UnwindAction::Unreachable,
                },
            }],
            "rust-path-v1::panic_abort_ok".into(),
        )
        .is_ok()
    );

    // `PanicAbort` with `target: Some(_)` reaches the diverging target
    // guard ("diverging panic CoreCall PanicAbort must not have a return
    // target").
    let target_err = Body::try_new(
        0,
        false,
        vec![Ty::Unit, Ty::Never],
        vec![Block {
            statements: vec![],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::PanicAbort,
                args: vec![valid_str_arg.clone()],
                dst: never_dst.clone(),
                target: Some(0),
                unwind: UnwindAction::Unreachable,
            },
        }],
        "rust-path-v1::panic_abort_bad_target".into(),
    )
    .unwrap_err();
    assert!(
        target_err
            .contains("diverging panic CoreCall PanicAbort must not have a return target"),
        "{target_err}"
    );

    // `PanicAbort` rejects 0 args, 2 args, non-`&str` args, and non-`!`
    // destinations (killing every guard clause).
    for bad_args in [
        vec![],
        vec![valid_str_arg.clone(), valid_str_arg.clone()],
        vec![Operand::Constant {
            ty: usize_ty.clone(),
            lit: ConstLit::Scalar { bits: 3 },
        }],
        vec![Operand::Constant {
            ty: Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice {
                    elem: Box::new(u8_ty),
                }),
            },
            lit: ConstLit::RodataRef {
                bytes: vec![RodataByte::Init { byte: b'o' }],
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1),
            },
        }],
    ] {
        let err = Body::try_new(
            0,
            false,
            vec![Ty::Unit, Ty::Never],
            vec![Block {
                statements: vec![],
                terminator: Terminator::CoreCall {
                    op: CoreCallOp::PanicAbort,
                    args: bad_args,
                    dst: never_dst.clone(),
                    target: None,
                    unwind: UnwindAction::Unreachable,
                },
            }],
            "rust-path-v1::panic_abort_bad_args".into(),
        )
        .unwrap_err();
        assert!(err.contains("invalid CoreCall PanicAbort"), "{err}");
    }
    let dst_err = Body::try_new(
        0,
        false,
        vec![Ty::Unit, Ty::Never],
        vec![Block {
            statements: vec![],
            terminator: Terminator::CoreCall {
                op: CoreCallOp::PanicAbort,
                args: vec![valid_str_arg],
                dst: unit_dst,
                target: None,
                unwind: UnwindAction::Unreachable,
            },
        }],
        "rust-path-v1::panic_abort_bad_dst".into(),
    )
    .unwrap_err();
    assert!(dst_err.contains("invalid CoreCall PanicAbort"), "{dst_err}");

    // `validate_constant` enforces UTF-8, initialization, bounds,
    // alignment, and shared-reference-only invariants on `&str` rodata
    // constants.
    let hello_bytes: Vec<RodataByte> =
        b"hello".iter().map(|&byte| RodataByte::Init { byte }).collect();
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(5),
            },
        )
        .is_ok()
    );
    // Valid interior and exact-end subslices
    // (`offset_bytes + len <= bytes.len()`), plus maximum allowed
    // `align_log2 == 29`.
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 29,
                offset_bytes: 1,
                slice_len: Some(3),
            },
        )
        .is_ok()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 2,
                slice_len: Some(3),
            },
        )
        .is_ok()
    );
    // Out-of-bounds subslice (`offset_bytes + len > bytes.len()`), `usize`
    // addition overflow, excessive alignment (`align_log2 > 29`), excessive
    // `len >= 2^63`, missing `slice_len`, and `&mut str` must fail closed
    // without panicking.
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 3,
                slice_len: Some(3),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: usize::MAX,
                slice_len: Some(1),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 30,
                offset_bytes: 0,
                slice_len: Some(5),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1usize << 63),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: hello_bytes.clone(),
                align_log2: 0,
                offset_bytes: 0,
                slice_len: None,
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &Ty::Ref {
                mutability: Mutability::Mut,
                pointee: Box::new(Ty::Str),
            },
            &ConstLit::RodataRef {
                bytes: hello_bytes,
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(5),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: vec![RodataByte::Init { byte: 0xff }],
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &str_ref_ty,
            &ConstLit::RodataRef {
                bytes: vec![RodataByte::Uninit],
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1),
            },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &Ty::RawPtr {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Str),
            },
            &ConstLit::RodataRef {
                bytes: vec![RodataByte::Init { byte: b'a' }],
                align_log2: 0,
                offset_bytes: 0,
                slice_len: Some(1),
            },
        )
        .is_err()
    );

    // `Ty::Str` and `&str` predicates (`is_sized`,
    // `is_array_eq_elem_supported`, `v2_layout`, `is_supported_v2_local`,
    // `is_profile_v2`).
    let mut_str_ref_ty = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Str),
    };
    let const_str_ptr_ty = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Str),
    };
    let mut_str_ptr_ty = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Str),
    };
    assert!(!Ty::Str.is_sized());
    assert!(!Ty::Str.is_array_eq_elem_supported());
    assert_eq!(Ty::Str.v2_layout(), None);
    assert!(!Ty::Str.is_supported_v2_local());
    assert!(Ty::Str.is_profile_v2());
    assert!(str_ref_ty.is_sized());
    assert!(!str_ref_ty.is_array_eq_elem_supported());
    assert_eq!(str_ref_ty.v2_layout(), Some((16, 3)));
    assert!(str_ref_ty.is_supported_v2_local());
    assert!(str_ref_ty.is_profile_v2());
    assert!(mut_str_ref_ty.is_sized());
    assert_eq!(mut_str_ref_ty.v2_layout(), Some((16, 3)));
    assert!(!mut_str_ref_ty.is_supported_v2_local());
    assert!(!const_str_ptr_ty.is_supported_v2_local());
    assert!(!mut_str_ptr_ty.is_supported_v2_local());

    // `check_unary_types` for `UnOp::PtrMetadata` across shared/mut `&str`,
    // raw `str` pointers, slice references/pointers, and sized pointers.
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let u8_slice_ty = Ty::Slice {
        elem: Box::new(u8_ty.clone()),
    };
    assert!(check_unary_types(UnOp::PtrMetadata, &str_ref_ty, &usize_ty).is_ok());
    assert!(check_unary_types(UnOp::PtrMetadata, &str_ref_ty, &u64_ty).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &str_ref_ty, &Ty::Unit).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &mut_str_ref_ty, &usize_ty).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &mut_str_ref_ty, &Ty::Unit).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &const_str_ptr_ty, &usize_ty).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &const_str_ptr_ty, &Ty::Unit).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &mut_str_ptr_ty, &usize_ty).is_err());
    assert!(check_unary_types(UnOp::PtrMetadata, &Ty::Str, &usize_ty).is_err());
    for mutability in [Mutability::Shared, Mutability::Mut] {
        let slice_ref = Ty::Ref {
            mutability,
            pointee: Box::new(u8_slice_ty.clone()),
        };
        let slice_ptr = Ty::RawPtr {
            mutability,
            pointee: Box::new(u8_slice_ty.clone()),
        };
        let sized_ref = Ty::Ref {
            mutability,
            pointee: Box::new(u8_ty.clone()),
        };
        let sized_ptr = Ty::RawPtr {
            mutability,
            pointee: Box::new(u8_ty.clone()),
        };
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ref, &usize_ty).is_ok());
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ref, &Ty::Unit).is_err());
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ptr, &usize_ty).is_ok());
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ptr, &u64_ty).is_err());
        assert!(check_unary_types(UnOp::PtrMetadata, &slice_ptr, &Ty::Unit).is_err());
        assert!(check_unary_types(UnOp::PtrMetadata, &sized_ref, &Ty::Unit).is_ok());
        assert!(check_unary_types(UnOp::PtrMetadata, &sized_ref, &usize_ty).is_err());
        assert!(check_unary_types(UnOp::PtrMetadata, &sized_ptr, &Ty::Unit).is_ok());
        assert!(check_unary_types(UnOp::PtrMetadata, &sized_ptr, &usize_ty).is_err());
    }

    // `Body::uses_profile_v2` `Assert` narrowing: primitive Profile v1
    // `AssertKind`s stay in Profile v1, while optional overflow kinds
    // route to Profile v2.
    let mk_assert_body = |cond: Operand, msg: AssertKind| {
        Body::try_new(
            0,
            false,
            vec![Ty::Unit, Ty::Bool],
            vec![
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::Assert {
                        cond,
                        expected: true,
                        msg,
                        target: 1,
                        unwind: UnwindAction::Continue,
                    },
                },
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::Ret,
                },
            ],
            "rust-path-v1::assert_profile_routing".into(),
        )
        .unwrap()
    };
    let v1_bool_cond = Operand::Copy { local: 1 };
    for v1_msg in [
        AssertKind::DivByZero,
        AssertKind::RemByZero,
        AssertKind::Overflow { op: BinOp::Div },
        AssertKind::Overflow { op: BinOp::Rem },
        AssertKind::BoundsCheck,
        AssertKind::MisalignedPtrDeref,
        AssertKind::NullPtrDeref,
    ] {
        assert!(
            !mk_assert_body(v1_bool_cond.clone(), v1_msg).uses_profile_v2(),
            "expected Profile v1 for {v1_msg:?}"
        );
    }
    for v2_msg in [
        AssertKind::Overflow { op: BinOp::Add },
        AssertKind::Overflow { op: BinOp::Sub },
        AssertKind::Overflow { op: BinOp::Mul },
        AssertKind::Overflow { op: BinOp::Shl },
        AssertKind::Overflow { op: BinOp::Shr },
        AssertKind::OverflowNeg,
    ] {
        assert!(
            mk_assert_body(v1_bool_cond.clone(), v2_msg).uses_profile_v2(),
            "expected Profile v2 for {v2_msg:?}"
        );
    }
}

#[test]
fn is_owned_data_admits_handles_and_refuses_pointers_and_overflow_pairs() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let boxed = || Box::new(u8_ty.clone());
    for ty in [
        u8_ty.clone(),
        Ty::Bool,
        Ty::Char,
        Ty::Unit,
        Ty::Array {
            elem: boxed(),
            len: 2,
        },
        Ty::Vec { elem: boxed() },
        Ty::Box { pointee: boxed() },
        Ty::Box {
            pointee: Box::new(Ty::Slice { elem: boxed() }),
        },
        Ty::Option {
            elem: Box::new(Ty::Box { pointee: boxed() }),
        },
        // `Option` of plain sized data has its `rustc` layout.
        Ty::Option { elem: boxed() },
    ] {
        assert!(ty.is_owned_data(), "{ty:?}");
    }
    for ty in [
        Ty::OverflowPair(IntTy {
            width: IntWidth::I8,
            signed: false,
        }),
        Ty::Tuple {
            fields: vec![u8_ty.clone(), Ty::Bool],
        },
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: boxed(),
        },
        Ty::RawPtr {
            mutability: Mutability::Mut,
            pointee: boxed(),
        },
        Ty::Slice { elem: boxed() },
        Ty::Option {
            elem: Box::new(Ty::Ref {
                mutability: Mutability::Shared,
                pointee: boxed(),
            }),
        },
        Ty::Vec {
            elem: Box::new(Ty::RawPtr {
                mutability: Mutability::Shared,
                pointee: boxed(),
            }),
        },
    ] {
        assert!(!ty.is_owned_data(), "{ty:?}");
    }
}

#[test]
fn box_and_vec_core_calls_and_box_as_ref_reject_mismatched_types() {
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let shared_ref = |pointee: &Ty| Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(pointee.clone()),
    };
    let box_of = |pointee: &Ty| Ty::Box {
        pointee: Box::new(pointee.clone()),
    };
    let vec_u8 = Ty::Vec {
        elem: Box::new(u8_ty.clone()),
    };
    // Local 0 is the destination; locals 1.. are the arguments, in order.
    let call = |op: CoreCallOp, local_tys: Vec<Ty>| {
        let args = (1..local_tys.len() as u32)
            .map(|local| Operand::Copy { local })
            .collect();
        Body::try_new(
            local_tys.len() - 1,
            false,
            local_tys,
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args,
                        dst: Place {
                            local: 0,
                            projection: vec![],
                        },
                        target: Some(1),
                        unwind: UnwindAction::Unreachable,
                    },
                },
                Block {
                    statements: vec![],
                    terminator: Terminator::Ret,
                },
            ],
            "rust-path-v1::box_vec_core_call".into(),
        )
    };
    let assert_invalid = |op: CoreCallOp, local_tys: Vec<Ty>| {
        let err = call(op.clone(), local_tys.clone()).unwrap_err();
        assert!(
            err.contains("invalid CoreCall"),
            "{op:?} {local_tys:?}: {err}"
        );
    };

    // `VecLen` needs both a `&Vec<_>` argument and a `usize` destination.
    call(
        CoreCallOp::VecLen,
        vec![usize_ty.clone(), shared_ref(&vec_u8)],
    )
    .unwrap();
    assert_invalid(CoreCallOp::VecLen, vec![u8_ty.clone(), shared_ref(&vec_u8)]);
    assert_invalid(
        CoreCallOp::VecLen,
        vec![usize_ty.clone(), shared_ref(&u8_ty)],
    );

    // `BoxDeref` maps `&Box<T>` to `&T` for the same `T`.
    let ref_box_u8 = shared_ref(&box_of(&u8_ty));
    call(
        CoreCallOp::BoxDeref,
        vec![shared_ref(&u8_ty), ref_box_u8.clone()],
    )
    .unwrap();
    assert_invalid(
        CoreCallOp::BoxDeref,
        vec![shared_ref(&u16_ty), ref_box_u8.clone()],
    );
    assert_invalid(
        CoreCallOp::BoxDeref,
        vec![shared_ref(&u8_ty), shared_ref(&u8_ty)],
    );

    // `BoxClone` maps `&Box<T>` to `Box<T>` for the same `T`.
    call(
        CoreCallOp::BoxClone,
        vec![box_of(&u8_ty), ref_box_u8.clone()],
    )
    .unwrap();
    assert_invalid(CoreCallOp::BoxClone, vec![box_of(&u16_ty), ref_box_u8]);
    assert_invalid(
        CoreCallOp::BoxClone,
        vec![u8_ty.clone(), shared_ref(&u8_ty)],
    );

    // `BoxNew { pointee: T }` maps a `T` to `Box<T>`.
    let box_new_u8 = || CoreCallOp::BoxNew {
        pointee: u8_ty.clone(),
    };
    call(box_new_u8(), vec![box_of(&u8_ty), u8_ty.clone()]).unwrap();
    assert_invalid(box_new_u8(), vec![box_of(&u16_ty), u8_ty.clone()]);
    assert_invalid(box_new_u8(), vec![box_of(&u8_ty), u16_ty.clone()]);

    // `BoxAsRef` casts `Box<T>` to `&T` for the same `T`.
    check_cast_types(
        CastKind::BoxAsRef,
        &box_of(&u8_ty),
        &shared_ref(&u8_ty),
        &shared_ref(&u8_ty),
    )
    .unwrap();
    let err = check_cast_types(
        CastKind::BoxAsRef,
        &box_of(&u8_ty),
        &shared_ref(&u16_ty),
        &shared_ref(&u16_ty),
    )
    .unwrap_err();
    assert!(err.contains("unsupported cast"), "{err}");
}

/// `Body::profile_v2_trigger` routes a `Not`/`Neg` to Profile v2 exactly
/// when its operand needs Profile v2. `rustc` usually copies a tuple field
/// to a scalar temporary first, so the integration tests only see scalar
/// operands; this builds the projected-operand case directly.
#[test]
fn profile_v2_trigger_unary_follows_operand_profile() {
    let u32_ity = IntTy {
        width: IntWidth::I32,
        signed: false,
    };
    let unary_body = |locals: Vec<Ty>, op: UnOp, operand: Operand| {
        Body::try_new(
            1,
            false,
            locals,
            vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    value: Rvalue::Unary { op, operand },
                }],
                terminator: Terminator::Ret,
            }],
            "rust-path-v1::unary_profile_routing".into(),
        )
        .unwrap()
    };

    // Scalar operands stay in Profile v1.
    let not_scalar = unary_body(
        vec![Ty::Bool, Ty::Bool],
        UnOp::Not,
        Operand::Copy { local: 1 },
    );
    assert_eq!(not_scalar.profile_v2_trigger(), None);
    let i32_ty = Ty::Int(IntTy {
        width: IntWidth::I32,
        signed: true,
    });
    let neg_scalar = unary_body(
        vec![i32_ty.clone(), i32_ty],
        UnOp::Neg,
        Operand::Copy { local: 1 },
    );
    assert_eq!(neg_scalar.profile_v2_trigger(), None);

    // `!copy (_1.1)` on a Profile v1 `(u32, bool)` local: every local type
    // is Profile v1, so only the projected operand can select Profile v2.
    let not_field = unary_body(
        vec![Ty::Bool, Ty::OverflowPair(u32_ity)],
        UnOp::Not,
        Operand::CopyPlace {
            place: Place {
                local: 1,
                projection: vec![PlaceElem::Field {
                    index: 1,
                    ty: Ty::Bool,
                }],
            },
        },
    );
    assert!(!Ty::OverflowPair(u32_ity).is_profile_v2());
    let trigger = not_field
        .profile_v2_trigger()
        .expect("projected operand selects Profile v2");
    assert!(trigger.starts_with("bb0[0]: unary `Not` of "), "{trigger}");
}

fn u8_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::I8, signed: false })
}

fn u32_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::I32, signed: false })
}

fn usize_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::Isize, signed: false })
}

/// A struct type with layout id `id`, built directly so that tests can
/// form fields that `StructTy::try_new` would reject.
fn raw_struct(id: u32, size: usize, field_offsets: Vec<usize>, fields: Vec<Ty>) -> Ty {
    Ty::Struct(StructTy {
        layout: StructLayout { id, size, align_log2: 3, field_offsets },
        fields,
        synthetic: None,
    })
}

/// `struct Node { id: u64, parent: Option<Box<Node>> }` as layout id `7`.
fn rec_node(field_offsets: Vec<usize>) -> Ty {
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let parent = Ty::Option {
        elem: Box::new(Ty::Box { pointee: Box::new(Ty::RecSelf { id: 7 }) }),
    };
    Ty::RecAdt { id: 7, defn: Box::new(raw_struct(7, 16, field_offsets, vec![u64_ty, parent])) }
}

/// An array of owned data is owned data and a local type, mirroring
/// `Trusted.MirSemantics.isOwnedDataTyV2` and `isSupportedV2LocalTy`; an
/// array of references is neither.
#[test]
fn arrays_of_owned_data_are_owned_and_local() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let boxes = Ty::Array { elem: Box::new(Ty::Box { pointee: Box::new(u8_ty.clone()) }), len: 2 };
    assert!(boxes.is_owned_data());
    assert!(boxes.is_supported_v2_local());
    let nodes = Ty::Array { elem: Box::new(rec_node(vec![0, 8])), len: 10 };
    assert!(nodes.is_owned_data());
    assert!(nodes.is_supported_v2_local());
    let refs = Ty::Array {
        elem: Box::new(Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty) }),
        len: 2,
    };
    assert!(!refs.is_owned_data());
    assert!(!refs.is_supported_v2_local());
}

/// Only a dead local (neither the return place nor an argument, and
/// mentioned by nothing, not even a storage marker) whose type is outside
/// the local fragment or untranslatable gets `()`; a mentioned local, an
/// argument, the return place, and a dead local of a supported type keep
/// their translation, so validation still refuses the first three.
#[test]
fn dead_local_ty_erases_only_unmentioned_unsupported_locals() {
    let bool_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Bool) };
    // `&mut &bool` is outside the local fragment.
    let ref_ref = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(bool_ref.clone()) };
    assert!(!ref_ref.is_supported_v2_local());
    let bad = || Err::<Ty, String>("unsupported type: str".into());
    // Dead: erased whether the type is outside the fragment or fails.
    assert_eq!(dead_local_ty(3, 1, false, Ok(ref_ref.clone())), Ok(Ty::Unit));
    assert_eq!(dead_local_ty(3, 1, false, bad()), Ok(Ty::Unit));
    // Dead but supported: unchanged.
    assert_eq!(dead_local_ty(3, 1, false, Ok(bool_ref.clone())), Ok(bool_ref));
    // Mentioned (for example only by `StorageLive`): unchanged.
    assert_eq!(dead_local_ty(3, 1, true, Ok(ref_ref.clone())), Ok(ref_ref.clone()));
    assert_eq!(dead_local_ty(3, 1, true, bad()), bad());
    // The return place and arguments: unchanged even when unmentioned.
    assert_eq!(dead_local_ty(0, 1, false, Ok(ref_ref.clone())), Ok(ref_ref.clone()));
    assert_eq!(dead_local_ty(1, 1, false, Ok(ref_ref.clone())), Ok(ref_ref));
    assert_eq!(dead_local_ty(1, 1, false, bad()), bad());
}

/// Synthetic structs (tuples and monomorphized sysroot structs lowered to
/// `MirTy.struct_`) are keyed by canonical identity strings, skipped by
/// nominal `collect_struct_ids`, and checked by
/// `check_synthetic_struct_ids` against crate-local struct/enum ids and
/// against one another (including distinct synthetic types sharing a
/// layout and field list).
#[test]
fn synthetic_structs_are_keyed_and_checked_for_collisions() {
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let vec_u8 = Ty::Vec { elem: Box::new(u8_ty.clone()) };
    let a = StructTy::try_new_tuple(32, 3, vec![24, 0], vec![u64_ty.clone(), vec_u8.clone()])
        .unwrap();
    let a2 = StructTy::try_new_tuple(32, 3, vec![24, 0], vec![u64_ty.clone(), vec_u8.clone()])
        .unwrap();
    assert!(a.is_synthetic());
    assert_eq!(a, a2);
    let b = StructTy::try_new_tuple(32, 3, vec![0, 8], vec![u64_ty.clone(), vec_u8.clone()])
        .unwrap();
    assert_ne!(a.layout().id(), b.layout().id());
    let range_u64 = StructTy::try_new_synthetic(
        "anneal:adt:v1:core::ops::range::Range<u64>".into(),
        16,
        3,
        vec![0, 8],
        vec![u64_ty.clone(), u64_ty.clone()],
    )
    .unwrap();
    let range_to_u64 = StructTy::try_new_synthetic(
        "anneal:adt:v1:core::ops::range::RangeTo<u64>".into(),
        8,
        3,
        vec![0],
        vec![u64_ty.clone()],
    )
    .unwrap();
    let range_from_u64 = StructTy::try_new_synthetic(
        "anneal:adt:v1:core::ops::range::RangeFrom<u64>".into(),
        8,
        3,
        vec![0],
        vec![u64_ty.clone()],
    )
    .unwrap();
    assert!(range_u64.is_synthetic());
    assert_ne!(range_to_u64.layout().id(), range_from_u64.layout().id());
    assert!(
        StructTy::try_new_synthetic(String::new(), 8, 3, vec![0], vec![u64_ty.clone()])
            .unwrap_err()
            .contains("non-empty")
    );
    let none = BTreeSet::new();
    assert_eq!(
        check_synthetic_struct_ids(
            [&a, &a2, &b, &range_u64, &range_to_u64, &range_from_u64],
            &none,
            &none,
        ),
        Ok(())
    );
    // Synthetic structs are skipped by nominal `collect_struct_ids` and
    // collected by `collect_synthetic_structs`.
    let mut ids = BTreeSet::new();
    let mut synthetics = Vec::new();
    Ty::Struct(a.clone()).collect_struct_ids(&mut ids);
    Ty::Struct(range_u64.clone()).collect_struct_ids(&mut ids);
    assert!(ids.is_empty());
    Ty::Struct(a.clone()).collect_synthetic_structs(&mut synthetics);
    Ty::Struct(range_u64.clone()).collect_synthetic_structs(&mut synthetics);
    assert_eq!(synthetics, vec![a.clone(), range_u64.clone()]);
    // Injected collisions fail closed against local structs and enums.
    let id = a.layout().id();
    let clash = BTreeSet::from([id]);
    assert!(check_synthetic_struct_ids([&a], &clash, &none).unwrap_err().contains("collision"));
    assert!(check_synthetic_struct_ids([&a], &none, &clash).unwrap_err().contains("collision"));
    let range_clash = BTreeSet::from([range_u64.layout().id()]);
    assert!(
        check_synthetic_struct_ids([&range_u64], &range_clash, &none)
            .unwrap_err()
            .contains("collision")
    );
    assert!(
        check_synthetic_struct_ids([&range_u64], &none, &range_clash)
            .unwrap_err()
            .contains("collision")
    );
    // Distinct synthetic structs with different layouts sharing an id fail.
    let forged_diff_layout = StructTy {
        synthetic: Some("anneal:adt:v1:forged".into()),
        ..StructTy::try_new(id, 8, 3, vec![0], vec![u64_ty.clone()]).unwrap()
    };
    assert!(
        check_synthetic_struct_ids([&a, &forged_diff_layout], &none, &none)
            .unwrap_err()
            .contains("two synthetic struct types")
    );
    // Distinct synthetic structs with identical layout & fields (such as
    // `RangeTo<u64>` vs `RangeFrom<u64>`, or a 1-tuple vs a range) sharing
    // a 32-bit id still fail closed via their pre-hash keys.
    let forged_same_layout = StructTy {
        synthetic: Some("anneal:adt:v1:core::ops::range::RangeFrom<u64>".into()),
        ..StructTy::try_new(range_to_u64.layout().id(), 8, 3, vec![0], vec![u64_ty.clone()])
            .unwrap()
    };
    assert!(
        check_synthetic_struct_ids([&range_to_u64, &forged_same_layout], &none, &none)
            .unwrap_err()
            .contains("two synthetic struct types")
    );
    let tuple_vec = StructTy::try_new_tuple(24, 3, vec![0], vec![vec_u8.clone()]).unwrap();
    let forged_tuple_vs_range = StructTy {
        synthetic: Some("anneal:adt:v1:core::ops::range::RangeTo<alloc::vec::Vec<u8>>".into()),
        ..StructTy::try_new(tuple_vec.layout().id(), 24, 3, vec![0], vec![vec_u8]).unwrap()
    };
    assert!(
        check_synthetic_struct_ids([&tuple_vec, &forged_tuple_vs_range], &none, &none)
            .unwrap_err()
            .contains("two synthetic struct types")
    );
    // Passing a nominal (non-synthetic) struct fails closed.
    let nominal = StructTy::try_new(12345, 8, 3, vec![0], vec![u64_ty]).unwrap();
    assert!(
        check_synthetic_struct_ids([&nominal], &none, &none)
            .unwrap_err()
            .contains("non-synthetic struct")
    );
}

#[test]
fn check_rec_tys_admits_closed_guarded_coherent_recursion() {
    let node = rec_node(vec![0, 8]);
    let shared = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(node.clone()) };
    assert_eq!(check_rec_tys([&node, &shared]), Ok(()));
    // A closed recursive struct nested as a field of another one.
    let outer = Ty::RecAdt {
        id: 8,
        defn: Box::new(raw_struct(
            8,
            24,
            vec![0, 16],
            vec![node.clone(), Ty::Box { pointee: Box::new(Ty::RecSelf { id: 8 }) }],
        )),
    };
    assert_eq!(check_rec_tys([&outer, &node]), Ok(()));
    // One unfolding closes the definition.
    let Some(Ty::Struct(unfolded)) = node.unfold_rec() else { panic!("unfold") };
    assert_eq!(
        unfolded.fields()[1],
        Ty::Option { elem: Box::new(Ty::Box { pointee: Box::new(node.clone()) }) }
    );
}

/// The recursive-struct and handle arms of `has_ref_v2`,
/// `has_raw_ptr_v2`, and `is_supported_v2_local` mirror Lean's
/// `tyHasRefV2`, `tyHasRawPtrV2`, and `isSupportedV2LocalTy`.
#[test]
fn rec_adt_local_predicates_mirror_lean() {
    let node = rec_node(vec![0, 8]);
    // `parent: Option<Box<Node>>` holds a `Box`, which counts as a
    // reference.
    assert!(node.has_ref_v2());
    assert!(!node.has_raw_ptr_v2());
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let raw = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty) };
    let with_raw = Ty::RecAdt {
        id: 9,
        defn: Box::new(raw_struct(
            9,
            16,
            vec![0, 8],
            vec![raw, Ty::Box { pointee: Box::new(Ty::RecSelf { id: 9 }) }],
        )),
    };
    assert!(with_raw.has_raw_ptr_v2());
    assert!(node.is_supported_v2_local());
    assert!(Ty::Box { pointee: Box::new(node.clone()) }.is_supported_v2_local());
    // A bare back edge is not a local type, even behind a handle.
    let back = Ty::Box { pointee: Box::new(Ty::RecSelf { id: 7 }) };
    assert!(!back.is_supported_v2_local());
    assert!(!Ty::Vec { elem: Box::new(Ty::RecSelf { id: 7 }) }.is_supported_v2_local());
    let shared_back = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(back) };
    assert!(!shared_back.is_supported_v2_local());
}

#[test]
fn check_rec_tys_refuses_ill_formed_or_incoherent_recursion() {
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let back = |id| Ty::Box { pointee: Box::new(Ty::RecSelf { id }) };
    let cases: [(&str, Vec<Ty>, &str); 9] = [
        (
            "inline back edge",
            vec![Ty::RecAdt {
                id: 7,
                defn: Box::new(raw_struct(7, 8, vec![0], vec![Ty::RecSelf { id: 7 }])),
            }],
            "ill-formed",
        ),
        ("unbound back edge", vec![back(7)], "ill-formed"),
        (
            "mutual recursion",
            vec![Ty::RecAdt {
                id: 7,
                defn: Box::new(raw_struct(
                    7,
                    8,
                    vec![0],
                    vec![Ty::Box {
                        pointee: Box::new(Ty::RecAdt {
                            id: 8,
                            defn: Box::new(raw_struct(8, 8, vec![0], vec![back(7)])),
                        }),
                    }],
                )),
            }],
            "ill-formed",
        ),
        (
            "rebinding",
            vec![Ty::RecAdt {
                id: 7,
                defn: Box::new(raw_struct(
                    7,
                    8,
                    vec![0],
                    vec![Ty::Box { pointee: Box::new(rec_node(vec![0, 8])) }],
                )),
            }],
            "two different definitions",
        ),
        (
            "head mismatch",
            vec![Ty::RecAdt { id: 7, defn: Box::new(raw_struct(8, 8, vec![0], vec![back(7)])) }],
            "ill-formed",
        ),
        (
            "two definitions",
            vec![rec_node(vec![0, 8]), rec_node(vec![8, 0])],
            "two different definitions",
        ),
        (
            "plain struct reuses the id",
            vec![rec_node(vec![0, 8]), raw_struct(7, 8, vec![0], vec![u64_ty.clone()])],
            "reused by a plain struct",
        ),
        (
            "binder reuses an earlier plain id",
            vec![raw_struct(7, 8, vec![0], vec![u64_ty]), rec_node(vec![0, 8])],
            "reused by a plain struct",
        ),
        (
            "conflicting definition nested under a repeated binder",
            vec![
                Ty::Box { pointee: Box::new(rec_node(vec![0, 8])) },
                Ty::Ref {
                    mutability: Mutability::Shared,
                    pointee: Box::new(rec_node(vec![0, 8])),
                },
                rec_node(vec![8, 0]),
            ],
            "two different definitions",
        ),
    ];
    for (name, tys, needle) in cases {
        let err = check_rec_tys(tys.iter()).expect_err(name);
        assert!(err.contains(needle), "{name}: {err}");
    }
}

/// The binder walk in `check_rec_tys` decides admission exactly as the
/// checks it replaced: every type is well-formed (`Ty::rec_ty_wf`), every
/// binder occurrence of an id has the same definition, and no plain
/// struct or payload enum reuses a binder id. Both are run on every
/// ordered triple drawn from a pool of coherent, conflicting, nested,
/// plain, and ill-formed types.
#[test]
fn check_rec_tys_walk_matches_wf_and_pairwise_coherence() {
    fn keys<'a>(ty: &'a Ty, binders: &mut Vec<(u32, &'a Ty)>, plain: &mut Vec<u32>) {
        match ty {
            Ty::RecAdt { id, defn } => {
                binders.push((*id, defn));
                match &**defn {
                    Ty::Struct(sty) => sty.fields().iter().for_each(|f| keys(f, binders, plain)),
                    Ty::AdtEnum(aty) => {
                        aty.variants().iter().for_each(|v| keys(v, binders, plain))
                    }
                    other => keys(other, binders, plain),
                }
            }
            Ty::Struct(sty) => {
                plain.push(sty.layout().id());
                sty.fields().iter().for_each(|f| keys(f, binders, plain));
            }
            Ty::AdtEnum(aty) => {
                plain.push(aty.layout().id());
                aty.variants().iter().for_each(|v| keys(v, binders, plain));
            }
            Ty::Ref { pointee, .. } | Ty::Box { pointee } => keys(pointee, binders, plain),
            Ty::Option { elem } | Ty::Vec { elem } => keys(elem, binders, plain),
            _ => {}
        }
    }
    fn pairwise(tys: &[&Ty]) -> bool {
        let (mut binders, mut plain) = (Vec::new(), Vec::new());
        tys.iter().for_each(|t| keys(t, &mut binders, &mut plain));
        binders.iter().all(|(i, d)| {
            binders.iter().all(|(j, e)| i != j || d == e) && !plain.contains(i)
        })
    }
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    // `enum E { A(u8), B(Box<E>) }` with layout id 5, its payload structs
    // having layout ids `a` and `a + 1`; `B`'s field is `back`.
    let adt = |a: u32, back: Ty| {
        let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
        Ty::AdtEnum(Box::new(
            AdtEnumTy::try_new(
                5,
                true,
                16,
                3,
                IntTy { width: IntWidth::Isize, signed: true },
                vec![0, 1],
                0,
                IntTy { width: IntWidth::I8, signed: false },
                (0, 1),
                AdtTagEncoding::Direct,
                vec![
                    Ty::Struct(StructTy::try_new(a, 16, 3, vec![1], vec![u8_ty]).unwrap()),
                    Ty::Struct(StructTy::try_new(a + 1, 16, 3, vec![8], vec![back]).unwrap()),
                ],
            )
            .unwrap(),
        ))
    };
    let back5 = || Ty::Box { pointee: Box::new(Ty::RecSelf { id: 5 }) };
    let node = rec_node(vec![0, 8]);
    let swapped = rec_node(vec![8, 0]);
    let other = Ty::RecAdt {
        id: 8,
        defn: Box::new(raw_struct(
            8,
            24,
            vec![0, 16],
            vec![node.clone(), Ty::Box { pointee: Box::new(Ty::RecSelf { id: 8 }) }],
        )),
    };
    let other_swapped = Ty::RecAdt {
        id: 8,
        defn: Box::new(raw_struct(
            8,
            24,
            vec![0, 16],
            vec![swapped.clone(), Ty::Box { pointee: Box::new(Ty::RecSelf { id: 8 }) }],
        )),
    };
    let pool = [
        node.clone(),
        swapped,
        other,
        other_swapped,
        Ty::Box { pointee: Box::new(node.clone()) },
        raw_struct(7, 8, vec![0], vec![u64_ty.clone()]),
        raw_struct(8, 8, vec![0], vec![u64_ty.clone()]),
        raw_struct(9, 16, vec![0, 8], vec![u64_ty, Ty::Vec { elem: Box::new(node.clone()) }]),
        // Rebinds id 7 inside its own definition.
        Ty::RecAdt {
            id: 7,
            defn: Box::new(raw_struct(
                7,
                8,
                vec![0],
                vec![Ty::Box { pointee: Box::new(node.clone()) }],
            )),
        },
        // Head mismatch: binder 7 defines the struct with layout id 9.
        Ty::RecAdt {
            id: 7,
            defn: Box::new(raw_struct(9, 8, vec![0], vec![Ty::Box {
                pointee: Box::new(Ty::RecSelf { id: 7 }),
            }])),
        },
        // A back edge naming another binder, nested under a binder.
        Ty::RecAdt {
            id: 9,
            defn: Box::new(raw_struct(9, 8, vec![0], vec![Ty::Vec {
                elem: Box::new(Ty::RecSelf { id: 8 }),
            }])),
        },
        Ty::Vec { elem: Box::new(Ty::RecSelf { id: 7 }) },
        // A recursive payload enum, a conflicting definition of it, and a
        // plain payload enum reusing its layout id.
        Ty::RecAdt { id: 5, defn: Box::new(adt(61, back5())) },
        Ty::Box { pointee: Box::new(Ty::RecAdt { id: 5, defn: Box::new(adt(63, back5())) }) },
        adt(65, Ty::Box { pointee: Box::new(Ty::Unit) }),
    ];
    for a in &pool {
        for b in &pool {
            for c in &pool {
                let tys = [a, b, c];
                assert_eq!(
                    check_rec_tys(tys).is_ok(),
                    tys.iter().all(|t| t.rec_ty_wf(None)) && pairwise(&tys),
                    "{a:?}\n{b:?}\n{c:?}"
                );
            }
        }
    }
}

/// `niche_field_untagged` mirrors
/// `Trusted.MirSemantics.adtNicheFieldUntaggedV2` on the cases of
/// `refute_step_v2_ref_mut_niche_field`.
#[test]
fn niche_field_untagged_mirrors_lean() {
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let opt_u8 = Ty::Option { elem: Box::new(u8_ty.clone()) };
    let niche = |id: u32, size: usize, align: u32, tag: IntWidth, valid: (u128, u128),
                 start: u128, payload: StructTy| {
        AdtEnumTy::try_new(
            id,
            true,
            size,
            align,
            IntTy { width: IntWidth::Isize, signed: true },
            vec![0, 1],
            0,
            IntTy { width: tag, signed: false },
            valid,
            AdtTagEncoding::Niche { untagged: 1, first: 0, last: 0, start },
            vec![
                Ty::Struct(StructTy::try_new(id * 10 + 1, size, align, vec![], vec![]).unwrap()),
                Ty::Struct(payload),
            ],
        )
        .unwrap()
    };
    // `enum O { None, Some(Option<u8>, u8) }`, niche `start`.
    let o = |start: u128, valid_end: u128| {
        niche(6, 3, 0, IntWidth::I8, (0, valid_end), start,
            StructTy::try_new(62, 3, 0, vec![0, 2], vec![opt_u8.clone(), u8_ty.clone()])
                .unwrap())
    };
    assert!(niche_field_untagged(&o(2, 2), 1, 0, &opt_u8));
    assert!(niche_field_untagged(&o(2, 2), 1, 1, &u8_ty));
    assert!(!niche_field_untagged(&o(2, 2), 1, 1, &opt_u8));
    assert!(!niche_field_untagged(&o(1, 2), 1, 0, &opt_u8));
    assert!(!niche_field_untagged(&o(2, 0), 1, 0, &opt_u8));
    // The tagged variant `None` has no fields.
    assert!(!niche_field_untagged(&o(2, 2), 0, 0, &u8_ty));
    // `Option<W>` for `struct W { v: Vec<u8> }`: `None` is the capacity
    // niche `u64::MAX`.
    let w = Ty::Struct(
        StructTy::try_new(73, 24, 3, vec![0], vec![Ty::Vec { elem: Box::new(u8_ty.clone()) }])
            .unwrap(),
    );
    let vec_opt = niche(7, 24, 3, IntWidth::I64, (u64::MAX as u128, i64::MAX as u128),
        u64::MAX as u128, StructTy::try_new(72, 24, 3, vec![0], vec![w.clone()]).unwrap());
    assert!(niche_field_untagged(&vec_opt, 1, 0, &w));
    // A tag in the padding of the field's struct.
    let pad = Ty::Struct(StructTy::try_new(83, 3, 0, vec![1], vec![u8_ty.clone()]).unwrap());
    let pad_opt = niche(8, 3, 0, IntWidth::I8, (0, 2), 2,
        StructTy::try_new(82, 3, 0, vec![0], vec![pad.clone()]).unwrap());
    assert!(!niche_field_untagged(&pad_opt, 1, 0, &pad));
    // A `char` (an unmodeled valid range) holding the tag.
    let ch = niche(9, 4, 2, IntWidth::I32, (0, 0x110000), 0x110000,
        StructTy::try_new(92, 4, 2, vec![0], vec![Ty::Char]).unwrap());
    assert!(!niche_field_untagged(&ch, 1, 0, &Ty::Char));
}

/// `struct Pair { a: u8, b: u32 }` with `rustc`'s reordered layout
/// (`b` at offset 0, `a` at offset 4).
fn pair_ty() -> Ty {
    Ty::Struct(StructTy::try_new(77, 8, 2, vec![4, 0], vec![u8_ty(), u32_ty()]).unwrap())
}

fn place(local: u32, projection: Vec<PlaceElem>) -> Place {
    Place { local, projection }
}

fn single_block_body(
    arg_count: usize,
    locals: Vec<Ty>,
    statements: Vec<Statement>,
    terminator: Terminator,
    identity: &str,
) -> Result<Body, String> {
    let mut blocks = vec![Block { statements, terminator }];
    if !matches!(blocks[0].terminator, Terminator::Ret) {
        blocks.push(Block { statements: vec![], terminator: Terminator::Ret });
    }
    Body::try_new(arg_count, false, locals, blocks, identity.into())
}

#[test]
fn struct_ty_try_new_mirrors_struct_layout_valid() {
    assert!(StructTy::try_new(1, 0, 0, vec![], vec![]).is_ok());
    let pair = pair_ty();
    assert_eq!(pair.v2_layout(), Some((8, 2)));
    assert!(pair.is_supported_v2_data());
    assert!(pair.is_supported_v2_local());
    assert!(pair.is_retag_noop());
    assert!(pair.is_sized());
    assert!(pair.is_profile_v2());
    assert!(!pair.is_array_eq_elem_supported());
    assert!(!pair.has_ref_v2() && !pair.has_raw_ptr_v2());

    let err = |r: Result<StructTy, String>| r.unwrap_err();
    assert!(
        err(StructTy::try_new(1, 8, 2, vec![0], vec![u8_ty(), u32_ty()])).contains("offsets")
    );
    assert!(
        err(StructTy::try_new(1, 8, 2, vec![0, 1], vec![u8_ty(), u32_ty()]))
            .contains("misaligned")
    );
    assert!(
        err(StructTy::try_new(1, 8, 2, vec![0, 0], vec![u32_ty(), u32_ty()]))
            .contains("overlaps")
    );
    assert!(
        err(StructTy::try_new(1, 4, 2, vec![0, 4], vec![u32_ty(), u8_ty()]))
            .contains("exceeds the struct size")
    );
    assert!(
        err(StructTy::try_new(1, 6, 2, vec![0, 4], vec![u32_ty(), u8_ty()]))
            .contains("not a multiple")
    );
    assert!(
        err(StructTy::try_new(1, 4, 1, vec![0], vec![u32_ty()])).contains("alignment exceeds")
    );
    assert!(err(StructTy::try_new(1, 1 << 61, 0, vec![], vec![])).contains("2^61"));
    let shared_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) };
    assert!(
        err(StructTy::try_new(1, 8, 3, vec![0], vec![shared_ref]))
            .contains("Profile v2 owned data")
    );
    // Owned `Box<[T]>` and `Vec<T>` fields of data elements are admitted,
    // but a `Box` of a reference is not.
    let boxed_slice = Ty::Box { pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }) };
    let vec_u8 = Ty::Vec { elem: Box::new(u8_ty()) };
    assert!(StructTy::try_new(1, 40, 3, vec![0, 16], vec![boxed_slice, vec_u8]).is_ok());
    let box_ref = Ty::Box {
        pointee: Box::new(Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) }),
    };
    assert!(err(StructTy::try_new(1, 8, 3, vec![0], vec![box_ref])).contains("owned data"));
    // Zero-sized fields may share offsets with other fields.
    assert!(StructTy::try_new(1, 4, 2, vec![0, 0], vec![u32_ty(), Ty::Unit]).is_ok());
    // Nested structs and arrays of structs are data types.
    let nested = Ty::Struct(
        StructTy::try_new(
            2,
            24,
            2,
            vec![0, 8],
            vec![pair_ty(), Ty::Array { elem: Box::new(pair_ty()), len: 2 }],
        )
        .unwrap(),
    );
    let mut ids = BTreeSet::new();
    nested.collect_struct_ids(&mut ids);
    assert_eq!(ids, BTreeSet::from([2, 77]));
}

#[test]
fn struct_constants_require_zero_sized_or_full_layout_bytes() {
    let unit_struct = Ty::Struct(StructTy::try_new(3, 0, 0, vec![], vec![]).unwrap());
    assert!(validate_constant(&unit_struct, &ConstLit::ZeroSized).is_ok());
    assert!(validate_constant(&unit_struct, &ConstLit::RodataBytes { bytes: vec![] }).is_err());
    let pair = pair_ty();
    assert!(validate_constant(&pair, &ConstLit::ZeroSized).is_err());
    assert!(validate_constant(&pair, &ConstLit::Scalar { bits: 0 }).is_err());
    let bytes = |n| ConstLit::RodataBytes { bytes: vec![RodataByte::Uninit; n] };
    assert!(validate_constant(&pair, &bytes(8)).is_ok());
    assert!(validate_constant(&pair, &bytes(7)).is_err());
}

#[test]
fn struct_aggregates_fields_and_index_projections_are_typed() {
    let pair = pair_ty();
    let aggregate = |ty: Ty, fields: Vec<Operand>| {
        single_block_body(
            2,
            vec![pair.clone(), u8_ty(), u32_ty()],
            vec![Statement::Assign { local: 0, value: Rvalue::AggregateStruct { ty, fields } }],
            Terminator::Ret,
            "rust-path-v1::make_pair",
        )
    };
    let good =
        aggregate(pair.clone(), vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }])
            .unwrap();
    assert!(good.uses_profile_v2());
    let mut ids = BTreeSet::new();
    good.collect_struct_ids(&mut ids);
    assert_eq!(ids, BTreeSet::from([77]));
    assert!(
        aggregate(pair.clone(), vec![Operand::Copy { local: 2 }, Operand::Copy { local: 1 }])
            .unwrap_err()
            .contains("AggregateStruct field type")
    );
    assert!(
        aggregate(pair.clone(), vec![Operand::Copy { local: 1 }])
            .unwrap_err()
            .contains("arity")
    );
    assert!(
        aggregate(u8_ty(), vec![Operand::Copy { local: 1 }])
            .unwrap_err()
            .contains("requires a struct type")
    );

    // A recursive struct aggregate takes the fields of its one-step
    // unfolding.
    let node = rec_node(vec![0, 8]);
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    let Some(Ty::Struct(unfolded)) = node.unfold_rec() else { panic!("unfold") };
    let parent = unfolded.fields()[1].clone();
    let rec_aggregate = |fields: Vec<Operand>| {
        single_block_body(
            2,
            vec![node.clone(), u64_ty.clone(), parent.clone()],
            vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateStruct { ty: node.clone(), fields },
            }],
            Terminator::Ret,
            "rust-path-v1::make_node",
        )
    };
    rec_aggregate(vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }]).unwrap();
    assert!(
        rec_aggregate(vec![Operand::Copy { local: 2 }, Operand::Copy { local: 1 }])
            .unwrap_err()
            .contains("AggregateStruct field type")
    );

    // `_0 = copy (_1.1)` reads the declaration-order field `b: u32`.
    let field_read = |index: usize, ty: Ty, dst: Ty| {
        single_block_body(
            1,
            vec![dst, pair.clone()],
            vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: place(1, vec![PlaceElem::Field { index, ty }]),
                    },
                    with_retag: true,
                },
            }],
            Terminator::Ret,
            "rust-path-v1::get_b",
        )
    };
    assert!(field_read(1, u32_ty(), u32_ty()).is_ok());
    assert!(field_read(0, u32_ty(), u32_ty()).is_err());
    assert!(field_read(2, u32_ty(), u32_ty()).is_err());

    // `(*_1)[_2].0` through `&[Pair; 2]`, and `(*_1)[_2]` through `&[u8]`.
    let array_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array { elem: Box::new(pair.clone()), len: 2 }),
    };
    let slice_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
    };
    let indexed = |base: Ty, index_ty: Ty, index_local: u32, tail: Vec<PlaceElem>, dst: Ty| {
        let mut projection = vec![PlaceElem::Deref, PlaceElem::Index { local: index_local }];
        projection.extend(tail);
        single_block_body(
            2,
            vec![dst, base, index_ty],
            vec![Statement::Assign {
                local: 0,
                value: Rvalue::Use {
                    operand: Operand::CopyPlace { place: place(1, projection) },
                    with_retag: true,
                },
            }],
            Terminator::Ret,
            "rust-path-v1::index",
        )
    };
    let field_a = vec![PlaceElem::Field { index: 0, ty: u8_ty() }];
    let ok = indexed(array_ref.clone(), usize_ty(), 2, field_a.clone(), u8_ty()).unwrap();
    let program = Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![ok]).unwrap();
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("Trusted.MirAst.ProjectionElem.index 2"), "{rendered}");
    assert!(
        rendered.contains(
            "(Trusted.MirAst.MirTy.struct_ (Trusted.MirAst.StructLayout.mk 77 8 2 [4, 0])"
        ),
        "{rendered}"
    );
    assert!(indexed(slice_ref.clone(), usize_ty(), 2, vec![], u8_ty()).is_ok());
    assert!(
        indexed(array_ref.clone(), u32_ty(), 2, field_a.clone(), u8_ty())
            .unwrap_err()
            .contains("not usize")
    );
    assert!(
        indexed(array_ref, usize_ty(), 9, field_a, u8_ty())
            .unwrap_err()
            .contains("index local 9 out of bounds")
    );
    // An unsized slice deref without a following `Index` stays refused.
    let bare_slice = single_block_body(
        1,
        vec![u8_ty(), slice_ref],
        vec![Statement::Assign {
            local: 0,
            value: Rvalue::Use {
                operand: Operand::CopyPlace { place: place(1, vec![PlaceElem::Deref]) },
                with_retag: true,
            },
        }],
        Terminator::Ret,
        "rust-path-v1::bare_slice",
    );
    assert!(bare_slice.unwrap_err().contains("unsized deref"));
}

#[test]
fn refs_to_projected_places_are_typed_and_respect_mutability() {
    let pair_ref = |mutability| Ty::Ref { mutability, pointee: Box::new(pair_ty()) };
    let field_ref = |base: Mutability, borrow: Mutability| {
        single_block_body(
            1,
            vec![Ty::Ref { mutability: borrow, pointee: Box::new(u32_ty()) }, pair_ref(base)],
            vec![Statement::Assign {
                local: 0,
                value: Rvalue::Ref {
                    mutability: borrow,
                    place: place(
                        1,
                        vec![PlaceElem::Deref, PlaceElem::Field { index: 1, ty: u32_ty() }],
                    ),
                },
            }],
            Terminator::Ret,
            "rust-path-v1::field_ref",
        )
    };
    // `&((*_1).1)` through `&Pair` and `&mut ((*_1).1)` through
    // `&mut Pair`.
    assert!(field_ref(Mutability::Shared, Mutability::Shared).is_ok());
    assert!(field_ref(Mutability::Mut, Mutability::Mut).is_ok());
    assert!(
        field_ref(Mutability::Shared, Mutability::Mut).unwrap_err().contains("cannot reborrow")
    );
}

#[test]
fn call_ne_partial_eq_ne_and_drop_terminators_are_typed() {
    let pair = pair_ty();
    let pair_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair.clone()) };
    let eq = single_block_body(
        2,
        vec![Ty::Bool, pair_ref.clone(), pair_ref.clone()],
        vec![],
        Terminator::Ret,
        "rust-path-v1::<Pair as PartialEq>::eq",
    )
    .unwrap();
    let call_ne = |locals: Vec<Ty>| {
        single_block_body(
            2,
            locals,
            vec![],
            Terminator::CallNe {
                eq_callee: 1,
                args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                dst: 0,
                target: Some(1),
                unwind: UnwindAction::Terminate { reason: UnwindTerminateReason::Abi },
            },
            "rust-path-v1::differ",
        )
    };
    let ne = call_ne(vec![Ty::Bool, pair_ref.clone(), pair_ref.clone()]).unwrap();
    assert!(ne.uses_profile_v2());
    let program = Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![ne, eq.clone()]).unwrap();
    assert_eq!(program.mir_profile_version(), 2);
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("(Trusted.MirAst.TerminatorKind.callNe\n"), "{rendered}");
    assert!(rendered.contains("Trusted.MirAst.UnwindAction.terminate)"), "{rendered}");
    // The `eq` callee's signature must match the call.
    let bad_eq = single_block_body(
        2,
        vec![u8_ty(), pair_ref.clone(), pair_ref.clone()],
        vec![],
        Terminator::Ret,
        "rust-path-v1::<Pair as PartialEq>::eq",
    )
    .unwrap();
    let ne = call_ne(vec![Ty::Bool, pair_ref.clone(), pair_ref.clone()]).unwrap();
    assert!(Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![ne, bad_eq]).is_err());
    assert!(call_ne(vec![u8_ty(), pair_ref.clone(), pair_ref.clone()]).is_err());
    let u8_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) };
    assert!(call_ne(vec![Ty::Bool, u8_ref.clone(), u8_ref.clone()]).is_err());

    // `CoreCallOp::PartialEqNe` covers the structural primitive/array
    // fragment only.
    let array_ty = Ty::Array { elem: Box::new(u8_ty()), len: 4 };
    let array_ref =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(array_ty.clone()) };
    let core_ne = |ty: Ty, arg: Ty| {
        single_block_body(
            2,
            vec![Ty::Bool, arg.clone(), arg],
            vec![],
            Terminator::CoreCall {
                op: CoreCallOp::PartialEqNe { ty },
                args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                dst: place(0, vec![]),
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::array_ne",
        )
    };
    let body = core_ne(array_ty.clone(), array_ref.clone()).unwrap();
    let rendered = crate::lean::render(&Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![body]).unwrap());
    assert!(rendered.contains("Trusted.MirAst.CoreCallOp.partialEqNe"), "{rendered}");
    assert!(core_ne(pair.clone(), pair_ref.clone()).is_err());
    assert!(core_ne(u8_ty(), array_ref).is_err());

    // `Drop` admits an unprojected in-bounds local only.
    let drop_body = |place: Place| {
        single_block_body(
            1,
            vec![Ty::Unit, pair.clone()],
            vec![],
            Terminator::Drop { place, target: 1, unwind: UnwindAction::Unreachable },
            "rust-path-v1::consume",
        )
    };
    let body = drop_body(place(1, vec![])).unwrap();
    assert!(body.uses_profile_v2());
    let rendered = crate::lean::render(&Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![body]).unwrap());
    assert!(
        rendered.contains("(Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 []) 1 Trusted.MirAst.UnwindAction.unreachable)"),
        "{rendered}"
    );
    assert!(drop_body(place(5, vec![])).unwrap_err().contains("out of bounds"));
    // A field of a local is admitted only when its type has drop glue.
    assert!(
        drop_body(place(1, vec![PlaceElem::Field { index: 0, ty: u8_ty() }]))
            .unwrap_err()
            .contains("drop glue")
    );
    let vec_tuple = Ty::Tuple {
        fields: vec![u8_ty(), Ty::Vec { elem: Box::new(u8_ty()) }],
    };
    let tuple_field_drop = |local_ty: Ty, projection: Vec<PlaceElem>| {
        single_block_body(
            1,
            vec![Ty::Unit, local_ty],
            vec![],
            Terminator::Drop {
                place: place(1, projection),
                target: 1,
                unwind: UnwindAction::Unreachable,
            },
            "rust-path-v1::consume_field",
        )
    };
    let vec_field =
        PlaceElem::Field { index: 1, ty: Ty::Vec { elem: Box::new(u8_ty()) } };
    assert!(tuple_field_drop(vec_tuple.clone(), vec![vec_field.clone()]).is_ok());
    assert!(
        tuple_field_drop(vec_tuple.clone(), vec![PlaceElem::Field { index: 0, ty: u8_ty() }])
            .unwrap_err()
            .contains("drop glue")
    );
    assert!(
        tuple_field_drop(
            vec_tuple.clone(),
            vec![vec_field.clone(), PlaceElem::Field { index: 0, ty: u8_ty() }]
        )
        .is_err()
    );
    // Field and element places of a struct local are dropped in its stack
    // allocation; a downcast is refused.
    let vec_u8_ty = || Ty::Vec { elem: Box::new(u8_ty()) };
    let vec_pair_struct = Ty::Struct(
        StructTy::try_new(79, 48, 3, vec![0, 24], vec![vec_u8_ty(), vec_u8_ty()])
            .unwrap(),
    );
    assert!(tuple_field_drop(
        vec_pair_struct.clone(),
        vec![PlaceElem::Field { index: 1, ty: vec_u8_ty() }]
    )
    .is_ok());
    let vec_arr2 = Ty::Array { elem: Box::new(vec_u8_ty()), len: 2 };
    let arr_struct = Ty::Struct(
        StructTy::try_new(80, 56, 3, vec![48, 0], vec![u32_ty(), vec_arr2.clone()])
            .unwrap(),
    );
    assert!(tuple_field_drop(
        arr_struct.clone(),
        vec![
            PlaceElem::Field { index: 1, ty: vec_arr2.clone() },
            PlaceElem::ConstantIndex { offset: 1, min_length: 2, from_end: false },
        ]
    )
    .is_ok());
    assert!(
        tuple_field_drop(
            arr_struct,
            vec![
                PlaceElem::Field { index: 1, ty: vec_arr2 },
                PlaceElem::Downcast { variant_idx: 0 },
            ]
        )
        .is_err()
    );
    // A variant field of an enum field of a tuple local,
    // `(t.1 as Some).0`, is moved out of the tuple's value and its glue
    // run; a nested tuple place through a constant index is refused.
    let opt_vec_tuple = Ty::Tuple {
        fields: vec![u8_ty(), Ty::Option { elem: Box::new(vec_u8_ty()) }],
    };
    assert!(tuple_field_drop(
        opt_vec_tuple,
        vec![
            PlaceElem::Field { index: 1, ty: Ty::Option { elem: Box::new(vec_u8_ty()) } },
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field { index: 0, ty: vec_u8_ty() },
        ]
    )
    .is_ok());
    let arr_tuple = Ty::Tuple {
        fields: vec![u8_ty(), Ty::Array { elem: Box::new(vec_u8_ty()), len: 2 }],
    };
    assert!(
        tuple_field_drop(
            arr_tuple,
            vec![
                PlaceElem::Field {
                    index: 1,
                    ty: Ty::Array { elem: Box::new(vec_u8_ty()), len: 2 }
                },
                PlaceElem::ConstantIndex { offset: 0, min_length: 2, from_end: false },
            ]
        )
        .unwrap_err()
        .contains("Profile v2 layout")
    );
    // A variant field of an enum field of a struct local,
    // `(s.0 as Some).0`, has its glue run in place.
    let opt_vec = Ty::Option { elem: Box::new(vec_u8_ty()) };
    let opt_struct = Ty::Struct(
        StructTy::try_new(83, 32, 3, vec![0, 24], vec![opt_vec.clone(), u32_ty()]).unwrap(),
    );
    assert!(tuple_field_drop(
        opt_struct,
        vec![
            PlaceElem::Field { index: 0, ty: opt_vec },
            PlaceElem::Downcast { variant_idx: 1 },
            PlaceElem::Field { index: 0, ty: vec_u8_ty() },
        ]
    )
    .is_ok());

    // A `Drop` through a dereference needs `&mut T`, and a pointee other
    // than `Vec<T>` or `Box<P>` must be a supported local type with drop
    // glue, possibly reached through field projections.
    let vec_u8 = Ty::Vec { elem: Box::new(u8_ty()) };
    let box_u8 = Ty::Box { pointee: Box::new(u8_ty()) };
    let deref_drop = |ptr_ty: Ty| {
        single_block_body(
            1,
            vec![Ty::Unit, ptr_ty],
            vec![],
            Terminator::Drop {
                place: place(1, vec![PlaceElem::Deref]),
                target: 1,
                unwind: UnwindAction::Unreachable,
            },
            "rust-path-v1::reassign",
        )
    };
    for pointee in [vec_u8.clone(), box_u8.clone()] {
        let body =
            deref_drop(Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(pointee) })
                .unwrap();
        let rendered = crate::lean::render(
            &Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![body])
                .unwrap(),
        );
        assert!(
            rendered.contains(
                "(Trusted.MirAst.TerminatorKind.drop (Trusted.MirAst.Place.mk 1 \
                 [Trusted.MirAst.ProjectionElem.deref]) 1"
            ),
            "{rendered}"
        );
    }
    for ptr_ty in [
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(vec_u8.clone()) },
        Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(u8_ty()) },
    ] {
        assert!(deref_drop(ptr_ty).unwrap_err().contains("dereference"));
    }
    // Raw pointers to handles are not admitted local types at all.
    let raw_box = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(box_u8.clone()) };
    assert!(deref_drop(raw_box).is_err());
    let opt_box = Ty::Option { elem: Box::new(box_u8.clone()) };
    assert!(
        deref_drop(Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(opt_box) })
            .is_ok()
    );
    let vec_struct = Ty::Struct(
        StructTy::try_new(78, 32, 3, vec![24, 0], vec![u32_ty(), vec_u8.clone()]).unwrap(),
    );
    let mut_ref_struct =
        Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(vec_struct) };
    let deref_field =
        |projection: Vec<PlaceElem>| tuple_field_drop(mut_ref_struct.clone(), projection);
    assert!(deref_field(vec![
        PlaceElem::Deref,
        PlaceElem::Field { index: 1, ty: vec_u8.clone() }
    ])
    .is_ok());
    assert!(deref_field(vec![PlaceElem::Deref, PlaceElem::Field { index: 0, ty: u32_ty() }])
        .unwrap_err()
        .contains("drop glue"));
    assert!(deref_field(vec![PlaceElem::Deref, PlaceElem::Downcast { variant_idx: 0 }])
        .unwrap_err()
        .contains("Drop place must be"));
    // An element of an array of handles, by a constant or a local index.
    let vec_array = Ty::Array { elem: Box::new(vec_u8.clone()), len: 2 };
    let array_drop = |projection: Vec<PlaceElem>| {
        single_block_body(
            1,
            vec![
                Ty::Unit,
                Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(vec_array.clone()) },
                Ty::Int(IntTy { width: IntWidth::Isize, signed: false }),
            ],
            vec![],
            Terminator::Drop {
                place: place(1, projection),
                target: 1,
                unwind: UnwindAction::Unreachable,
            },
            "rust-path-v1::drop_elem",
        )
    };
    assert!(array_drop(vec![PlaceElem::Deref, PlaceElem::Index { local: 2 }]).is_ok());
    // A slice of handles has no layout, so an element of one is refused.
    let slice_drop = single_block_body(
        1,
        vec![
            Ty::Unit,
            Ty::Ref {
                mutability: Mutability::Mut,
                pointee: Box::new(Ty::Slice { elem: Box::new(vec_u8.clone()) }),
            },
            Ty::Int(IntTy { width: IntWidth::Isize, signed: false }),
        ],
        vec![],
        Terminator::Drop {
            place: place(1, vec![PlaceElem::Deref, PlaceElem::Index { local: 2 }]),
            target: 1,
            unwind: UnwindAction::Unreachable,
        },
        "rust-path-v1::drop_slice_elem",
    );
    assert!(slice_drop.unwrap_err().contains("sized"));
    assert!(array_drop(vec![
        PlaceElem::Deref,
        PlaceElem::ConstantIndex { offset: 1, min_length: 2, from_end: false }
    ])
    .is_ok());

    // `needs_drop_v2` mirrors `Trusted.MirSemantics.tyNeedsDropV2`.
    assert!(vec_u8.needs_drop_v2());
    assert!(box_u8.needs_drop_v2());
    assert!(Ty::Tuple { fields: vec![u8_ty(), vec_u8.clone()] }.needs_drop_v2());
    assert!(Ty::Option { elem: Box::new(box_u8.clone()) }.needs_drop_v2());
    assert!(Ty::Array { elem: Box::new(vec_u8.clone()), len: 1 }.needs_drop_v2());
    assert!(!Ty::Array { elem: Box::new(vec_u8.clone()), len: 0 }.needs_drop_v2());
    assert!(
        !Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(vec_u8) }.needs_drop_v2()
    );
    assert!(!pair.needs_drop_v2());
    assert!(!Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false }).needs_drop_v2());
}

#[test]
fn aggregate_tuple_unit_empty_and_arity_refusal() {
    let ok_body = Body::try_new(
        0,
        false,
        vec![Ty::Unit],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateTuple { fields: vec![] },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::unit_agg".into(),
    )
    .expect("empty AggregateTuple into Ty::Unit must be admitted");
    assert!(ok_body.uses_profile_v2());

    let bad_arity = Body::try_new(
        0,
        false,
        vec![Ty::Unit],
        vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                value: Rvalue::AggregateTuple {
                    fields: vec![Operand::Constant {
                        ty: Ty::Bool,
                        lit: ConstLit::Scalar { bits: 1 },
                    }],
                },
            }],
            terminator: Terminator::Ret,
        }],
        "rust-path-v1::unit_agg_bad_arity".into(),
    )
    .unwrap_err();
    assert!(
        bad_arity.contains("AggregateTuple arity disagrees"),
        "{bad_arity}"
    );
}

#[test]
fn program_admits_sysroot_call_in_profile_v2() {
    let u64_ty = Ty::Int(IntTy {
        width: IntWidth::I64,
        signed: false,
    });
    let body = Body::try_new(
        2,
        false,
        vec![
            Ty::Tuple {
                fields: vec![u64_ty.clone(), Ty::Unit],
            },
            u64_ty.clone(),
            u64_ty.clone(),
            u64_ty.clone(),
            Ty::Unit,
        ],
        vec![
            Block {
                statements: vec![],
                terminator: Terminator::SysrootCall {
                    op: SysrootNumOp {
                        kind: SysrootNumKind::WrappingAdd,
                        ty: IntTy {
                            width: IntWidth::I64,
                            signed: false,
                        },
                    },
                    args: vec![Operand::Copy { local: 1 }, Operand::Copy { local: 2 }],
                    dst: 3,
                    target: Some(1),
                    unwind: UnwindAction::Unreachable,
                },
            },
            Block {
                statements: vec![
                    Statement::Assign {
                        local: 4,
                        value: Rvalue::AggregateTuple { fields: vec![] },
                    },
                    Statement::Assign {
                        local: 0,
                        value: Rvalue::AggregateTuple {
                            fields: vec![Operand::Move { local: 3 }, Operand::Move { local: 4 }],
                        },
                    },
                ],
                terminator: Terminator::Ret,
            },
        ],
        "rust-path-v1::v2_sysroot_wrap".into(),
    )
    .expect("v2 body with SysrootCall must validate");
    assert!(body.uses_profile_v2());
    let prog = Program::try_new(Scope::Crate { excluded_traits: BTreeSet::new() }, vec![body])
        .expect("Profile v2 program must admit SysrootCall");
    assert_eq!(prog.mir_profile_version(), 2);
}

#[test]
fn core_scalar_slice_and_size_of_signature_guards() {
    let i8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
    let u16_ity = IntTy { width: IntWidth::I16, signed: false };
    let i16_ity = IntTy { width: IntWidth::I16, signed: true };
    let i32_ity = IntTy { width: IntWidth::I32, signed: true };
    let u64_ity = IntTy { width: IntWidth::I64, signed: false };
    let i64_ity = IntTy { width: IntWidth::I64, signed: true };
    let isize_signed = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
    let u16_ty = Ty::Int(u16_ity);
    let i16_ty = Ty::Int(i16_ity);
    let i32_ty = Ty::Int(i32_ity);
    let u64_ty = Ty::Int(u64_ity);
    let i64_ty = Ty::Int(i64_ity);

    let call_body = |dst_ty: Ty, arg_tys: Vec<Ty>, op: CoreCallOp| {
        let arg_count = arg_tys.len();
        let args = (0..arg_count).map(|i| Operand::Copy { local: (i + 1) as u32 }).collect();
        let mut locals = vec![dst_ty];
        locals.extend(arg_tys);
        single_block_body(
            arg_count,
            locals,
            vec![],
            Terminator::CoreCall {
                op,
                args,
                dst: place(0, vec![]),
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::core_scalar_sig_guard",
        )
    };
    let assert_invalid_call = |label: &str, dst_ty: Ty, arg_tys: Vec<Ty>, op: CoreCallOp| {
        let err = call_body(dst_ty, arg_tys, op)
            .expect_err(&format!("{label}: expected CoreCall rejection"));
        assert!(err.contains("invalid CoreCall"), "{label}: unexpected error `{err}`");
    };

    // 1. Generalized `SliceGetUnchecked{RangeTo, RangeFrom, Range}` over
    // integer slices.
    let slice_ref = |m: Mutability, elem: Ty| Ty::Ref {
        mutability: m,
        pointee: Box::new(Ty::Slice { elem: Box::new(elem) }),
    };
    let u16_sl = slice_ref(Mutability::Shared, u16_ty.clone());
    let u16_sl_mut = slice_ref(Mutability::Mut, u16_ty.clone());
    let i32_sl = slice_ref(Mutability::Shared, i32_ty.clone());
    let i32_sl_mut = slice_ref(Mutability::Mut, i32_ty.clone());
    let bool_sl = slice_ref(Mutability::Shared, Ty::Bool);
    let bool_sl_mut = slice_ref(Mutability::Mut, Ty::Bool);
    let u16_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u16_ty.clone()) };
    let range_to_usize = Ty::RangeTo { elem: Box::new(usize_ty()) };
    let range_to_u32 = Ty::RangeTo { elem: Box::new(u32_ty()) };
    let range_from_usize = Ty::RangeFrom { elem: Box::new(usize_ty()) };
    let range_from_u32 = Ty::RangeFrom { elem: Box::new(u32_ty()) };
    let range_usize = Ty::Range { elem: Box::new(usize_ty()) };
    let range_u32 = Ty::Range { elem: Box::new(u32_ty()) };

    assert!(
        call_body(
            u16_sl.clone(),
            vec![u16_sl.clone(), range_to_usize.clone()],
            CoreCallOp::SliceGetUncheckedRangeTo,
        )
        .is_ok()
    );
    assert_invalid_call(
        "range_to_bad_idx",
        u16_sl.clone(),
        vec![u16_sl.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert!(
        call_body(
            u16_sl.clone(),
            vec![u16_sl.clone(), range_to_u32],
            CoreCallOp::SliceGetUncheckedRangeTo,
        )
        .is_err()
    );
    assert_invalid_call(
        "range_to_non_int_elem",
        bool_sl.clone(),
        vec![bool_sl.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_non_slice",
        u16_ref.clone(),
        vec![u16_ref.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_mut_in",
        u16_sl.clone(),
        vec![u16_sl_mut.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_mut_dst",
        u16_sl_mut.clone(),
        vec![u16_sl.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_mismatched_dst_elem",
        i32_sl.clone(),
        vec![u16_sl.clone(), range_to_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );
    assert_invalid_call(
        "range_to_bad_arity",
        u16_sl.clone(),
        vec![u16_sl.clone()],
        CoreCallOp::SliceGetUncheckedRangeTo,
    );

    assert!(
        call_body(
            i32_sl.clone(),
            vec![i32_sl.clone(), range_from_usize.clone()],
            CoreCallOp::SliceGetUncheckedRangeFrom,
        )
        .is_ok()
    );
    assert_invalid_call(
        "range_from_bad_idx",
        i32_sl.clone(),
        vec![i32_sl.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert!(
        call_body(
            i32_sl.clone(),
            vec![i32_sl.clone(), range_from_u32],
            CoreCallOp::SliceGetUncheckedRangeFrom,
        )
        .is_err()
    );
    assert_invalid_call(
        "range_from_non_int_elem",
        bool_sl.clone(),
        vec![bool_sl.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert_invalid_call(
        "range_from_non_slice",
        u16_ref.clone(),
        vec![u16_ref.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert_invalid_call(
        "range_from_mut_in",
        i32_sl.clone(),
        vec![i32_sl_mut.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert_invalid_call(
        "range_from_mut_dst",
        i32_sl_mut.clone(),
        vec![i32_sl.clone(), range_from_usize.clone()],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );
    assert_invalid_call(
        "range_from_mismatched_dst_elem",
        u16_sl.clone(),
        vec![i32_sl.clone(), range_from_usize],
        CoreCallOp::SliceGetUncheckedRangeFrom,
    );

    assert!(
        call_body(
            u16_sl.clone(),
            vec![u16_sl.clone(), range_usize.clone()],
            CoreCallOp::SliceGetUncheckedRange,
        )
        .is_ok()
    );
    assert_invalid_call(
        "range_bad_idx",
        u16_sl.clone(),
        vec![u16_sl.clone(), range_to_usize],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert!(
        call_body(
            u16_sl.clone(),
            vec![u16_sl.clone(), range_u32],
            CoreCallOp::SliceGetUncheckedRange,
        )
        .is_err()
    );
    assert_invalid_call(
        "range_non_int_elem",
        bool_sl.clone(),
        vec![bool_sl.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert_invalid_call(
        "range_non_slice",
        u16_ref.clone(),
        vec![u16_ref.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert_invalid_call(
        "range_mut_in",
        u16_sl.clone(),
        vec![u16_sl_mut.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert_invalid_call(
        "range_mut_dst",
        u16_sl_mut,
        vec![u16_sl.clone(), range_usize.clone()],
        CoreCallOp::SliceGetUncheckedRange,
    );
    assert_invalid_call(
        "range_mismatched_dst_elem",
        i32_sl,
        vec![u16_sl.clone(), range_usize],
        CoreCallOp::SliceGetUncheckedRange,
    );

    // 2. `SliceGetUncheckedIndex` over sized ref-free elements.
    let bool_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Bool) };
    let bool_ref_mut = Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(Ty::Bool) };
    let arr_u8_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array { elem: Box::new(u8_ty()), len: 4 }),
    };
    let u8_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) };
    assert!(
        call_body(
            bool_ref.clone(),
            vec![bool_sl.clone(), usize_ty()],
            CoreCallOp::SliceGetUncheckedIndex,
        )
        .is_ok()
    );
    assert_invalid_call(
        "idx_bad_idx_ty",
        bool_ref.clone(),
        vec![bool_sl.clone(), u32_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    assert_invalid_call(
        "idx_non_slice_pointee",
        u8_ref.clone(),
        vec![arr_u8_ref, usize_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    assert_invalid_call(
        "idx_mut_in",
        bool_ref.clone(),
        vec![bool_sl_mut, usize_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    assert_invalid_call(
        "idx_mut_dst",
        bool_ref_mut,
        vec![bool_sl.clone(), usize_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    assert_invalid_call(
        "idx_mismatched_dst_elem",
        u8_ref,
        vec![bool_sl, usize_ty()],
        CoreCallOp::SliceGetUncheckedIndex,
    );
    // Struct slice elements are also rejected (`!Pair.is_sized_no_ref()`).
    let pair = pair_ty();
    assert!(
        call_body(
            Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair.clone()) },
            vec![slice_ref(Mutability::Shared, pair.clone()), usize_ty()],
            CoreCallOp::SliceGetUncheckedIndex,
        )
        .is_err()
    );

    // 3. `IntFromLeBytes`: exact `[u8; bits / 8] -> Int(int_ty)` checks.
    let byte_arr = |len: usize| Ty::Array { elem: Box::new(u8_ty()), len };
    assert!(
        call_body(
            u8_ty(),
            vec![byte_arr(1)],
            CoreCallOp::IntFromLeBytes { int_ty: IntTy { width: IntWidth::I8, signed: false } },
        )
        .is_ok()
    );
    assert!(
        call_body(
            u16_ty.clone(),
            vec![byte_arr(2)],
            CoreCallOp::IntFromLeBytes { int_ty: u16_ity },
        )
        .is_ok()
    );
    assert!(
        call_body(
            i64_ty.clone(),
            vec![byte_arr(8)],
            CoreCallOp::IntFromLeBytes { int_ty: i64_ity },
        )
        .is_ok()
    );
    for (label, dst_ty, arg_tys) in [
        ("from_le_len_zero_mod8", u16_ty.clone(), vec![byte_arr(0)]),
        ("from_le_len_short", u16_ty.clone(), vec![byte_arr(1)]),
        ("from_le_len_long", u16_ty.clone(), vec![byte_arr(4)]),
        ("from_le_len_mul8", u16_ty.clone(), vec![byte_arr(128)]),
        (
            "from_le_signed_byte_elem",
            u16_ty.clone(),
            vec![Ty::Array { elem: Box::new(i8_ty), len: 2 }],
        ),
        (
            "from_le_u16_elem",
            u16_ty.clone(),
            vec![Ty::Array { elem: Box::new(u16_ty.clone()), len: 2 }],
        ),
        ("from_le_non_array_arg", u16_ty.clone(), vec![u16_ty.clone()]),
        ("from_le_bad_dst_width", u32_ty(), vec![byte_arr(2)]),
        ("from_le_bad_dst_sign", i16_ty.clone(), vec![byte_arr(2)]),
        ("from_le_empty_args", u16_ty.clone(), vec![]),
        ("from_le_two_args", u16_ty.clone(), vec![byte_arr(2), byte_arr(2)]),
    ] {
        assert_invalid_call(
            label,
            dst_ty,
            arg_tys,
            CoreCallOp::IntFromLeBytes { int_ty: u16_ity },
        );
    }

    // 4. `NumNextMultipleOf` and `NumDivCeil` (unsigned-only, `Int(ity)`
    // return, unlike `NumIsMultipleOf`).
    for (name, mk_op) in [
        ("next_multiple_of", CoreCallOp::NumNextMultipleOf as fn(IntTy) -> CoreCallOp),
        ("div_ceil", CoreCallOp::NumDivCeil as fn(IntTy) -> CoreCallOp),
    ] {
        assert!(
            call_body(u64_ty.clone(), vec![u64_ty.clone(), u64_ty.clone()], mk_op(u64_ity),)
                .is_ok()
        );
        assert_invalid_call(
            &format!("{name}_signed"),
            i64_ty.clone(),
            vec![i64_ty.clone(), i64_ty.clone()],
            mk_op(i64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_lhs"),
            u64_ty.clone(),
            vec![u32_ty(), u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_rhs"),
            u64_ty.clone(),
            vec![u64_ty.clone(), u32_ty()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bool_dst"),
            Ty::Bool,
            vec![u64_ty.clone(), u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_dst_sign"),
            i64_ty.clone(),
            vec![u64_ty.clone(), u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_arity"),
            u64_ty.clone(),
            vec![u64_ty.clone()],
            mk_op(u64_ity),
        );
    }
    // Also ensure `NumIsMultipleOf` still rejects `Int(ity)` destination
    // (preserving the `if matches!` split).
    assert_invalid_call(
        "is_multiple_of_int_dst",
        u64_ty.clone(),
        vec![u64_ty.clone(), u64_ty.clone()],
        CoreCallOp::NumIsMultipleOf(u64_ity),
    );

    // 5. `NumCheckedShl(ity)`: `(Int(ity), u32) -> Option<Int(ity)>` for
    // signed and unsigned `ity`.
    let opt_u64 = Ty::Option { elem: Box::new(u64_ty.clone()) };
    let opt_i16 = Ty::Option { elem: Box::new(i16_ty.clone()) };
    assert!(
        call_body(
            opt_u64.clone(),
            vec![u64_ty.clone(), u32_ty()],
            CoreCallOp::NumCheckedShl(u64_ity),
        )
        .is_ok()
    );
    assert!(
        call_body(opt_i16, vec![i16_ty.clone(), u32_ty()], CoreCallOp::NumCheckedShl(i16_ity),)
            .is_ok()
    );
    for (label, dst_ty, arg_tys) in [
        ("cshl_bad_lhs_width", opt_u64.clone(), vec![u32_ty(), u32_ty()]),
        ("cshl_bad_lhs_sign", opt_u64.clone(), vec![i64_ty.clone(), u32_ty()]),
        ("cshl_bad_rhs_width", opt_u64.clone(), vec![u64_ty.clone(), u64_ty.clone()]),
        ("cshl_bad_rhs_sign", opt_u64.clone(), vec![u64_ty.clone(), i32_ty.clone()]),
        ("cshl_non_option_dst", u64_ty.clone(), vec![u64_ty.clone(), u32_ty()]),
        (
            "cshl_bad_dst_inner_width",
            Ty::Option { elem: Box::new(u32_ty()) },
            vec![u64_ty.clone(), u32_ty()],
        ),
        (
            "cshl_bad_dst_inner_sign",
            Ty::Option { elem: Box::new(i64_ty.clone()) },
            vec![u64_ty.clone(), u32_ty()],
        ),
        ("cshl_bad_arity", opt_u64.clone(), vec![u64_ty.clone()]),
    ] {
        assert_invalid_call(label, dst_ty, arg_tys, CoreCallOp::NumCheckedShl(u64_ity));
    }

    // 6. `NumCountOnes` and `NumTrailingZeros`: `(Int(ity)) -> u32`.
    for (name, mk_op) in [
        ("count_ones", CoreCallOp::NumCountOnes as fn(IntTy) -> CoreCallOp),
        ("trailing_zeros", CoreCallOp::NumTrailingZeros as fn(IntTy) -> CoreCallOp),
    ] {
        assert!(call_body(u32_ty(), vec![i16_ty.clone()], mk_op(i16_ity)).is_ok());
        assert!(call_body(u32_ty(), vec![u64_ty.clone()], mk_op(u64_ity)).is_ok());
        assert_invalid_call(
            &format!("{name}_bad_lhs_sign"),
            u32_ty(),
            vec![u16_ty.clone()],
            mk_op(i16_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_lhs_width"),
            u32_ty(),
            vec![u8_ty()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_dst_width"),
            u64_ty.clone(),
            vec![u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_dst_sign"),
            i32_ty.clone(),
            vec![u64_ty.clone()],
            mk_op(u64_ity),
        );
        assert_invalid_call(
            &format!("{name}_bad_arity"),
            u32_ty(),
            vec![u64_ty.clone(), u64_ty.clone()],
            mk_op(u64_ity),
        );
    }

    // 7. `NumNextPowerOfTwo(ity)`: unsigned-only `(Int(ity)) -> Int(ity)`.
    assert!(call_body(
        u16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    )
    .is_ok());
    assert_invalid_call(
        "npot_signed_ity",
        i16_ty.clone(),
        vec![i16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(i16_ity),
    );
    assert_invalid_call(
        "npot_bad_lhs_width",
        u16_ty.clone(),
        vec![u32_ty()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );
    assert_invalid_call(
        "npot_bad_lhs_sign",
        u16_ty.clone(),
        vec![i16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );
    assert_invalid_call(
        "npot_bad_dst_width",
        u32_ty(),
        vec![u16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );
    assert_invalid_call(
        "npot_bad_dst_sign",
        i16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );
    assert_invalid_call(
        "npot_bad_arity",
        u16_ty.clone(),
        vec![u16_ty.clone(), u16_ty.clone()],
        CoreCallOp::NumNextPowerOfTwo(u16_ity),
    );

    // `NonZero<Int>`, `NumIsPowerOfTwo`, and `NonZero::{get,new,...}`
    let nz_u16_ty = Ty::NonZero(u16_ity);
    let nz_i16_ty = Ty::NonZero(i16_ity);
    assert!(nz_u16_ty.is_retag_noop());
    assert!(nz_u16_ty.is_sized());
    assert!(nz_u16_ty.is_supported_v2_data());
    assert!(!nz_u16_ty.is_supported_scalar_or_unit());
    assert!(nz_u16_ty.is_sized_no_ref());
    assert!(!nz_u16_ty.is_option_payload_supported_v2());
    assert!(nz_u16_ty.is_profile_v2());
    assert_eq!(nz_u16_ty.v2_layout(), Some((2, 1)));
    assert!(validate_constant(&nz_u16_ty, &ConstLit::Scalar { bits: 1 }).is_ok());
    assert!(validate_constant(&nz_u16_ty, &ConstLit::Scalar { bits: 0 }).is_err());
    assert!(validate_constant(&nz_u16_ty, &ConstLit::Scalar { bits: 0x1_0000 }).is_err());

    assert!(call_body(Ty::Bool, vec![u16_ty.clone()], CoreCallOp::NumIsPowerOfTwo(u16_ity)).is_ok());
    assert_invalid_call(
        "is_pot_signed",
        Ty::Bool,
        vec![i16_ty.clone()],
        CoreCallOp::NumIsPowerOfTwo(i16_ity),
    );
    assert!(call_body(u16_ty.clone(), vec![nz_u16_ty.clone()], CoreCallOp::NonZeroGet(u16_ity)).is_ok());
    assert_invalid_call(
        "nz_get_int_arg",
        u16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NonZeroGet(u16_ity),
    );
    assert!(call_body(
        nz_u16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NonZeroNewUnchecked(u16_ity),
    )
    .is_ok());
    assert_invalid_call(
        "nz_new_unchecked_bad_dst",
        nz_i16_ty,
        vec![i16_ty.clone()],
        CoreCallOp::NonZeroNewUnchecked(u16_ity),
    );
    let opt_nz_adt = AdtEnumTy::try_new(
        9901,
        false,
        2,
        1,
        u16_ity,
        vec![0, 1],
        0,
        u16_ity,
        (0, u16::MAX as u128),
        AdtTagEncoding::Niche {
            untagged: 1,
            first: 0,
            last: 0,
            start: 0,
        },
        vec![
            Ty::Struct(StructTy::try_new(9902, 2, 1, vec![], vec![]).unwrap()),
            Ty::Struct(StructTy::try_new(9903, 2, 1, vec![0], vec![nz_u16_ty.clone()]).unwrap()),
        ],
    )
    .unwrap();
    let opt_nz_ty = Ty::AdtEnum(Box::new(opt_nz_adt));
    assert!(call_body(
        opt_nz_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NonZeroNew(u16_ity),
    )
    .is_ok());
    assert!(call_body(
        nz_u16_ty.clone(),
        vec![opt_nz_ty],
        CoreCallOp::OptionUnwrap { inner: nz_u16_ty },
    )
    .is_ok());
    assert_invalid_call(
        "nz_new_bad_dst",
        u16_ty.clone(),
        vec![u16_ty.clone()],
        CoreCallOp::NonZeroNew(u16_ity),
    );
    let opt_u16_adt = AdtEnumTy::try_new(
        9904,
        false,
        2,
        1,
        u16_ity,
        vec![0, 1],
        0,
        u16_ity,
        (0, u16::MAX as u128),
        AdtTagEncoding::Niche {
            untagged: 1,
            first: 0,
            last: 0,
            start: 0,
        },
        vec![
            Ty::Struct(StructTy::try_new(9905, 2, 1, vec![], vec![]).unwrap()),
            Ty::Struct(StructTy::try_new(9906, 2, 1, vec![0], vec![u16_ty.clone()]).unwrap()),
        ],
    )
    .unwrap();
    assert_invalid_call(
        "option_unwrap_non_nonzero_adt_enum",
        u16_ty.clone(),
        vec![Ty::AdtEnum(Box::new(opt_u16_adt))],
        CoreCallOp::OptionUnwrap { inner: u16_ty.clone() },
    );

    // 8. `NumOverflowingMul(ity)`: `(Int, Int) -> OverflowPair(ity)`.
    assert!(
        call_body(
            Ty::OverflowPair(u64_ity),
            vec![u64_ty.clone(), u64_ty.clone()],
            CoreCallOp::NumOverflowingMul(u64_ity),
        )
        .is_ok()
    );
    assert!(
        call_body(
            Ty::OverflowPair(i32_ity),
            vec![i32_ty.clone(), i32_ty.clone()],
            CoreCallOp::NumOverflowingMul(i32_ity),
        )
        .is_ok()
    );
    assert_invalid_call(
        "omul_bad_lhs",
        Ty::OverflowPair(u64_ity),
        vec![u32_ty(), u64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );
    assert_invalid_call(
        "omul_bad_rhs",
        Ty::OverflowPair(u64_ity),
        vec![u64_ty.clone(), i64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );
    assert_invalid_call(
        "omul_bad_dst_pair_ty",
        Ty::OverflowPair(i64_ity),
        vec![u64_ty.clone(), u64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );
    assert_invalid_call(
        "omul_tuple_dst",
        Ty::Tuple { fields: vec![u64_ty.clone(), Ty::Bool] },
        vec![u64_ty.clone(), u64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );
    assert_invalid_call(
        "omul_bad_arity",
        Ty::OverflowPair(u64_ity),
        vec![u64_ty.clone()],
        CoreCallOp::NumOverflowingMul(u64_ity),
    );

    // 9. `MemSizeOf { ty }`: `is_sized()`, `is_supported_v2_local()`,
    // `v2_layout().is_some()`, and `dst_ty == usize_ty`.
    assert!(
        call_body(usize_ty(), vec![], CoreCallOp::MemSizeOf { ty: u64_ty.clone() }).is_ok()
    );
    assert!(call_body(usize_ty(), vec![], CoreCallOp::MemSizeOf { ty: opt_u64 }).is_ok());
    let struct_size_body =
        call_body(usize_ty(), vec![], CoreCallOp::MemSizeOf { ty: pair.clone() }).unwrap();
    let mut struct_ids = BTreeSet::new();
    struct_size_body.collect_struct_ids(&mut struct_ids);
    assert_eq!(struct_ids, BTreeSet::from([77]));
    let size_term = Terminator::CoreCall {
        op: CoreCallOp::MemSizeOf { ty: pair.clone() },
        args: vec![],
        dst: place(0, vec![]),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    assert_eq!(size_term.ast_nodes(), 2 + pair.ast_nodes() + place(0, vec![]).ast_nodes());

    // Unsized (`!is_sized()`).
    assert_invalid_call(
        "sizeof_unsized_slice",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: Ty::Slice { elem: Box::new(u8_ty()) } },
    );
    assert_invalid_call(
        "sizeof_unsized_str",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: Ty::Str },
    );
    // Sized with `v2_layout` (`Some((8, 3))`), `!is_supported_v2_local()`.
    let nested_ref = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Ref {
            mutability: Mutability::Mut,
            pointee: Box::new(Ty::Bool),
        }),
    };
    assert!(
        nested_ref.is_sized()
            && nested_ref.v2_layout().is_some()
            && !nested_ref.is_supported_v2_local()
    );
    assert_invalid_call(
        "sizeof_unsupported_v2_local",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: nested_ref },
    );
    // Sized + `is_supported_v2_local()`, but `v2_layout().is_none()`
    // (`(u8, u16)` and `Option<&u8>`).
    let local_tuple = Ty::Tuple { fields: vec![u8_ty(), u16_ty.clone()] };
    assert!(
        local_tuple.is_sized()
            && local_tuple.is_supported_v2_local()
            && local_tuple.v2_layout().is_none()
    );
    assert_invalid_call(
        "sizeof_tuple_no_v2_layout",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: local_tuple.clone() },
    );
    let opt_ref = Ty::Option {
        elem: Box::new(Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) }),
    };
    assert!(
        opt_ref.is_sized() && opt_ref.is_supported_v2_local() && opt_ref.v2_layout().is_none()
    );
    assert_invalid_call(
        "sizeof_option_ref_no_v2_layout",
        usize_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: opt_ref },
    );
    // Bad destination type (`dst_ty != usize_ty`) and non-empty arguments.
    assert_invalid_call(
        "sizeof_bad_dst_width",
        u32_ty(),
        vec![],
        CoreCallOp::MemSizeOf { ty: u64_ty.clone() },
    );
    assert_invalid_call(
        "sizeof_bad_dst_sign",
        isize_signed,
        vec![],
        CoreCallOp::MemSizeOf { ty: u64_ty.clone() },
    );
    assert_invalid_call(
        "sizeof_non_empty_args",
        usize_ty(),
        vec![u64_ty.clone()],
        CoreCallOp::MemSizeOf { ty: u8_ty() },
    );

    // 10. `MemZeroed`, `MemSizeOfVal`, `StrAsBytes`, `PtrCast`, and
    // `Int{To,From}{Be,Ne}Bytes`.
    assert!(call_body(u32_ty(), vec![], CoreCallOp::MemZeroed { ty: u32_ty() }).is_ok());
    assert!(call_body(pair.clone(), vec![], CoreCallOp::MemZeroed { ty: pair.clone() }).is_ok());
    assert_invalid_call(
        "mem_zeroed_overflow_pair",
        Ty::OverflowPair(u64_ity),
        vec![],
        CoreCallOp::MemZeroed { ty: Ty::OverflowPair(u64_ity) },
    );
    assert_invalid_call(
        "mem_zeroed_tuple",
        local_tuple.clone(),
        vec![],
        CoreCallOp::MemZeroed { ty: local_tuple },
    );
    assert_invalid_call(
        "mem_zeroed_vec",
        Ty::Vec { elem: Box::new(u8_ty()) },
        vec![],
        CoreCallOp::MemZeroed { ty: Ty::Vec { elem: Box::new(u8_ty()) } },
    );

    let shared_str_ty = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    let shared_u8_slice_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
    };
    let shared_u16_slice_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u16_ty.clone()) }),
    };
    assert!(
        call_body(
            usize_ty(),
            vec![shared_str_ty.clone()],
            CoreCallOp::MemSizeOfVal { pointee: Ty::Str },
        )
        .is_ok()
    );
    assert!(
        call_body(
            usize_ty(),
            vec![shared_u16_slice_ty.clone()],
            CoreCallOp::MemSizeOfVal { pointee: Ty::Slice { elem: Box::new(u16_ty.clone()) } },
        )
        .is_ok()
    );
    assert!(
        call_body(
            usize_ty(),
            vec![Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair.clone()) }],
            CoreCallOp::MemSizeOfVal { pointee: pair },
        )
        .is_ok()
    );
    assert_invalid_call(
        "size_of_val_mut_ref",
        usize_ty(),
        vec![Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(u32_ty()) }],
        CoreCallOp::MemSizeOfVal { pointee: u32_ty() },
    );

    assert!(
        call_body(shared_u8_slice_ty.clone(), vec![shared_str_ty.clone()], CoreCallOp::StrAsBytes)
            .is_ok()
    );
    assert_invalid_call(
        "str_as_bytes_bad_arg",
        shared_u8_slice_ty,
        vec![shared_u16_slice_ty],
        CoreCallOp::StrAsBytes,
    );

    let raw_const_u16_slice = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u16_ty.clone()) }),
    };
    let raw_const_u8 = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u8_ty()),
    };
    let raw_mut_u32 = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u32_ty()),
    };
    let raw_mut_u8 = Ty::RawPtr {
        mutability: Mutability::Mut,
        pointee: Box::new(u8_ty()),
    };
    assert!(
        call_body(
            raw_const_u8.clone(),
            vec![raw_const_u16_slice.clone()],
            CoreCallOp::PtrCast { mutability: Mutability::Shared },
        )
        .is_ok()
    );
    assert!(
        call_body(
            raw_mut_u8.clone(),
            vec![raw_mut_u32],
            CoreCallOp::PtrCast { mutability: Mutability::Mut },
        )
        .is_ok()
    );
    assert_invalid_call(
        "ptr_cast_mut_mismatch",
        raw_const_u8,
        vec![Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u32_ty()) }],
        CoreCallOp::PtrCast { mutability: Mutability::Shared },
    );
    assert_invalid_call(
        "ptr_cast_const_to_mut_via_shared_op",
        raw_mut_u8.clone(),
        vec![Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty()) }],
        CoreCallOp::PtrCast { mutability: Mutability::Shared },
    );
    assert_invalid_call(
        "ptr_cast_const_to_mut_via_mut_op",
        raw_mut_u8,
        vec![Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty()) }],
        CoreCallOp::PtrCast { mutability: Mutability::Mut },
    );
    assert_invalid_call(
        "ptr_cast_unsized_dst",
        raw_const_u16_slice.clone(),
        vec![raw_const_u16_slice],
        CoreCallOp::PtrCast { mutability: Mutability::Shared },
    );

    let u32_ity = IntTy { width: IntWidth::I32, signed: false };
    let u32_bytes = Ty::Array { elem: Box::new(u8_ty()), len: 4 };
    assert!(
        call_body(
            u32_bytes.clone(),
            vec![u32_ty()],
            CoreCallOp::IntToBeBytes { int_ty: u32_ity },
        )
        .is_ok()
    );
    assert!(
        call_body(
            u32_ty(),
            vec![u32_bytes.clone()],
            CoreCallOp::IntFromBeBytes { int_ty: u32_ity },
        )
        .is_ok()
    );
    assert!(
        call_body(
            u32_bytes.clone(),
            vec![u32_ty()],
            CoreCallOp::IntToNeBytes { int_ty: u32_ity },
        )
        .is_ok()
    );
    assert!(
        call_body(
            u32_ty(),
            vec![u32_bytes],
            CoreCallOp::IntFromNeBytes { int_ty: u32_ity },
        )
        .is_ok()
    );
}

#[test]
fn call_via_ref_partial_eq_is_typed_against_its_callee() {
    // `<&Pair as PartialEq>::eq(move _3, move _4)` with `_3, _4: &&Pair`,
    // executed as `<Pair as PartialEq>::eq(*_3, *_4)`.
    let pair_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ty()) };
    let pair_ref_ref =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ref.clone()) };
    let eq = |ret: Ty| {
        single_block_body(
            2,
            vec![ret, pair_ref.clone(), pair_ref.clone()],
            vec![],
            Terminator::Ret,
            "rust-path-v1::<Pair as PartialEq>::eq",
        )
        .unwrap()
    };
    let caller = |dst_ty: Ty, arg_ty: Ty, negate: bool| {
        single_block_body(
            2,
            vec![dst_ty, pair_ref.clone(), pair_ref.clone(), arg_ty.clone(), arg_ty],
            vec![],
            Terminator::CallVia {
                via: CallVia::RefPartialEq { negate },
                callee: 1,
                args: vec![Operand::Move { local: 3 }, Operand::Move { local: 4 }],
                dst: 0,
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::same",
        )
    };
    let scope = || Scope::Crate { excluded_traits: BTreeSet::new() };
    let body = caller(Ty::Bool, pair_ref_ref.clone(), true).unwrap();
    assert!(body.uses_profile_v2());
    let program = Program::try_new(scope(), vec![body, eq(Ty::Bool)]).unwrap();
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("(Trusted.MirAst.TerminatorKind.callVia\n"), "{rendered}");
    assert!(rendered.contains("(Trusted.MirAst.CallVia.refPartialEq true)"), "{rendered}");
    // The callee must return `bool`.
    let body = caller(Ty::Bool, pair_ref_ref.clone(), false).unwrap();
    assert!(Program::try_new(scope(), vec![body, eq(u8_ty())]).is_err());
    // The arguments must be `&&A` and the destination `bool`.
    assert!(caller(Ty::Bool, pair_ref.clone(), false).is_err());
    assert!(caller(u8_ty(), pair_ref_ref, false).is_err());
}

#[test]
fn call_via_partial_ord_is_typed_against_its_callee() {
    // `PartialOrd::ge(move _3, move _4)` with `_3, _4: &Pair`, executed as
    // `<Pair as PartialOrd>::partial_cmp(_3, _4)`.
    let pair_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ty()) };
    // `Option<Ordering>`, whose `None` is the niche value 2 of the `i8`
    // tag of `Ordering`.
    let opt_ord = Ty::AdtEnum(Box::new(
        AdtEnumTy::try_new(
            90,
            false,
            1,
            0,
            IntTy { width: IntWidth::Isize, signed: true },
            vec![0, 1],
            0,
            IntTy { width: IntWidth::I8, signed: true },
            (254, 1),
            AdtTagEncoding::Niche { untagged: 1, first: 0, last: 0, start: 254 },
            vec![
                Ty::Struct(StructTy::try_new(91, 1, 0, vec![], vec![]).unwrap()),
                Ty::Struct(StructTy::try_new(92, 1, 0, vec![0], vec![Ty::Ordering]).unwrap()),
            ],
        )
        .unwrap(),
    ));
    let partial_cmp = |ret: Ty| {
        single_block_body(
            2,
            vec![ret, pair_ref.clone(), pair_ref.clone()],
            vec![],
            Terminator::Ret,
            "rust-path-v1::<Pair as PartialOrd>::partial_cmp",
        )
        .unwrap()
    };
    let caller = |dst_ty: Ty, arg_ty: Ty| {
        single_block_body(
            2,
            vec![dst_ty, pair_ref.clone(), pair_ref.clone(), arg_ty.clone(), arg_ty],
            vec![],
            Terminator::CallVia {
                via: CallVia::PartialOrd { greater: true, or_equal: true },
                callee: 1,
                args: vec![Operand::Move { local: 3 }, Operand::Move { local: 4 }],
                dst: 0,
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::ge",
        )
    };
    let scope = || Scope::Crate { excluded_traits: BTreeSet::new() };
    let body = caller(Ty::Bool, pair_ref.clone()).unwrap();
    assert!(body.uses_profile_v2());
    let program = Program::try_new(scope(), vec![body, partial_cmp(opt_ord.clone())]).unwrap();
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("(Trusted.MirAst.CallVia.partialOrd true true)"), "{rendered}");
    // The callee must return `Option<Ordering>`.
    let body = caller(Ty::Bool, pair_ref.clone()).unwrap();
    assert!(Program::try_new(scope(), vec![body, partial_cmp(Ty::Bool)]).is_err());
    // The arguments must be `&A` and the destination `bool`.
    let pair_ref_ref =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair_ref.clone()) };
    assert!(caller(Ty::Bool, pair_ref_ref).is_err());
    assert!(caller(u8_ty(), pair_ref.clone()).is_err());
}

#[test]
fn call_via_box_clone_is_typed_against_its_callee() {
    // `<Box<Pair> as Clone>::clone(move _1)` with `_1: &Box<Pair>`,
    // executed as a call of `<Pair as Clone>::clone(&**_1)`.
    let pair = pair_ty();
    let pair_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(pair.clone()) };
    let boxed = Ty::Box { pointee: Box::new(pair.clone()) };
    let box_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(boxed.clone()) };
    let clone = |ret: Ty| {
        single_block_body(
            1,
            vec![ret, pair_ref.clone()],
            vec![],
            Terminator::Ret,
            "rust-path-v1::<Pair as Clone>::clone",
        )
        .unwrap()
    };
    let caller = |dst_ty: Ty, arg_ty: Ty| {
        single_block_body(
            1,
            vec![dst_ty, arg_ty],
            vec![],
            Terminator::CallVia {
                via: CallVia::BoxClone { pointee: pair.clone() },
                callee: 1,
                args: vec![Operand::Move { local: 1 }],
                dst: 0,
                target: Some(1),
                unwind: UnwindAction::Continue,
            },
            "rust-path-v1::dup",
        )
    };
    let scope = || Scope::Crate { excluded_traits: BTreeSet::new() };
    let body = caller(boxed.clone(), box_ref.clone()).unwrap();
    let program = Program::try_new(scope(), vec![body, clone(pair.clone())]).unwrap();
    let rendered = crate::lean::render(&program);
    assert!(rendered.contains("(Trusted.MirAst.CallVia.boxClone "), "{rendered}");
    // The callee must return the pointee.
    let body = caller(boxed.clone(), box_ref.clone()).unwrap();
    assert!(Program::try_new(scope(), vec![body, clone(u8_ty())]).is_err());
    // The argument must be `&Box<T>` and the destination `Box<T>`.
    assert!(caller(boxed.clone(), pair_ref).is_err());
    assert!(caller(u8_ty(), box_ref).is_err());
}

#[test]
fn array_index_range_and_range_from_validators_cover_ok_and_malformed_ir() {
    let usize_ty = Ty::Int(IntTy {
        width: IntWidth::Isize,
        signed: false,
    });
    let u8_ty = Ty::Int(IntTy {
        width: IntWidth::I8,
        signed: false,
    });
    let u16_ty = Ty::Int(IntTy {
        width: IntWidth::I16,
        signed: false,
    });
    let range_usize = Ty::Range {
        elem: Box::new(usize_ty.clone()),
    };
    let range_from_usize = Ty::RangeFrom {
        elem: Box::new(usize_ty.clone()),
    };

    let mk_body = |op: CoreCallOp, in_ty: Ty, idx_ty: Ty, dst_ty: Ty| {
        Body::try_new(
            2,
            false,
            vec![dst_ty, in_ty, idx_ty],
            vec![
                Block {
                    statements: vec![],
                    terminator: Terminator::CoreCall {
                        op,
                        args: vec![Operand::Move { local: 1 }, Operand::Move { local: 2 }],
                        dst: Place {
                            local: 0,
                            projection: vec![],
                        },
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                },
                Block {
                    statements: vec![],
                    terminator: Terminator::Ret,
                },
            ],
            "rust-path-v1::arr_idx_test".into(),
        )
    };
    let assert_invalid = |label: &str, op: CoreCallOp, in_ty: Ty, idx_ty: Ty, dst_ty: Ty| {
        let err = mk_body(op, in_ty, idx_ty, dst_ty)
            .expect_err(&format!("{label}: expected CoreCall rejection"));
        assert!(err.contains("invalid CoreCall"), "{label}: unexpected error `{err}`");
    };

    for mutability in [Mutability::Shared, Mutability::Mut] {
        let arr_ref = Ty::Ref {
            mutability,
            pointee: Box::new(Ty::Array {
                elem: Box::new(u8_ty.clone()),
                len: 8,
            }),
        };
        let max_arr_ref = Ty::Ref {
            mutability,
            pointee: Box::new(Ty::Array {
                elem: Box::new(u8_ty.clone()),
                len: isize::MAX as usize,
            }),
        };
        let slice_ref = Ty::Ref {
            mutability,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(u8_ty.clone()),
            }),
        };
        assert!(mk_body(
            CoreCallOp::SliceIndexRange {
                mutability,
                elem: u8_ty.clone(),
            },
            arr_ref.clone(),
            range_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRange {
                mutability,
                elem: u8_ty.clone(),
            },
            max_arr_ref.clone(),
            range_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRange {
                mutability,
                elem: u8_ty.clone(),
            },
            slice_ref.clone(),
            range_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRangeFrom {
                mutability,
                elem: u8_ty.clone(),
            },
            arr_ref,
            range_from_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRangeFrom {
                mutability,
                elem: u8_ty.clone(),
            },
            max_arr_ref,
            range_from_usize.clone(),
            slice_ref.clone(),
        )
        .is_ok());
        assert!(mk_body(
            CoreCallOp::SliceIndexRangeFrom {
                mutability,
                elem: u8_ty.clone(),
            },
            slice_ref.clone(),
            range_from_usize.clone(),
            slice_ref,
        )
        .is_ok());
    }

    // Negative: shared array ref cannot satisfy IndexMut op.
    let shared_u8_arr = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array {
            elem: Box::new(u8_ty.clone()),
            len: 8,
        }),
    };
    let mut_u8_slice = Ty::Ref {
        mutability: Mutability::Mut,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    assert_invalid(
        "range_mut_mismatch",
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Mut,
            elem: u8_ty.clone(),
        },
        shared_u8_arr.clone(),
        range_usize.clone(),
        mut_u8_slice.clone(),
    );
    assert_invalid(
        "range_from_mut_mismatch",
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Mut,
            elem: u8_ty.clone(),
        },
        shared_u8_arr,
        range_from_usize.clone(),
        mut_u8_slice,
    );

    // Negative: mismatched element type between array and op.
    let shared_u16_arr = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array {
            elem: Box::new(u16_ty.clone()),
            len: 4,
        }),
    };
    let shared_u8_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u8_ty.clone()),
        }),
    };
    assert_invalid(
        "range_elem_mismatch",
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Shared,
            elem: u8_ty.clone(),
        },
        shared_u16_arr.clone(),
        range_usize.clone(),
        shared_u8_slice.clone(),
    );
    assert_invalid(
        "range_from_elem_mismatch",
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Shared,
            elem: u8_ty.clone(),
        },
        shared_u16_arr,
        range_from_usize.clone(),
        shared_u8_slice.clone(),
    );

    // Negative: overflowing array layout (`> isize::MAX` or `None`).
    let over_isize_arr = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array {
            elem: Box::new(u8_ty.clone()),
            len: (isize::MAX as usize) + 1,
        }),
    };
    let over_usize_u16_arr = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Array {
            elem: Box::new(u16_ty.clone()),
            len: usize::MAX / 2 + 1,
        }),
    };
    let shared_u16_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice {
            elem: Box::new(u16_ty.clone()),
        }),
    };
    assert_invalid(
        "range_over_isize",
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Shared,
            elem: u8_ty.clone(),
        },
        over_isize_arr.clone(),
        range_usize.clone(),
        shared_u8_slice.clone(),
    );
    assert_invalid(
        "range_from_over_isize",
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Shared,
            elem: u8_ty,
        },
        over_isize_arr,
        range_from_usize.clone(),
        shared_u8_slice,
    );
    assert_invalid(
        "range_layout_none",
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Shared,
            elem: u16_ty.clone(),
        },
        over_usize_u16_arr.clone(),
        range_usize.clone(),
        shared_u16_slice.clone(),
    );
    assert_invalid(
        "range_from_layout_none",
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Shared,
            elem: u16_ty,
        },
        over_usize_u16_arr,
        range_from_usize.clone(),
        shared_u16_slice,
    );

    // Negative: Option<u64> array is not yet an admitted array pointee.
    let opt_u64 = Ty::Option {
        elem: Box::new(Ty::Int(IntTy {
            width: IntWidth::I64,
            signed: false,
        })),
    };
    assert!(mk_body(
        CoreCallOp::SliceIndexRange {
            mutability: Mutability::Shared,
            elem: opt_u64.clone(),
        },
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Array {
                elem: Box::new(opt_u64.clone()),
                len: 2,
            }),
        },
        range_usize,
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(opt_u64.clone()),
            }),
        },
    )
    .is_err());
    assert!(mk_body(
        CoreCallOp::SliceIndexRangeFrom {
            mutability: Mutability::Shared,
            elem: opt_u64.clone(),
        },
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Array {
                elem: Box::new(opt_u64.clone()),
                len: 2,
            }),
        },
        range_from_usize,
        Ty::Ref {
            mutability: Mutability::Shared,
            pointee: Box::new(Ty::Slice {
                elem: Box::new(opt_u64),
            }),
        },
    )
    .is_err());
}

#[test]
fn option_box_str_v2_layout_matches_wide_box_str() {
    let box_str = Ty::Box { pointee: Box::new(Ty::Str) };
    let opt_box_str = Ty::Option { elem: Box::new(box_str.clone()) };
    assert_eq!(box_str.v2_layout(), Some((16, 3)));
    assert_eq!(opt_box_str.v2_layout(), Some((16, 3)));
}

#[test]
fn external_stub_body_validates_signature_and_selects_profile_v2() {
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let stub = Body::try_new_external_stub(
        1,
        true,
        vec![u32_ty.clone(), u32_ty.clone()],
        "rust-path-v1::ext_helper".into(),
    )
    .unwrap();
    assert!(stub.is_external());
    assert!(stub.blocks().is_empty());
    assert!(stub.uses_profile_v2());
    let stub_json = serde_json::to_value(&stub).unwrap();
    assert_eq!(stub_json["is_external"], true);

    let normal = Body::try_new(
        0,
        false,
        vec![Ty::Unit],
        vec![Block { statements: vec![], terminator: Terminator::Ret }],
        "rust-path-v1::portable".into(),
    )
    .unwrap();
    assert!(!normal.is_external());
    let normal_json = serde_json::to_value(&normal).unwrap();
    assert!(normal_json.get("is_external").is_none());

    let prog = Program::try_new(
        Scope::Crate { excluded_traits: BTreeSet::new() },
        vec![normal, stub],
    )
    .unwrap();
    assert_eq!(prog.mir_profile_version(), 2);

    // Reject empty identity, wrong local count, mixed ref/raw-ptr, and
    // `&&int`.
    assert!(
        Body::try_new_external_stub(0, false, vec![Ty::Unit], String::new()).is_err()
    );
    assert!(
        Body::try_new_external_stub(
            1,
            false,
            vec![u32_ty.clone(), u32_ty.clone(), u32_ty.clone()],
            "rust-path-v1::extra_local".into(),
        )
        .is_err()
    );
    let shared_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(u32_ty.clone()),
    };
    let raw_ptr = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(u32_ty.clone()),
    };
    assert!(
        Body::try_new_external_stub(
            2,
            true,
            vec![u32_ty, shared_ref.clone(), raw_ptr],
            "rust-path-v1::mixed_ref_ptr".into(),
        )
        .is_err()
    );
    let nested_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(shared_ref),
    };
    assert!(
        Body::try_new_external_stub(
            1,
            false,
            vec![Ty::Unit, nested_ref],
            "rust-path-v1::nested_ref".into(),
        )
        .is_err()
    );
}

#[test]
fn str_ref_rejected_in_nested_ref_and_ref_enum_v2() {
    let shared_str = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Str),
    };
    assert!(shared_str.is_supported_v2_local());
    assert!(!shared_str.is_ref_enum_field_v2());

    let nested_str = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(shared_str),
    };
    assert!(!nested_str.is_supported_v2_local());
}

#[test]
fn validate_constant_admits_heap_free_rec_adt_variant_and_refuses_heap_variant() {
    let v_empty = Ty::Struct(StructTy::try_new(901, 16, 3, vec![], vec![]).unwrap());
    let v_rec = Ty::Struct(
        StructTy::try_new(
            902,
            16,
            3,
            vec![8],
            vec![Ty::Box { pointee: Box::new(Ty::RecSelf { id: 900 }) }],
        )
        .unwrap(),
    );
    let adt = AdtEnumTy::try_new(
        900,
        true,
        16,
        3,
        IntTy { width: IntWidth::Isize, signed: true },
        vec![0, 1],
        0,
        IntTy { width: IntWidth::I8, signed: false },
        (0, 1),
        AdtTagEncoding::Direct,
        vec![v_empty, v_rec],
    )
    .unwrap();
    let rec_ty = Ty::RecAdt { id: 900, defn: Box::new(Ty::AdtEnum(Box::new(adt))) };
    let mut empty_bytes = vec![RodataByte::Uninit; 16];
    empty_bytes[0] = RodataByte::Init { byte: 0 };
    let mut rec_bytes = vec![RodataByte::Uninit; 16];
    rec_bytes[0] = RodataByte::Init { byte: 1 };

    assert!(
        validate_constant(&rec_ty, &ConstLit::RodataBytes { bytes: empty_bytes.clone() })
            .is_ok()
    );
    assert!(
        validate_constant(&rec_ty, &ConstLit::RodataBytes { bytes: rec_bytes.clone() })
            .is_err()
    );
    let ref_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(rec_ty.clone()),
    };
    assert!(
        validate_constant(
            &ref_ty,
            &ConstLit::RodataRef {
                bytes: empty_bytes.clone(),
                align_log2: 3,
                offset_bytes: 0,
                slice_len: None,
            },
        )
        .is_ok()
    );
    assert!(
        validate_constant(
            &ref_ty,
            &ConstLit::RodataRef {
                bytes: rec_bytes,
                align_log2: 3,
                offset_bytes: 0,
                slice_len: None,
            },
        )
        .is_err()
    );
    // Raw pointers into `.rodata` stay restricted to pure V2 data types.
    let raw_ptr_ty = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(rec_ty),
    };
    assert!(
        validate_constant(
            &raw_ptr_ty,
            &ConstLit::RodataRef {
                bytes: empty_bytes,
                align_log2: 3,
                offset_bytes: 0,
                slice_len: None,
            },
        )
        .is_err()
    );

    // Niche-encoded Box-null recursive enum `{ A(Box<Self>), B }`:
    // tag 0 selects heap-free variant `B` (admitted), non-zero tag 8
    // selects `A(Box<Self>)` (refused), and uninit tag is refused.
    let niche_v_rec = Ty::Struct(
        StructTy::try_new(
            911,
            8,
            3,
            vec![0],
            vec![Ty::Box { pointee: Box::new(Ty::RecSelf { id: 910 }) }],
        )
        .unwrap(),
    );
    let niche_v_empty = Ty::Struct(StructTy::try_new(912, 8, 3, vec![], vec![]).unwrap());
    let niche_adt = AdtEnumTy::try_new(
        910,
        true,
        8,
        3,
        IntTy { width: IntWidth::Isize, signed: true },
        vec![0, 1],
        0,
        IntTy { width: IntWidth::I64, signed: false },
        (1, u64::MAX as u128),
        AdtTagEncoding::Niche { untagged: 0, first: 1, last: 1, start: 0 },
        vec![niche_v_rec, niche_v_empty],
    )
    .unwrap();
    let niche_rec_ty = Ty::RecAdt { id: 910, defn: Box::new(Ty::AdtEnum(Box::new(niche_adt))) };
    let niche_empty_bytes = vec![RodataByte::Init { byte: 0 }; 8];
    let mut niche_rec_bytes = vec![RodataByte::Init { byte: 0 }; 8];
    niche_rec_bytes[0] = RodataByte::Init { byte: 8 };
    let niche_uninit_bytes = vec![RodataByte::Uninit; 8];
    assert!(
        validate_constant(
            &niche_rec_ty,
            &ConstLit::RodataBytes { bytes: niche_empty_bytes },
        )
        .is_ok()
    );
    assert!(
        validate_constant(
            &niche_rec_ty,
            &ConstLit::RodataBytes { bytes: niche_rec_bytes },
        )
        .is_err()
    );
    assert!(
        validate_constant(
            &niche_rec_ty,
            &ConstLit::RodataBytes { bytes: niche_uninit_bytes },
        )
        .is_err()
    );

    // Heap-free non-recursive payload enum carrying `Option<u32>` (e.g.
    // `Result<Option<u32>, ()>::Ok(Some(5))`) remains admitted as a
    // `.rodataBytes` constant.
    let opt_u32 = Ty::Option {
        elem: Box::new(Ty::Int(IntTy { width: IntWidth::I32, signed: false })),
    };
    let v_ok_opt =
        Ty::Struct(StructTy::try_new(921, 12, 2, vec![4], vec![opt_u32]).unwrap());
    let v_err_unit = Ty::Struct(StructTy::try_new(922, 12, 2, vec![], vec![]).unwrap());
    let res_opt_adt = AdtEnumTy::try_new(
        920,
        false,
        12,
        2,
        IntTy { width: IntWidth::Isize, signed: true },
        vec![0, 1],
        0,
        IntTy { width: IntWidth::I8, signed: false },
        (0, 1),
        AdtTagEncoding::Direct,
        vec![v_ok_opt, v_err_unit],
    )
    .unwrap();
    let res_opt_ty = Ty::AdtEnum(Box::new(res_opt_adt));
    let mut res_opt_bytes = vec![RodataByte::Init { byte: 0 }; 12];
    res_opt_bytes[4] = RodataByte::Init { byte: 1 };
    res_opt_bytes[8] = RodataByte::Init { byte: 5 };
    assert!(
        validate_constant(&res_opt_ty, &ConstLit::RodataBytes { bytes: res_opt_bytes })
            .is_ok()
    );
}

#[test]
fn raw_ptr_core_calls_enforce_move_definitely_disjoint() {
    let u32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
    let raw_const_u32 =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u32_ty.clone()) };
    let raw_mut_u32 =
        Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u32_ty.clone()) };
    let pair_ptr_ty = Ty::Tuple { fields: vec![raw_const_u32.clone()] };
    let mk_body = |local_tys: Vec<Ty>, op: CoreCallOp, args: Vec<Operand>, dst_local: u32| {
        Body::try_new(
            1,
            true,
            local_tys,
            vec![
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::CoreCall {
                        op,
                        args,
                        dst: Place { local: dst_local, projection: Vec::new() },
                        target: Some(1),
                        unwind: UnwindAction::Continue,
                    },
                },
                Block { statements: Vec::new(), terminator: Terminator::Ret },
            ],
            "demo::ptr_move_disjoint".into(),
        )
    };

    // 1. Projected `CopyPlace` is accepted (matches
    //    `moveDefinitelyDisjoint`).
    assert!(
        mk_body(
            vec![u32_ty.clone(), pair_ptr_ty.clone()],
            CoreCallOp::PtrReadUnaligned {
                mutability: Mutability::Shared,
                ty: u32_ty.clone(),
            },
            vec![Operand::CopyPlace {
                place: Place {
                    local: 1,
                    projection: vec![PlaceElem::Field {
                        index: 0,
                        ty: raw_const_u32.clone(),
                    }],
                },
            }],
            0,
        )
        .is_ok()
    );

    // 2. Projected `MovePlace` is rejected fail-closed.
    let err_mp = mk_body(
        vec![u32_ty.clone(), pair_ptr_ty],
        CoreCallOp::PtrReadUnaligned {
            mutability: Mutability::Shared,
            ty: u32_ty.clone(),
        },
        vec![Operand::MovePlace {
            place: Place {
                local: 1,
                projection: vec![PlaceElem::Field { index: 0, ty: raw_const_u32 }],
            },
        }],
        0,
    )
    .unwrap_err();
    assert!(err_mp.contains("projected MovePlace"), "{err_mp}");

    // 3. `dst.local` aliasing a `Move` operand is rejected fail-closed.
    let raw_mut_unit =
        Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Unit) };
    let err_alias = mk_body(
        vec![Ty::Unit, raw_mut_unit],
        CoreCallOp::PtrWriteUnaligned { ty: Ty::Unit },
        vec![Operand::Copy { local: 1 }, Operand::Move { local: 0 }],
        0,
    )
    .unwrap_err();
    assert!(err_alias.contains("aliases a Move operand"), "{err_alias}");

    // 4. Duplicate `Move` operand local is rejected fail-closed.
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let err_dup = mk_body(
        vec![Ty::Unit, raw_mut_u32, usize_ty],
        CoreCallOp::PtrCopyNonoverlapping {
            src_mutability: Mutability::Mut,
            elem: u32_ty,
        },
        vec![
            Operand::Move { local: 1 },
            Operand::Move { local: 1 },
            Operand::Copy { local: 2 },
        ],
        0,
    )
    .unwrap_err();
    assert!(err_dup.contains("duplicate Move operand"), "{err_dup}");
}
