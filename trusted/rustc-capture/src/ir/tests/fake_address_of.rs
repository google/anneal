// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
                cleanup: false,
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
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
                cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
                cleanup: false,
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
                cleanup: false,
            },
            Block {
                statements: vec![],
                terminator: Terminator::Ret,
                cleanup: false,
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
                cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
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
            cleanup: false,
        }],
        2,
    ));
}
