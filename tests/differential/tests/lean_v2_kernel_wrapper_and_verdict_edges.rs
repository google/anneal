// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for Profile v2 Lean kernel wrapper rendering
//! (`render_v2_kernel_wrapper`) and three-way disposition classification
//! (`classify_three_way`) in `anneal_differential_tests::lean_v2_kernel`.

#![forbid(unsafe_code)]

use anneal_differential_tests::lean_v2_kernel::{
    DEFAULT_V2_KERNEL_STEP_CAP, ExpectedKernelOutcome, HardFailReason, LeanAllocByte,
    LeanAllocation, LeanIntWidth, LeanMutability, LeanOrderingVal, LeanPtrVal, LeanQuery,
    LeanScalarVal, LeanVal, LegOutcome, ThreeWayDisposition, ThreeWayVerdict, classify_three_way,
    render_v2_kernel_wrapper,
};

#[test]
fn classify_three_way_ub_parity_mirror_lag_and_conservative_guards() {
    let ok_10 = LegOutcome::Ok("10".to_owned());
    let ub_m = LegOutcome::Ub("miri ub".to_owned());
    let ub_l = LegOutcome::Ub("lean ub".to_owned());
    let ub_r = LegOutcome::Ub("mirror ub".to_owned());
    let lag = LegOutcome::Unsupported("call unsupported".to_owned());

    // Spurious mirror UB must still hard-fail even when marked conservative
    // and Lean returned Ok.
    let spurious_mirror = classify_three_way(&ok_10, &ok_10, &ub_r, true, true);
    assert_eq!(
        spurious_mirror,
        ThreeWayVerdict {
            disposition: ThreeWayDisposition::HardFail(HardFailReason::SpuriousMirrorUb),
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        }
    );

    // Three-way UB agreement counts as a full 3-way pass.
    let ub_pass = classify_three_way(&ub_m, &ub_l, &ub_r, true, false);
    assert_eq!(
        ub_pass,
        ThreeWayVerdict {
            disposition: ThreeWayDisposition::Pass3Way,
            blocks_merge: false,
            counts_as_3way_pass: true,
            counts_as_lean_pass: true,
        }
    );

    // Miri UB == Lean UB with mirror unsupported maps to MirrorLag.
    let ub_lag = classify_three_way(&ub_m, &ub_l, &lag, true, false);
    assert_eq!(
        ub_lag,
        ThreeWayVerdict {
            disposition: ThreeWayDisposition::MirrorLag,
            blocks_merge: false,
            counts_as_3way_pass: false,
            counts_as_lean_pass: true,
        }
    );

    // Lean refusal blocks expected-supported fixtures and allows refusal ones.
    let lean_unsup = LegOutcome::Unsupported("lean unsup".to_owned());
    let refusal_blocked = classify_three_way(&ok_10, &lean_unsup, &ok_10, true, false);
    assert_eq!(
        refusal_blocked,
        ThreeWayVerdict {
            disposition: ThreeWayDisposition::UnbridgedLeanRefusal,
            blocks_merge: true,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        }
    );
    let refusal_allowed = classify_three_way(&ok_10, &lean_unsup, &ok_10, false, false);
    assert_eq!(
        refusal_allowed,
        ThreeWayVerdict {
            disposition: ThreeWayDisposition::UnbridgedLeanRefusal,
            blocks_merge: false,
            counts_as_3way_pass: false,
            counts_as_lean_pass: false,
        }
    );

    // Lean kernel budget exhaustion and intentional conservative UB are both
    // non-blocking non-passes.
    let budget = classify_three_way(
        &ok_10,
        &LegOutcome::BudgetExhausted("900 steps".to_owned()),
        &ok_10,
        true,
        false,
    );
    assert_eq!(budget.disposition, ThreeWayDisposition::UnbridgedKernelBudget);
    assert!(!budget.blocks_merge);
    assert!(!budget.counts_as_lean_pass);

    let conservative = classify_three_way(&ok_10, &ub_l, &ub_r, true, true);
    assert_eq!(conservative.disposition, ThreeWayDisposition::ConservativeUb);
    assert!(!conservative.blocks_merge);
    assert!(!conservative.counts_as_3way_pass);
}

#[test]
fn render_v2_kernel_wrapper_renders_ordering_ptr_byte_and_val_variants() {
    let ptr_none = LeanPtrVal { alloc_id: None, offset_bytes: 0, width: LeanIntWidth::Isize };
    let ptr_some = LeanPtrVal { alloc_id: Some(7), offset_bytes: 16, width: LeanIntWidth::I64 };
    let scalar_i8 = LeanScalarVal { width: LeanIntWidth::I8, signed: true, bits: 0xfe };
    let scalar_i16 = LeanScalarVal { width: LeanIntWidth::I16, signed: false, bits: 0x1234 };
    let scalar_i32 = LeanScalarVal { width: LeanIntWidth::I32, signed: false, bits: 7 };
    let scalar_i128 = LeanScalarVal { width: LeanIntWidth::I128, signed: false, bits: 99 };

    let query = LeanQuery {
        args: vec![
            LeanVal::Ordering(LeanOrderingVal::Less),
            LeanVal::Ordering(LeanOrderingVal::Equal),
            LeanVal::Ordering(LeanOrderingVal::Greater),
            LeanVal::Ptr(ptr_none),
            LeanVal::Ptr(ptr_some),
            LeanVal::SlicePtr { ptr: ptr_none, len: 4 },
            LeanVal::Vec { ptr: ptr_some, cap: 8, len: 3 },
            LeanVal::BoxPtr { ptr: ptr_none, len: None },
            LeanVal::BoxPtr { ptr: ptr_some, len: Some(12) },
            LeanVal::RangeTo(5),
            LeanVal::RangeFrom(2),
            LeanVal::Range { start: 1, end: 9 },
            LeanVal::OptionVal(None),
            LeanVal::OptionVal(Some(Box::new(LeanVal::Scalar(scalar_i8)))),
            LeanVal::Bool(true),
            LeanVal::Char('Z'),
            LeanVal::Unit,
            LeanVal::AdtVal { variant: 2, payload: Box::new(LeanVal::Scalar(scalar_i16)) },
            LeanVal::Tuple(vec![LeanVal::Scalar(scalar_i32), LeanVal::Scalar(scalar_i128)]),
            LeanVal::Array(vec![LeanVal::Bool(false)]),
            LeanVal::Bytes(vec![
                LeanAllocByte::Init { byte: 42, prov: None },
                LeanAllocByte::Init { byte: 9, prov: Some(3) },
                LeanAllocByte::Uninit,
            ]),
        ],
        caller_mem: vec![LeanAllocation {
            alloc_id: 3,
            align_log2: 2,
            mutability: LeanMutability::Shared,
            bytes: vec![
                LeanAllocByte::Init { byte: 42, prov: None },
                LeanAllocByte::Init { byte: 9, prov: Some(3) },
                LeanAllocByte::Uninit,
            ],
            live: true,
        }],
    };

    // Exercise underscore and digit segments plus non-trivial ReturnedVal.
    let rendered = render_v2_kernel_wrapper(
        "_pkg_0.Captured_1",
        "_fn_2.prog_v2",
        &query,
        DEFAULT_V2_KERNEL_STEP_CAP,
        &ExpectedKernelOutcome::ReturnedVal(LeanVal::Ordering(LeanOrderingVal::Greater)),
    )
    .expect("render wrapper with full structural variants");

    let ptr_none_s =
        "({ allocId := none, offsetBytes := UInt64.ofNat 0, width := .isize } : PtrVal)";
    let ptr_some_s =
        "({ allocId := (some 7), offsetBytes := UInt64.ofNat 16, width := .i64 } : PtrVal)";
    let s_i8 = "({ width := .i8, signed := true, bits := BitVec.ofNat 128 254 } : ScalarVal)";
    let s_i16 = "({ width := .i16, signed := false, bits := BitVec.ofNat 128 4660 } : ScalarVal)";
    let s_i32 = "({ width := .i32, signed := false, bits := BitVec.ofNat 128 7 } : ScalarVal)";
    let s_i128 = "({ width := .i128, signed := false, bits := BitVec.ofNat 128 99 } : ScalarVal)";
    let bytes_s = "(AllocByte.init (UInt8.ofNat 42) none), \
                   (AllocByte.init (UInt8.ofNat 9) (some 3)), AllocByte.uninit";
    let expected_args = [
        "(Val.ordering .less)".to_owned(),
        "(Val.ordering .equal)".to_owned(),
        "(Val.ordering .greater)".to_owned(),
        format!("(Val.ptr {ptr_none_s})"),
        format!("(Val.ptr {ptr_some_s})"),
        format!("(Val.slicePtr {ptr_none_s} (UInt64.ofNat 4))"),
        format!("(Val.vec {ptr_some_s} (UInt64.ofNat 8) (UInt64.ofNat 3))"),
        format!("(Val.boxPtr {ptr_none_s} none)"),
        format!("(Val.boxPtr {ptr_some_s} (some (UInt64.ofNat 12)))"),
        "(Val.rangeTo (UInt64.ofNat 5))".to_owned(),
        "(Val.rangeFrom (UInt64.ofNat 2))".to_owned(),
        "(Val.range (UInt64.ofNat 1) (UInt64.ofNat 9))".to_owned(),
        "(Val.optionVal none)".to_owned(),
        format!("(Val.optionVal (some (Val.scalar {s_i8})))"),
        "(Val.bool true)".to_owned(),
        "(Val.char (Char.ofNat 90))".to_owned(),
        "Val.unit".to_owned(),
        format!("(Val.adtVal 2 (Val.scalar {s_i16}))"),
        format!("(Val.tuple [(Val.scalar {s_i32}), (Val.scalar {s_i128})])"),
        "(Val.array [(Val.bool false)])".to_owned(),
        format!("(Val.bytes [{bytes_s}])"),
    ];
    let expected_alloc = format!(
        "({{ allocId := 3, alignLog2 := 2, mutability := .shared, \
         bytes := [{bytes_s}], live := true }} : Allocation)"
    );
    let expected_query_line = format!(
        "      match initStateV2 _fn_2.prog_v2 ({{ args := [{}], \
         callerMem := \u{27e8}[{expected_alloc}]\u{27e9} }} : Query) with\n",
        expected_args.join(", "),
    );
    assert!(rendered.contains("import _pkg_0.Captured_1"));
    assert!(
        rendered.contains(&expected_query_line),
        "missing exact query line `{expected_query_line}` in:\n{rendered}"
    );
    assert!(rendered.contains("valEq out.ret (Val.ordering .greater)"));

    // Also cover ExpectedKernelOutcome::Unsupported and empty query defaults.
    let unsup = render_v2_kernel_wrapper(
        "Mod0",
        "prog0",
        &LeanQuery::empty(),
        1,
        &ExpectedKernelOutcome::Unsupported,
    )
    .expect("render unsupported expectation");
    assert!(unsup.contains("| .unsupported => true"));
    assert!(unsup.contains(
        "      match initStateV2 prog0 \
         ({ args := [], callerMem := \u{27e8}[]\u{27e9} } : Query) with\n"
    ));
}
