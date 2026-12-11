// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Pure-Rust integration tests for `value::val`, `CaptureInput`/`Manifest`,
//! `eval_body_auto`/`eval_body_by_identity`/`eval_body_with_query`,
//! `sysroot_num_bin_op`, `body_mixes_refs_and_raw_ptrs_v2`,
//! `PROTOCOL_BOUNDARY_SLICE_LENS`, `ProbeReport::skipped_unsafe_body`, and
//! `Counterexample::from_trace_in_program`.

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CAPTURE_SCHEMA_VERSION, CallerMemory, CaptureInput,
    Counterexample, EvalConfig, FaultKind, IntTy, IntWidth, Mutability, Operand, OrderingVal,
    Outcome, PROTOCOL_BOUNDARY_SLICE_LENS, PanicStrategy, Place, ProbeReport, Program,
    ProjectionElem, PtrVal, Query, Rvalue, ScalarVal, Scope, Statement, SysrootNumKind,
    TargetEndian, TerminalOut, Terminator, Ty, UnOp, Val, WitnessClass,
    body_mixes_refs_and_raw_ptrs_v2, eval_body_auto, eval_body_by_identity, eval_body_with_query,
    sysroot_num_bin_op,
};
use serde_json::Value;

const GOLDEN_MANIFEST_JSON: &str = include_str!("fixtures/schema_v5_golden.json");

fn u8_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::I8, signed: false })
}

fn usize_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::Isize, signed: false })
}

fn simple_v1_program() -> Program {
    let i32_ty = Ty::Int(IntTy { width: IntWidth::I32, signed: true });
    let ok_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![i32_ty.clone(), i32_ty],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: Vec::new(),
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 1, projection: Vec::new() },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: String::from("pkg::id_fn"),
    };
    let fail_body = Body {
        arg_count: 0,
        is_unsafe: false,
        local_tys: vec![Ty::Unit],
        blocks: vec![
            Block {
                statements: Vec::new(),
                terminator: Terminator::Goto { block: 1 },
                cleanup: false,
            },
            Block { statements: Vec::new(), terminator: Terminator::Unreachable, cleanup: false },
        ],
        identity: String::from("pkg::fail_fn"),
    };
    Program {
        scope: Scope::Crate,
        bodies: vec![ok_body, fail_body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 1,
    }
}

#[test]
fn scalar_val_ordering_and_val_constructors_preserve_bit_invariants() {
    for (width, overflow_raw) in [
        (IntWidth::I8, 0x1_00u128),
        (IntWidth::I16, 0x1_0000u128),
        (IntWidth::I32, 1u128 << 32),
        (IntWidth::I64, 1u128 << 64),
        (IntWidth::Isize, 1u128 << 64),
    ] {
        let valid = ScalarVal::from_raw_untruncated(width, false, width.mask());
        assert!(valid.wf(), "{width:?} mask should be wf");
        assert_eq!(valid.truncated_bits(), width.mask());

        let invalid = ScalarVal::from_raw_untruncated(width, false, overflow_raw | 0x2A);
        assert!(!invalid.wf(), "{width:?} extra bit should fail wf");
        assert_eq!(invalid.truncated_bits(), 0x2A);
    }

    let i128_max = ScalarVal::from_raw_untruncated(IntWidth::I128, true, u128::MAX);
    assert!(i128_max.wf());
    assert_eq!(i128_max.to_signed_i128(), -1);
    assert_eq!(ScalarVal::from_raw_untruncated(IntWidth::I8, true, 0x1_FF).to_signed_i128(), -1,);
    assert_eq!(
        ScalarVal::from_raw_untruncated(IntWidth::I16, true, 0x8000).to_signed_i128(),
        i128::from(i16::MIN),
    );
    assert_eq!(
        ScalarVal::from_raw_untruncated(IntWidth::I32, true, 0x8000_0000).to_signed_i128(),
        i128::from(i32::MIN),
    );
    assert_eq!(
        ScalarVal::from_raw_untruncated(IntWidth::I64, true, 1u128 << 63).to_signed_i128(),
        i128::from(i64::MIN),
    );
    assert_eq!(
        ScalarVal::from_raw_untruncated(IntWidth::Isize, true, 1u128 << 63).to_signed_i128(),
        i128::from(i64::MIN),
    );

    for (ord, expected_tag) in
        [(OrderingVal::Less, 255u128), (OrderingVal::Equal, 0), (OrderingVal::Greater, 1)]
    {
        assert_eq!(ord.tag_bits(), expected_tag);
        assert_eq!(OrderingVal::from_tag_bits(expected_tag), Some(ord));
    }
    for bad in [2u128, 254, 256] {
        assert_eq!(OrderingVal::from_tag_bits(bad), None);
    }

    assert_eq!(
        Val::i16(-123),
        Val::Scalar(ScalarVal::new(IntWidth::I16, true, (-123i128) as u128))
    );
    assert_eq!(
        Val::i64(i64::MIN),
        Val::Scalar(ScalarVal::new(IntWidth::I64, true, (i128::from(i64::MIN)) as u128)),
    );
    assert_eq!(Val::range_to(7), Val::RangeTo(7));
    assert_eq!(Val::range_from(3), Val::RangeFrom(3));
    let pair = Val::overflow_pair(ScalarVal::new(IntWidth::I8, false, 5), true);
    assert_eq!(pair, Val::Tuple(vec![Val::u8(5), Val::Bool(true)]));
}

#[test]
fn capture_input_from_json_and_manifest_sync_enforces_schema_and_config() {
    let parsed = CaptureInput::from_json_str(GOLDEN_MANIFEST_JSON).unwrap();
    let manifest = parsed.manifest().expect("golden fixture must parse as Manifest");
    assert_eq!(manifest.schema_version, CAPTURE_SCHEMA_VERSION);
    let cloned_prog = manifest.to_program();
    assert_eq!(cloned_prog, parsed.clone().into_program());

    // Manifest::to_program / into_program synchronize configuration knobs.
    let mut cfg_val: Value = serde_json::from_str(GOLDEN_MANIFEST_JSON).unwrap();
    cfg_val["configuration"]["overflow_checks"] = Value::Bool(true);
    cfg_val["configuration"]["panic"] = Value::String(String::from("abort"));
    let prog_obj = cfg_val["program"].as_object_mut().unwrap();
    prog_obj.remove("overflow_checks");
    prog_obj.remove("panic");
    prog_obj.remove("pointer_width_bits");
    let synced_in = CaptureInput::from_json_str(&cfg_val.to_string()).unwrap();
    let m = synced_in.manifest().unwrap();
    let p_clone = m.to_program();
    assert!(p_clone.overflow_checks);
    assert_eq!(p_clone.panic, PanicStrategy::Abort);
    assert_eq!(p_clone.pointer_width_bits, 64);
    assert_eq!(p_clone, synced_in.into_program());

    // Standalone Program JSON succeeds and returns manifest() == None.
    let prog_json = serde_json::to_string(&simple_v1_program()).unwrap();
    let standalone = CaptureInput::from_json_str(&prog_json).unwrap();
    assert!(standalone.manifest().is_none());
    assert_eq!(standalone.into_program(), simple_v1_program());

    // Negative JSON / schema / mismatch cases.
    assert!(CaptureInput::from_json_str("[]").unwrap_err().contains("top-level JSON object"));
    assert!(CaptureInput::from_json_str("{bad").unwrap_err().contains("invalid JSON"));

    let assert_manifest_err = |mutate: fn(&mut Value), needle: &str| {
        let mut val: Value = serde_json::from_str(GOLDEN_MANIFEST_JSON).unwrap();
        mutate(&mut val);
        let err = CaptureInput::from_json_str(&val.to_string()).unwrap_err();
        assert!(err.contains(needle), "expected {needle:?} in {err}");
    };
    assert_manifest_err(|v| v["schema_version"] = Value::String(String::from("5")), "unsigned");
    assert_manifest_err(|v| v["schema_version"] = Value::from(99u64), "schema_version");
    assert_manifest_err(
        |v| v["program"]["pointer_width_bits"] = Value::from(32u64),
        "pointer width mismatch",
    );
    assert_manifest_err(
        |v| v["program"]["overflow_checks"] = Value::Bool(true),
        "overflow_checks mismatch",
    );
    assert_manifest_err(
        |v| v["program"]["panic"] = Value::String(String::from("abort")),
        "panic strategy mismatch",
    );

    let mut missing_profile: Value = serde_json::to_value(simple_v1_program()).unwrap();
    missing_profile.as_object_mut().unwrap().remove("mir_profile_version");
    assert!(
        CaptureInput::from_json_str(&missing_profile.to_string())
            .unwrap_err()
            .contains("mir_profile_version")
    );
}

#[test]
fn eval_auto_identity_query_sysroot_op_and_fake_ptr_metadata_edges() {
    let v1 = simple_v1_program();
    let tr_v1 = eval_body_auto(&v1, 0, &[Val::i32(42)], 100);
    assert!(matches!(
        tr_v1.outcome,
        Outcome::Returned(TerminalOut::Returned { ret, .. }) if ret == Val::i32(42)
    ));

    let mut bad_prof = simple_v1_program();
    bad_prof.mir_profile_version = 9;
    let bad_tr = eval_body_auto(&bad_prof, 0, &[Val::i32(1)], 100);
    assert!(matches!(
        bad_tr.outcome,
        Outcome::Fault(ref f)
            if f.kind == FaultKind::Unsupported && f.reason.contains("mir_profile_version 9")
    ));

    let by_id = eval_body_by_identity(&v1, "pkg::id_fn", &[Val::i32(7)], 100).unwrap();
    assert!(matches!(
        by_id.outcome,
        Outcome::Returned(TerminalOut::Returned { ret, .. }) if ret == Val::i32(7)
    ));
    let missing_err = eval_body_by_identity(&v1, "pkg::missing", &[], 100).unwrap_err();
    assert_eq!(missing_err.kind, FaultKind::Unsupported);
    assert!(missing_err.reason.contains("no body with identity"));

    // Profile v2 auto-dispatch + Query with CallerMemory.
    let ref_u8_ty = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(u8_ty()) };
    let v2_deref_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![u8_ty(), ref_u8_ty],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: Vec::new(),
                value: Rvalue::Use {
                    operand: Operand::CopyPlace {
                        place: Place { local: 1, projection: vec![ProjectionElem::Deref] },
                    },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: String::from("pkg::deref_u8"),
    };
    let v2_prog = Program {
        scope: Scope::Crate,
        bodies: vec![v2_deref_body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 2,
    };
    let caller_mem = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 1,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: vec![AllocByte::Init { byte: 0x5A, prov: None }],
            live: true,
        }],
    };
    let ptr_arg = Val::Ptr(PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize });
    let query = Query { args: vec![ptr_arg.clone()], caller_mem: caller_mem.clone() };
    let v2_tr = eval_body_with_query(
        &v2_prog,
        0,
        &query,
        100,
        &EvalConfig::profile_v2(TargetEndian::Little),
    );
    assert_eq!(
        v2_tr.outcome,
        Outcome::Returned(TerminalOut::Returned { ret: Val::u8(0x5A), caller_mem }),
    );
    // eval_body_auto on v2 fails on missing caller_mem rather than v1 fallback.
    let v2_auto_err = eval_body_auto(&v2_prog, 0, &[ptr_arg], 100);
    assert!(matches!(
        v2_auto_err.outcome,
        Outcome::Fault(ref f) if f.kind == FaultKind::Undefined
    ));

    // All 6 SysrootNumKind -> BinOp mappings.
    for (kind, expected_op) in [
        (SysrootNumKind::UncheckedAdd, BinOp::AddUnchecked),
        (SysrootNumKind::UncheckedSub, BinOp::SubUnchecked),
        (SysrootNumKind::UncheckedMul, BinOp::MulUnchecked),
        (SysrootNumKind::WrappingAdd, BinOp::Add),
        (SysrootNumKind::WrappingSub, BinOp::Sub),
        (SysrootNumKind::WrappingMul, BinOp::Mul),
    ] {
        assert_eq!(sysroot_num_bin_op(kind), expected_op);
    }

    // FakeForPtrMetadata local does not trip body_mixes_refs_and_raw_ptrs_v2,
    // whereas a genuine raw pointer local alongside a ref local does.
    let fake_raw_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![
            usize_ty(),
            Ty::Ref {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
            },
            Ty::RawPtr {
                mutability: Mutability::Shared,
                pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
            },
        ],
        blocks: vec![Block {
            statements: vec![
                Statement::Assign {
                    local: 2,
                    projection: Vec::new(),
                    value: Rvalue::FakeAddressOf {
                        place: Place { local: 1, projection: vec![ProjectionElem::Deref] },
                    },
                },
                Statement::Assign {
                    local: 0,
                    projection: Vec::new(),
                    value: Rvalue::Unary {
                        op: UnOp::PtrMetadata,
                        operand: Operand::Copy { local: 2, projection: Vec::new() },
                    },
                },
            ],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: String::from("pkg::fake_meta"),
    };
    assert!(!body_mixes_refs_and_raw_ptrs_v2(&fake_raw_body));

    let mut real_raw_body = fake_raw_body;
    real_raw_body.blocks[0].statements[0] = Statement::Assign {
        local: 2,
        projection: Vec::new(),
        value: Rvalue::AddressOf {
            mutability: Mutability::Shared,
            place: Place { local: 1, projection: vec![ProjectionElem::Deref] },
        },
    };
    assert!(body_mixes_refs_and_raw_ptrs_v2(&real_raw_body));
}

#[test]
fn protocol_boundary_slice_lens_skipped_unsafe_and_counterexample_edges() {
    assert_eq!(PROTOCOL_BOUNDARY_SLICE_LENS, &[0, 1, 19, 20, 24, 40, 60]);

    let skipped = ProbeReport::skipped_unsafe_body(3, String::from("pkg::unsafe_fn"));
    assert_eq!(skipped.body_id, 3);
    assert_eq!(skipped.identity, "pkg::unsafe_fn");
    assert!(skipped.is_unsafe);
    assert!(skipped.skipped_unsafe);
    assert_eq!(skipped.cases_run, 0);
    assert_eq!(skipped.undefined_count, 0);
    assert!(skipped.first_undefined.is_none());

    let prog = simple_v1_program();
    let ok_tr = eval_body_auto(&prog, 0, &[Val::i32(5)], 50);
    let ok_ce = Counterexample::from_trace_in_program(
        &prog,
        vec![Val::i32(5)],
        CallerMemory::default(),
        ok_tr,
    );
    assert_eq!(ok_ce.fault_location, None);
    assert_eq!(ok_ce.witness_class, None);

    let fail_tr = eval_body_auto(&prog, 1, &[], 50);
    let fail_ce =
        Counterexample::from_trace_in_program(&prog, Vec::new(), CallerMemory::default(), fail_tr);
    assert_eq!(fail_ce.witness_class, Some(WitnessClass::ReplayableMiriUb));
    let loc = fail_ce.fault_location.expect("fault trace must resolve location");
    assert_eq!(loc.def_id, 1);
    assert_eq!(loc.block_idx, 1);
    assert!(loc.is_terminator);
    assert_eq!(loc.body_identity.as_deref(), Some("pkg::fail_fn"));
}
