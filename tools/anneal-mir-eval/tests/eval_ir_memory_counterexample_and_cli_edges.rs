// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for IR JSON decoding, memory allocation and write guards,
//! counterexample probing on nested tuple references, Profile v2 pointer
//! metadata and negative-offset checks, and CLI `--trace` / `--json` paths.

use std::{collections::BTreeSet, env, fs, path::PathBuf, process::Command};

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, EnumTy, EvalConfig, FaultDetail,
    FaultKind, ISIZE_MAX_BYTES, IntTy, IntWidth, LayoutData, MemPlace, MemoryState, Mutability,
    Operand, Outcome, PanicStrategy, Place, ProbeConfig, Program, ProjectionElem, PtrVal, Rvalue,
    Scope, Statement, TargetEndian, Terminator, Ty, UbClass, Val,
    eval::is_fake_ptr_metadata_local_v2, eval_body_with_caller_mem, probe_body, ptr_add_in_mem,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const U64_TY: Ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });

fn ptr_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}

fn ref_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}

fn copy_local(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn assign_local(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn single_block_body(
    identity: &str,
    arg_count: usize,
    local_tys: Vec<Ty>,
    statements: Vec<Statement>,
) -> Body {
    Body {
        arg_count,
        is_unsafe: false,
        local_tys,
        blocks: vec![Block { statements, terminator: Terminator::Ret, cleanup: false }],
        identity: identity.into(),
    }
}

fn program_with_bodies(bodies: Vec<Body>, mir_profile_version: u32) -> Program {
    let roots = bodies.iter().map(|b| b.identity.clone()).collect::<BTreeSet<_>>();
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
    }
}

fn assert_ub_detail(detail: &FaultDetail, expected_ub: UbClass, needle: &str) {
    assert_eq!(detail.kind, FaultKind::Undefined, "expected UB: {detail:?}");
    assert_eq!(detail.ub_class, Some(expected_ub), "unexpected ub_class: {detail:?}");
    assert!(detail.reason.contains(needle), "expected `{needle}` in `{}`", detail.reason);
}

#[test]
fn ir_switch_targets_and_enum_discriminant_deserializers_reject_non_sequences() {
    let bad_switch = r#"{
        "kind": "switch_int",
        "operand": { "kind": "copy", "local": 1 },
        "targets": 123,
        "otherwise": 0
    }"#;
    let switch_err = serde_json::from_str::<Terminator>(bad_switch)
        .expect_err("non-sequence SwitchInt targets must fail")
        .to_string();
    assert!(
        switch_err.contains("a sequence of (decimal u128, block id) pairs"),
        "unexpected SwitchInt error: {switch_err}"
    );

    let bad_enum = r#"{
        "id": 1,
        "discr_width": "i8",
        "discr_signed": false,
        "tag_repr": { "kind": "zero_sized" },
        "discriminants": 123
    }"#;
    let enum_err = serde_json::from_str::<EnumTy>(bad_enum)
        .expect_err("non-sequence EnumTy discriminants must fail")
        .to_string();
    assert!(
        enum_err.contains("a sequence of base-10 u128 strings or unsigned integers"),
        "unexpected EnumTy error: {enum_err}"
    );
}

#[test]
fn memory_entry_alloc_ids_write_guards_and_ptr_add_bounds() {
    // Nested tuple pointer arguments advance `next_alloc_id` past `10`.
    let tuple_ptr_ty = Ty::Tuple { fields: vec![ptr_ty(Mutability::Shared, U8_TY), U8_TY] };
    let tuple_ptr_val = Val::Tuple(vec![
        Val::Ptr(PtrVal { alloc_id: Some(10), offset_bytes: 0, width: IntWidth::Isize }),
        Val::u8(7),
    ]);
    let mut mem = MemoryState::entry_memory_for_args_v2(
        &CallerMemory::default(),
        &[tuple_ptr_ty],
        &[tuple_ptr_val],
    )
    .expect("entry memory with tuple pointer arg");
    assert_eq!(mem.next_alloc_id, 11);
    let fresh = mem
        .try_allocate_stack(LayoutData { size: 4, align_log2: 2 })
        .expect("stack allocation succeeds");
    assert_eq!(fresh.alloc_id, 11);

    // `write_bytes` rejects dead, out-of-bounds, and immutable allocations.
    let mut write_mem = MemoryState {
        next_alloc_id: 4,
        allocations: vec![
            Allocation {
                alloc_id: 1,
                align_log2: 0,
                mutability: Mutability::Mut,
                bytes: vec![AllocByte::Uninit; 2],
                live: false,
            },
            Allocation {
                alloc_id: 2,
                align_log2: 0,
                mutability: Mutability::Mut,
                bytes: vec![AllocByte::Uninit; 2],
                live: true,
            },
            Allocation {
                alloc_id: 3,
                align_log2: 0,
                mutability: Mutability::Shared,
                bytes: vec![AllocByte::Uninit; 2],
                live: true,
            },
        ],
    };
    let one_byte = [AllocByte::Init { byte: 0xab, prov: None }];
    assert_ub_detail(
        &write_mem.write_bytes(MemPlace { alloc_id: 1, offset: 0 }, 0, &one_byte).unwrap_err(),
        UbClass::DanglingOrUnknownAllocAccess,
        "use-after-free memory write",
    );
    assert_ub_detail(
        &write_mem.write_bytes(MemPlace { alloc_id: 2, offset: 2 }, 0, &one_byte).unwrap_err(),
        UbClass::OutOfBoundsMemoryAccess,
        "out-of-bounds memory write",
    );
    assert_ub_detail(
        &write_mem.write_bytes(MemPlace { alloc_id: 3, offset: 0 }, 0, &one_byte).unwrap_err(),
        UbClass::WriteToReadOnlyMemory,
        "write to immutable allocation",
    );

    // Unknown-allocation nonzero `ptr_add_in_mem` and `isize::MAX` overflow.
    let empty = MemoryState::empty();
    let unknown_ptr = PtrVal { alloc_id: Some(999), offset_bytes: 0, width: IntWidth::Isize };
    assert_ub_detail(
        &ptr_add_in_mem(&empty, 1, unknown_ptr, 1).unwrap_err(),
        UbClass::PtrOffsetOverflowOrOob,
        "pointer offset into unknown allocation",
    );
    let no_prov = PtrVal { alloc_id: None, offset_bytes: 0, width: IntWidth::Isize };
    assert_ub_detail(
        &ptr_add_in_mem(&empty, 1, no_prov, ISIZE_MAX_BYTES).unwrap_err(),
        UbClass::PtrOffsetOverflowOrOob,
        "pointer offset delta exceeds isize::MAX",
    );
}

#[test]
fn probe_body_shifts_nested_tuple_ref_alloc_ids_cleanly() {
    let ref_u32 = ref_ty(Mutability::Shared, U32_TY);
    let inner_tuple = Ty::Tuple { fields: vec![ref_u32.clone(), U8_TY] };
    let outer_tuple = Ty::Tuple { fields: vec![inner_tuple.clone()] };
    let deref_proj = vec![ProjectionElem::Deref];
    let nested_field_proj = vec![
        ProjectionElem::Field { field_idx: 0, ty: inner_tuple },
        ProjectionElem::Field { field_idx: 0, ty: ref_u32.clone() },
    ];
    let body = single_block_body(
        "rust-path-v1::demo::read_nested_ref",
        1,
        vec![U32_TY, outer_tuple, ref_u32],
        vec![
            assign_local(
                2,
                Rvalue::Use {
                    operand: Operand::Copy { local: 1, projection: nested_field_proj },
                    with_retag: false,
                },
            ),
            assign_local(
                0,
                Rvalue::Use {
                    operand: Operand::Copy { local: 2, projection: deref_proj },
                    with_retag: false,
                },
            ),
        ],
    );
    let prog = program_with_bodies(vec![body], 2);
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let probe = ProbeConfig { max_cases: 12, fuel: 32, seed: 7 };
    let report = probe_body(&prog, 0, &probe, &cfg);
    assert!(report.cases_run > 0, "expected at least one probed case");
    assert_eq!(report.returned_count, report.cases_run, "unexpected probe report: {report:?}");
    assert_eq!(report.undefined_count, 0);
    assert_eq!(report.unsupported_count, 0);
}

#[test]
fn eval_fake_ptr_metadata_and_negative_no_prov_ptr_offset_edges() {
    let ref_u32 = ref_ty(Mutability::Shared, U32_TY);
    let ptr_u32 = ptr_ty(Mutability::Shared, U32_TY);
    let fake_stmt = assign_local(
        1,
        Rvalue::FakeAddressOf {
            place: Place { local: 2, projection: vec![ProjectionElem::Deref] },
        },
    );
    let mk_meta_body = |extra: Statement| {
        single_block_body(
            "meta_check",
            0,
            vec![U64_TY, ptr_u32.clone(), ref_u32.clone()],
            vec![fake_stmt.clone(), extra],
        )
    };

    // Unrelated `Discriminant` and `AggregateArray` uses disqualify metadata.
    let discr_body = mk_meta_body(assign_local(
        0,
        Rvalue::Discriminant { place: Place { local: 1, projection: Vec::new() } },
    ));
    assert!(!is_fake_ptr_metadata_local_v2(&discr_body, 1));

    let array_body = mk_meta_body(assign_local(
        0,
        Rvalue::AggregateArray { elem_ty: ptr_u32.clone(), elems: vec![copy_local(1)] },
    ));
    assert!(!is_fake_ptr_metadata_local_v2(&array_body, 1));

    // Unrelated `Rvalue::Unsupported` leaves metadata classification intact.
    let unsup_body = mk_meta_body(assign_local(0, Rvalue::Unsupported));
    assert!(is_fake_ptr_metadata_local_v2(&unsup_body, 1));

    // Dereferencing a non-reference, non-pointer base (`u64`) fails closed.
    let scalar_base_body =
        single_block_body("scalar_base", 0, vec![U64_TY, ptr_u32.clone(), U64_TY], vec![fake_stmt]);
    assert!(!is_fake_ptr_metadata_local_v2(&scalar_base_body, 1));

    // Negative `BinOp::Offset` on a provenance-free pointer classifies UB.
    let ptr_u8 = ptr_ty(Mutability::Shared, U8_TY);
    let offset_body = single_block_body(
        "rust-path-v1::demo::neg_offset",
        2,
        vec![ptr_u8.clone(), ptr_u8, ISIZE_TY],
        vec![assign_local(
            0,
            Rvalue::Binary { op: BinOp::Offset, left: copy_local(1), right: copy_local(2) },
        )],
    );
    let prog = program_with_bodies(vec![offset_body], 2);
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let no_prov = Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 4, width: IntWidth::Isize });

    let neg_trace = eval_body_with_caller_mem(
        &prog,
        0,
        &[no_prov, Val::isize_val(-1)],
        CallerMemory::default(),
        16,
        &cfg,
    );
    match neg_trace.outcome {
        Outcome::Fault(d) => assert_ub_detail(
            &d,
            UbClass::PtrOffsetOverflowOrOob,
            "negative pointer offset on provenance-free pointer",
        ),
        other => panic!("expected PtrOffsetOverflowOrOob, got {other:?}"),
    }
}

#[test]
fn cli_list_json_trace_fault_and_profile_flag_conflict() {
    struct TempDir(PathBuf);
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    let div_body = single_block_body(
        "rust-path-v1::demo::div",
        2,
        vec![U32_TY, U32_TY, U32_TY],
        vec![assign_local(
            0,
            Rvalue::Binary { op: BinOp::Div, left: copy_local(1), right: copy_local(2) },
        )],
    );
    let prog = program_with_bodies(vec![div_body], 1);
    let dir = TempDir(
        env::temp_dir().join(format!("anneal-mir-eval-ir-mem-cex-cli-{}", std::process::id())),
    );
    fs::create_dir_all(&dir.0).expect("create temp dir");
    let json_path = dir.0.join("capture.json");
    fs::write(&json_path, serde_json::to_string(&prog).expect("serialize program"))
        .expect("write fixture json");

    let bin = env!("CARGO_BIN_EXE_anneal-mir-eval");
    let path = json_path.to_str().expect("utf-8 fixture path");

    // `list --json` prints valid JSON containing the captured body identity.
    let list_out = Command::new(bin).args(["list", path, "--json"]).output().expect("run list");
    assert!(
        list_out.status.success(),
        "list failed: {}",
        String::from_utf8_lossy(&list_out.stderr)
    );
    let list_stdout = String::from_utf8_lossy(&list_out.stdout);
    let bodies: Vec<Body> = serde_json::from_str(&list_stdout).expect("valid bodies JSON");
    assert_eq!(bodies.len(), 1);
    assert_eq!(bodies[0].identity, "rust-path-v1::demo::div");

    // `eval --trace` on a divide-by-zero input prints `-> fault(` and exits 2.
    let trace_out = Command::new(bin)
        .args(["eval", path, "--body", "0", "--arg", "1", "--arg", "0", "--trace"])
        .output()
        .expect("run eval --trace");
    assert_eq!(trace_out.status.code(), Some(2));
    let trace_stdout = String::from_utf8_lossy(&trace_out.stdout);
    assert!(trace_stdout.contains("-> fault("), "missing trace fault line: {trace_stdout}");

    // Combining `--strict-v1` with `--profile-v2` fails closed with exit 1.
    let conflict_out = Command::new(bin)
        .args(["eval", path, "--strict-v1", "--profile-v2"])
        .output()
        .expect("run conflicting flags");
    assert_eq!(conflict_out.status.code(), Some(1));
    let conflict_stderr = String::from_utf8_lossy(&conflict_out.stderr);
    assert!(
        conflict_stderr.contains("cannot combine --strict-v1 with --profile-v2"),
        "unexpected stderr: {conflict_stderr}"
    );
}
