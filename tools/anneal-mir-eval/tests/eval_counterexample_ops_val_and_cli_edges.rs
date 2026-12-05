// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests covering `layout_of_ty`, `MemoryState::deallocate_stack`
//! and `write_bytes` error guards, `eval_bin_op` scalar `Ne`,
//! `OrderingVal::from_tag_bits`, `Val::u64`/`Val::i16`, `TraceLocation`
//! formatting and out-of-bounds body handling, and CLI `list` type output.

#![forbid(unsafe_code)]

#[cfg(unix)]
use std::os::unix::fs::DirBuilderExt;
use std::{
    collections::BTreeSet,
    fs::{self, DirBuilder},
    io::ErrorKind,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, EnumTagRepr, EnumTy, FaultDetail,
    FaultKind, IntTy, IntWidth, LayoutData, MemPlace, MemoryState, Mutability, OrderingVal,
    Outcome, Program, Scope, Statement, StepEvent, StepTrace, Terminator, TraceLocation, Ty,
    UbClass, Val, check_val, eval_bin_op, layout_of_ty, trace_location,
};

static NEXT_TMP: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let mut builder = DirBuilder::new();
        #[cfg(unix)]
        builder.mode(0o700);
        for _ in 0..64 {
            let seq = NEXT_TMP.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir()
                .join(format!("anneal-mir-eval-edge-{}-{seq}", std::process::id()));
            match builder.create(&dir) {
                Ok(()) => return Self(dir),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("failed to create temp dir {}: {e}", dir.display()),
            }
        }
        panic!("exhausted temp dir retries");
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_ub(res: Result<(), FaultDetail>, expected: UbClass, needle: &str) {
    let err = res.expect_err("expected Undefined fault");
    assert_eq!(err.kind, FaultKind::Undefined, "{err:?}");
    assert_eq!(err.ub_class, Some(expected), "{err:?}");
    assert!(err.reason.contains(needle), "expected {needle:?} in {:?}", err.reason);
}

#[test]
fn layout_of_ty_covers_char_unadmitted_and_zst_enums() {
    assert_eq!(layout_of_ty(&Ty::Char, false), Some(LayoutData { size: 4, align_log2: 2 }));

    let unadmitted = EnumTy {
        id: 1,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::ZeroSized,
        discriminants: Vec::new(),
    };
    assert_eq!(layout_of_ty(&Ty::Enum(unadmitted), false), None);

    let zst_enum = EnumTy {
        id: 2,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::ZeroSized,
        discriminants: vec![0],
    };
    assert_eq!(
        layout_of_ty(&Ty::Enum(zst_enum), false),
        Some(LayoutData { size: 0, align_log2: 0 })
    );
}

#[test]
fn deallocate_stack_and_write_bytes_enforce_liveness_bounds_and_mutability() {
    let mut mem = MemoryState::empty();
    let live = mem.allocate_stack(LayoutData { size: 4, align_log2: 2 });

    assert_ub(
        mem.write_bytes(
            MemPlace { alloc_id: live.alloc_id, offset: 3 },
            0,
            &[AllocByte::Init { byte: 0, prov: None }; 2],
        ),
        UbClass::OutOfBoundsMemoryAccess,
        "out-of-bounds memory write",
    );
    assert!(
        mem.write_bytes(
            MemPlace { alloc_id: live.alloc_id, offset: 2 },
            0,
            &[AllocByte::Init { byte: 0, prov: None }; 2],
        )
        .is_ok()
    );
    assert_ub(
        mem.deallocate_stack(MemPlace { alloc_id: live.alloc_id, offset: 1 }),
        UbClass::DanglingOrUnknownAllocAccess,
        "non-zero offset",
    );
    assert_ub(
        mem.deallocate_stack(MemPlace { alloc_id: 999, offset: 0 }),
        UbClass::DanglingOrUnknownAllocAccess,
        "missing allocation",
    );
    assert!(mem.deallocate_stack(live).is_ok());
    assert_ub(mem.deallocate_stack(live), UbClass::DanglingOrUnknownAllocAccess, "double free");
    assert_ub(
        mem.write_bytes(live, 0, &[AllocByte::Init { byte: 1, prov: None }]),
        UbClass::DanglingOrUnknownAllocAccess,
        "use-after-free memory write",
    );

    let ro_alloc = Allocation {
        alloc_id: 2,
        align_log2: 0,
        mutability: Mutability::Shared,
        bytes: vec![AllocByte::Init { byte: 0, prov: None }; 4],
        live: true,
    };
    let cm = CallerMemory { allocations: vec![ro_alloc] };
    let mut ro_mem = MemoryState::entry_memory_with_caller(&cm).expect("entry mem");
    let ro_place = MemPlace { alloc_id: 2, offset: 0 };
    assert_ub(
        ro_mem.deallocate_stack(ro_place),
        UbClass::WriteToReadOnlyMemory,
        "deallocating immutable allocation",
    );
    assert_ub(
        ro_mem.write_bytes(ro_place, 0, &[AllocByte::Init { byte: 7, prov: None }]),
        UbClass::WriteToReadOnlyMemory,
        "write to immutable allocation",
    );
}

#[test]
fn scalar_ne_ordering_tags_and_integer_constructors() {
    assert_eq!(eval_bin_op(BinOp::Ne, &Val::u8(3), &Val::u8(4)), Ok(Val::Bool(true)));
    assert_eq!(eval_bin_op(BinOp::Ne, &Val::u8(3), &Val::u8(3)), Ok(Val::Bool(false)));

    assert_eq!(OrderingVal::from_tag_bits(255), Some(OrderingVal::Less));
    assert_eq!(OrderingVal::from_tag_bits(0), Some(OrderingVal::Equal));
    assert_eq!(OrderingVal::from_tag_bits(1), Some(OrderingVal::Greater));
    assert_eq!(OrderingVal::from_tag_bits(2), None);

    let u64_val = Val::u64(0x0123_4567_89ab_cdef);
    let u64_ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
    assert!(check_val(&u64_val, &u64_ty, false));
    match u64_val {
        Val::Scalar(sv) => {
            assert_eq!(sv.width, IntWidth::I64);
            assert!(!sv.signed);
            assert_eq!(sv.bits, 0x0123_4567_89ab_cdef);
        }
        other => panic!("expected Scalar, got {other:?}"),
    }

    let i16_val = Val::i16(-123);
    let i16_ty = Ty::Int(IntTy { width: IntWidth::I16, signed: true });
    assert!(check_val(&i16_val, &i16_ty, false));
    match i16_val {
        Val::Scalar(sv) => {
            assert_eq!(sv.width, IntWidth::I16);
            assert!(sv.signed);
            assert_eq!(sv.to_signed_i128(), -123);
        }
        other => panic!("expected Scalar, got {other:?}"),
    }
}

#[test]
fn trace_location_display_and_out_of_bounds_body_guard() {
    let stmt_loc = TraceLocation {
        step: 3,
        def_id: 0,
        is_sysroot: false,
        body_identity: Some("demo::f".into()),
        block_idx: 2,
        stmt_idx: 1,
        is_terminator: false,
        kind: Some("fault".into()),
    };
    assert_eq!(stmt_loc.to_string(), "bb2:stmt1");

    let term_loc = TraceLocation { is_terminator: true, ..stmt_loc };
    assert_eq!(term_loc.to_string(), "bb2:term");

    let program = Program {
        scope: Scope::Crate,
        bodies: vec![Body {
            arg_count: 0,
            is_unsafe: false,
            local_tys: vec![Ty::Unit],
            blocks: vec![Block {
                statements: Vec::new(),
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            identity: "demo::only".into(),
        }],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: anneal_mir_eval::PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 2,
    };
    let oob_trace = StepTrace {
        body_id: 1,
        identity: "demo::missing".into(),
        steps_executed: 1,
        fuel_limit: 10,
        outcome: Outcome::OutOfFuel,
        events: vec![StepEvent {
            step: 0,
            def_id: 1,
            block_idx: 0,
            stmt_idx: 0,
            kind: "out_of_fuel".into(),
            fault: None,
        }],
        final_state: None,
    };
    assert_eq!(trace_location(&program, &oob_trace), None);
}

#[test]
fn cli_list_formats_enum_ids_and_raw_pointer_mutability() {
    let enum_ty = Ty::Enum(EnumTy {
        id: 99,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
        discriminants: vec![0, 1],
    });
    let u8_ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
    let const_ptr = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(u8_ty.clone()) };
    let mut_ptr = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(u8_ty) };
    let program = Program {
        scope: Scope::SelectedUnit {
            roots: BTreeSet::from(["demo::sig".to_owned()]),
            instantiations: BTreeSet::new(),
        },
        bodies: vec![Body {
            arg_count: 2,
            is_unsafe: true,
            local_tys: vec![enum_ty, const_ptr, mut_ptr],
            blocks: vec![Block {
                statements: Vec::<Statement>::new(),
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            identity: "rust-path-v1::demo::sig".into(),
        }],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: anneal_mir_eval::PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 2,
    };

    let tmp = TempDir::new();
    let json_path = tmp.0.join("capture.json");
    fs::write(&json_path, serde_json::to_string(&program).expect("serialize"))
        .expect("write capture");
    let out = Command::new(env!("CARGO_BIN_EXE_anneal-mir-eval"))
        .args(["list", json_path.to_str().expect("utf8 path")])
        .output()
        .expect("run anneal-mir-eval list");
    assert!(out.status.success(), "stderr={}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("demo::sig(*const u8, *mut u8) -> enum#99"), "{stdout}");
}
