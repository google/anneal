// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust CLI and evaluator edge tests for `anneal-mir-eval`: `format_ty`
//! (`Bool`, `Range`, `Option`, `Array`), `format_val` (`ptr+offset`, enum
//! discriminant, `Option::None`), `parse_arg_spec`/`parse_arg_for_ty`
//! (`"unit"`, `RangeTo`, `RangeFrom`), `UnwindAction::Cleanup` missing block,
//! zero-sized `spans_pairwise_disjoint`, `is_fake_ptr_metadata_local_v2` with
//! `AggregateOption`/`AggregateTuple`, and `MachineState::force_allocation`.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_mir_eval::{
    eval::{EvalConfig, MachineState, Query, StepOutcome, is_fake_ptr_metadata_local_v2},
    ir::{
        Block, Body, ConstLit, EnumTagRepr, EnumTy, IntTy, IntWidth, Mutability, Operand,
        PanicStrategy, Place, Program, ProjectionElem, Rvalue, Scope, Statement, Terminator, Ty,
        UnwindAction,
    },
    memory::{Allocation, CallerMemory, RefAccessSpan, TargetEndian, spans_pairwise_disjoint},
    value::{AllocByte, FaultKind, PtrVal, UbClass},
};

static NONCE: AtomicU64 = AtomicU64::new(0);

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Self {
        let mut b = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            b.mode(0o700);
        }
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = NONCE.fetch_add(1, Ordering::Relaxed);
            let dir = env::temp_dir().join(format!("mir-eval-edge-{tag}-{pid}-{ns}-{seq}"));
            if b.create(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create exclusive temp directory for {tag}");
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-mir-eval")
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn cp(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn copy_body(id: &str, arg_count: usize, local_tys: Vec<Ty>, stmts: Vec<Statement>) -> Body {
    Body {
        arg_count,
        is_unsafe: false,
        local_tys,
        blocks: vec![Block { statements: stmts, terminator: Terminator::Ret, cleanup: false }],
        identity: id.to_owned(),
    }
}

fn v2_prog(bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::SelectedUnit { roots: BTreeSet::new(), instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 2,
    }
}

fn run_cli(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(bin_path()).args(args).output().expect("spawn anneal-mir-eval");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn cli_format_ty_format_val_and_arg_parsing_edges() {
    let dir = ScopedDir::new("cli-fmt");
    let prog_path = dir.path().join("prog.json");
    let query_path = dir.path().join("query.json");

    let ptr_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let ety = EnumTy {
        id: 1,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::Scalar(IntTy { width: IntWidth::I8, signed: false }),
        discriminants: vec![0, 7],
    };
    let enum_ty = Ty::Enum(ety);
    let opt_u32 = Ty::Option { elem: Box::new(U32_TY) };
    let rto_ty = Ty::RangeTo { elem: Box::new(USIZE_TY) };
    let rfrom_ty = Ty::RangeFrom { elem: Box::new(USIZE_TY) };

    let prog = v2_prog(vec![
        // `format_ty`: `Bool`, `Range`, `Option`, `Array`.
        copy_body(
            "demo::types",
            4,
            vec![
                Ty::Unit,
                Ty::Bool,
                Ty::Range { elem: Box::new(USIZE_TY) },
                opt_u32.clone(),
                Ty::Array { elem: Box::new(U8_TY), len: 4 },
            ],
            Vec::new(),
        ),
        copy_body(
            "demo::ret_ptr",
            1,
            vec![ptr_u8.clone(), ptr_u8],
            vec![assign(0, Rvalue::Use { operand: cp(1), with_retag: false })],
        ),
        copy_body(
            "demo::ret_enum",
            1,
            vec![enum_ty.clone(), enum_ty],
            vec![assign(0, Rvalue::Use { operand: cp(1), with_retag: false })],
        ),
        copy_body(
            "demo::ret_none",
            0,
            vec![opt_u32],
            vec![assign(
                0,
                Rvalue::AggregateOption { variant_idx: 0, inner_ty: U32_TY, payload: None },
            )],
        ),
        copy_body("demo::ret_unit", 0, vec![Ty::Unit], Vec::new()),
        copy_body(
            "demo::ret_rto",
            1,
            vec![rto_ty.clone(), rto_ty],
            vec![assign(0, Rvalue::Use { operand: cp(1), with_retag: false })],
        ),
        copy_body(
            "demo::ret_rfrom",
            1,
            vec![rfrom_ty.clone(), rfrom_ty],
            vec![assign(0, Rvalue::Use { operand: cp(1), with_retag: false })],
        ),
    ]);
    fs::write(&prog_path, serde_json::to_string(&prog).expect("ser prog")).expect("write prog");
    let p = prog_path.to_str().expect("utf8 prog");

    // `cmd_list` formats `Bool`, `Range`, `Option`, and `Array` parameters.
    let (code, stdout, stderr) = run_cli(&["list", p]);
    assert_eq!(code, Some(0), "stderr={stderr}");
    assert!(
        stdout.contains("demo::types(bool, Range<usize>, Option<u32>, [u8; 4]) -> ()"),
        "stdout={stdout}"
    );

    // `format_val` prints non-zero pointer `+offset` via `--query`.
    let query = Query {
        args: vec![anneal_mir_eval::Val::Ptr(PtrVal {
            alloc_id: Some(2),
            offset_bytes: 4,
            width: IntWidth::Isize,
        })],
        caller_mem: CallerMemory {
            allocations: vec![Allocation {
                alloc_id: 2,
                align_log2: 0,
                mutability: Mutability::Shared,
                bytes: vec![AllocByte::Init { byte: 0, prov: None }; 8],
                live: true,
            }],
        },
    };
    fs::write(&query_path, serde_json::to_string(&query).expect("ser query")).expect("write query");
    let q = query_path.to_str().expect("utf8 query");
    let (c_ptr, out_ptr, err_ptr) = run_cli(&["eval", p, "--body", "demo::ret_ptr", "--query", q]);
    assert_eq!(c_ptr, Some(0), "stderr={err_ptr}");
    assert!(out_ptr.contains("RETURNED ptr(alloc#2+4)"), "out={out_ptr}");

    // `format_val` prints actual enum discriminant (`discr=7`) and `None`.
    let (c_en, out_en, err_en) = run_cli(&["eval", p, "--body", "demo::ret_enum", "--arg", "7"]);
    assert_eq!(c_en, Some(0), "stderr={err_en}");
    assert!(out_en.contains("RETURNED enum#1::v1(discr=7)"), "out={out_en}");

    let (c_none, out_none, err_none) = run_cli(&["eval", p, "--body", "demo::ret_none"]);
    assert_eq!(c_none, Some(0), "stderr={err_none}");
    assert!(out_none.contains("RETURNED None"), "out={out_none}");

    // `parse_arg_spec` accepts untyped `"unit"` before arity validation (`3`
    // vs parse error `1`), and `parse_arg_for_ty` strips `..` for `RangeTo` /
    // `RangeFrom`.
    let (c_unit, out_unit, err_unit) =
        run_cli(&["eval", p, "--body", "demo::ret_unit", "--arg", "unit"]);
    assert_eq!(c_unit, Some(3), "stdout={out_unit} stderr={err_unit}");
    assert!(out_unit.contains("entry arguments do not match"), "out={out_unit}");

    let (c_rto, out_rto, err_rto) =
        run_cli(&["eval", p, "--body", "demo::ret_rto", "--arg", "..5"]);
    assert_eq!(c_rto, Some(0), "stderr={err_rto}");
    assert!(out_rto.contains("RETURNED ..5"), "out={out_rto}");

    let (c_rf, out_rf, err_rf) = run_cli(&["eval", p, "--body", "demo::ret_rfrom", "--arg", "3.."]);
    assert_eq!(c_rf, Some(0), "stderr={err_rf}");
    assert!(out_rf.contains("RETURNED 3.."), "out={out_rf}");
}

#[test]
fn unwind_cleanup_zst_disjoint_rvalue_mentions_and_force_allocation_edges() {
    // `UnwindAction::deserialize` requires `"block"` on `"cleanup"`.
    let err_cleanup = serde_json::from_str::<UnwindAction>(r#"{"kind":"cleanup"}"#).unwrap_err();
    assert!(err_cleanup.to_string().contains("missing field `block`"), "{err_cleanup}");

    // `spans_disjoint` treats zero-sized mutable spans inside another span as
    // disjoint (`a.size == 0 || b.size == 0`).
    let zst_mid = RefAccessSpan { alloc_id: 1, offset: 2, size: 0, is_mut: true };
    let full = RefAccessSpan { alloc_id: 1, offset: 0, size: 4, is_mut: true };
    assert!(spans_pairwise_disjoint(&[zst_mid, full]));

    // `is_fake_ptr_metadata_local_v2` invokes `rvalue_mentions_local_v2`, which
    // must detect `lid` inside `AggregateOption` and `AggregateTuple`.
    let ptr_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let fake_assign = assign(
        2,
        Rvalue::FakeAddressOf {
            place: Place { local: 1, projection: vec![ProjectionElem::Deref] },
        },
    );
    let body_opt = copy_body(
        "demo::fake_opt",
        1,
        vec![Ty::Option { elem: Box::new(ptr_u8.clone()) }, ref_u8.clone(), ptr_u8.clone()],
        vec![
            fake_assign.clone(),
            assign(
                0,
                Rvalue::AggregateOption {
                    variant_idx: 1,
                    inner_ty: ptr_u8.clone(),
                    payload: Some(Box::new(cp(2))),
                },
            ),
        ],
    );
    assert!(!is_fake_ptr_metadata_local_v2(&body_opt, 2));

    let body_tup = copy_body(
        "demo::fake_tup",
        1,
        vec![Ty::Tuple { fields: vec![ptr_u8.clone()] }, ref_u8, ptr_u8],
        vec![fake_assign, assign(0, Rvalue::AggregateTuple { fields: vec![cp(2)] })],
    );
    assert!(!is_fake_ptr_metadata_local_v2(&body_tup, 2));

    // `MachineState::force_allocation` rejects `frames.len() != 1`.
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let simple = v2_prog(vec![copy_body("demo::id", 0, vec![U32_TY, U32_TY], Vec::new())]);
    let mut st = MachineState::init(&simple, 0, &[], &cfg).expect("init state");
    st.frames.push(st.frames[0].clone());
    let err_frames = st.force_allocation(&simple, 1, &cfg).unwrap_err();
    assert_eq!(err_frames.kind, FaultKind::Unsupported);
    assert!(
        err_frames.reason.contains("force_allocation requires single active frame"),
        "{}",
        err_frames.reason
    );

    // `force_allocation` on an already-moved `Immediate { val: None }` local
    // propagates `mark_move_deinit_span` so subsequent deref yields
    // `UbClass::MoveDeinitLocalRead` rather than `UninitMemoryRead`.
    let ptr_u32 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U32_TY) };
    let deref_2 = Operand::Copy { local: 2, projection: vec![ProjectionElem::Deref] };
    let mv_before_ref = v2_prog(vec![copy_body(
        "demo::mv_then_ref",
        0,
        vec![U32_TY, U32_TY, ptr_u32, U32_TY],
        vec![
            Statement::StorageLive { local: 1 },
            assign(
                1,
                Rvalue::Use {
                    operand: Operand::Constant { ty: U32_TY, lit: ConstLit::Scalar { bits: 7 } },
                    with_retag: false,
                },
            ),
            assign(
                3,
                Rvalue::Use {
                    operand: Operand::Move { local: 1, projection: Vec::new() },
                    with_retag: false,
                },
            ),
            assign(2, Rvalue::AddressOf { mutability: Mutability::Shared, place: Place::local(1) }),
            assign(0, Rvalue::Use { operand: deref_2, with_retag: false }),
        ],
    )]);
    let mut mv_st = MachineState::init(&mv_before_ref, 0, &[], &cfg).expect("init mv_before_ref");
    for _ in 0..3 {
        let out = mv_st.step(&mv_before_ref, &cfg);
        assert!(matches!(out, StepOutcome::Stepped { .. }), "{out:?}");
    }
    let _place = mv_st.force_allocation(&mv_before_ref, 1, &cfg).expect("force_allocation moved");
    let _step_addr = mv_st.step(&mv_before_ref, &cfg);
    match mv_st.step(&mv_before_ref, &cfg) {
        StepOutcome::Fault(f) => {
            assert_eq!(f.kind, FaultKind::Undefined, "{f:?}");
            assert_eq!(f.ub_class, Some(UbClass::MoveDeinitLocalRead), "{f:?}");
        }
        other => panic!("expected MoveDeinitLocalRead fault, got {other:?}"),
    }
}
