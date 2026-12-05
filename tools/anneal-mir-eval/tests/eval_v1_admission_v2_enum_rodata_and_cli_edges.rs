// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for Profile v1 admission, Profile v2 enum overlap, pointer
//! offset, and `.rodata` UTF-8 checks, `UnwindAction` JSON maps, `memory`
//! spans/alloc-ids, and `anneal-mir-eval` CLI argument parsing.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    fs::{self, DirBuilder},
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, CastKind, ConstLit, EnumTagRepr,
    EnumTy, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, MemoryState, Mutability, Operand,
    Outcome, PanicStrategy, Place, Program, ProjectionElem, PtrVal, RefAccessSpan, RodataByte,
    Rvalue, Scope, Statement, TargetEndian, TerminalOut, Terminator, Ty, UbClass, UnOp,
    UnwindAction, Val, eval_body_with_caller_mem, eval_const_lit, has_escaping_rodata_ptr,
    ref_access_spans, validate_body_entry, validate_body_in_program,
};

const U8_IT: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U8_TY: Ty = Ty::Int(U8_IT);
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
static NEXT_DIR_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_DIR_ID.fetch_add(1, Ordering::Relaxed);
        let name = format!("anneal-mir-eval-{tag}-{}-{id}", std::process::id());
        let path = std::env::temp_dir().join(name);
        let mut builder = DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            builder.mode(0o700);
        }
        builder.create(&path).expect("create exclusive temp dir");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn ref_ty(m: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pointee) }
}
fn raw_ty(pointee: Ty) -> Ty {
    Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(pointee) }
}
fn cp(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}
fn use_op(local: u32, operand: Operand) -> Statement {
    assign(local, Rvalue::Use { operand, with_retag: false })
}
fn ret_blk(statements: Vec<Statement>) -> Block {
    Block { statements, terminator: Terminator::Ret, cleanup: false }
}
fn call_blk(callee: u32, args: Vec<Operand>) -> Block {
    let terminator = Terminator::Call {
        callee,
        args,
        dst_local: 0,
        dst_projection: Vec::new(),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    Block { statements: Vec::new(), terminator, cleanup: false }
}
fn body(id: &str, arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: id.into() }
}
fn enum_ty(discriminants: Vec<u128>) -> EnumTy {
    EnumTy {
        id: 1,
        tag_repr: EnumTagRepr::Scalar(U8_IT),
        discr_width: IntWidth::I8,
        discr_signed: false,
        discriminants,
    }
}
fn prog(mir_profile_version: u32, bodies: Vec<Body>) -> Program {
    let roots: BTreeSet<String> = bodies.iter().map(|b| b.identity.clone()).collect();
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
fn assert_unsup(res: Result<(), FaultDetail>, needle: &str) {
    let err = res.expect_err("expected Unsupported fault");
    assert_eq!(err.kind, FaultKind::Unsupported, "got {err:?}");
    assert!(err.ub_class.is_none(), "got {err:?}");
    assert!(err.reason.contains(needle), "expected {needle:?} in {:?}", err.reason);
}
fn eval_v2(p: &Program, args: &[Val], cm: CallerMemory) -> Outcome {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    eval_body_with_caller_mem(p, 0, args, cm, 64, &cfg).outcome
}
fn assert_v2_unsup(outcome: Outcome, needle: &str) {
    let Outcome::Fault(err) = outcome else { panic!("expected fault, got {outcome:?}") };
    assert_unsup(Err(err), needle);
}

#[test]
fn v1_transitive_admission_call_args_and_v2_fake_addr_edges() {
    // `rvalue_mentions_local_v2` must inspect both sides of `Binary`.
    let raw_slice = raw_ty(Ty::Slice { elem: Box::new(U8_TY) });
    let v2_cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let deref1 = Place { local: 1, projection: vec![ProjectionElem::Deref] };
    for (left, right) in [(cp(2), cp(1)), (cp(1), cp(2))] {
        let stmts = vec![
            assign(2, Rvalue::FakeAddressOf { place: deref1.clone() }),
            assign(0, Rvalue::Binary { op: BinOp::Eq, left, right }),
        ];
        let b = body(
            "demo::fake",
            1,
            vec![Ty::Bool, raw_slice.clone(), raw_slice.clone()],
            vec![ret_blk(stmts)],
        );
        assert_unsup(
            validate_body_entry(&b, &v2_cfg),
            "FakeAddressOf outside metadata-only temporaries",
        );
    }
    let ok_s = vec![
        assign(2, Rvalue::FakeAddressOf { place: deref1 }),
        assign(0, Rvalue::Unary { op: UnOp::PtrMetadata, operand: cp(2) }),
    ];
    let ok_b =
        body("demo::meta", 1, vec![USIZE_TY, raw_slice.clone(), raw_slice], vec![ret_blk(ok_s)]);
    assert_eq!(validate_body_entry(&ok_b, &v2_cfg), Ok(()));

    // `call_args_match_body`: both sides of `structural_eq && eval_const_lit`.
    let v1_cfg = EvalConfig::profile_v1();
    let take_bool = body("demo::bool", 1, vec![Ty::Unit, Ty::Bool], vec![ret_blk(vec![])]);
    for (bad_ty, bits) in [(Ty::Bool, 2u128), (U8_TY, 1u128)] {
        let arg = Operand::Constant { ty: bad_ty, lit: ConstLit::Scalar { bits } };
        let caller =
            body("demo::c", 0, vec![Ty::Unit], vec![call_blk(1, vec![arg]), ret_blk(vec![])]);
        let p = prog(1, vec![caller.clone(), take_bool.clone()]);
        assert_unsup(
            validate_body_in_program(&p, &caller, &v1_cfg),
            "Profile v1 call terminator fails static admission",
        );
    }

    // `single_body_static_admitted_v1` conjuncts checked via an uncalled body.
    let noop = body("demo::noop", 0, vec![Ty::Unit], vec![ret_blk(vec![])]);
    let entry =
        body("demo::entry", 0, vec![Ty::Unit], vec![call_blk(1, Vec::new()), ret_blk(vec![])]);
    let with_extra = |ver, extra| prog(ver, vec![entry.clone(), noop.clone(), extra]);
    assert_eq!(validate_body_in_program(&with_extra(1, noop.clone()), &entry, &v1_cfg), Ok(()));

    let cast_rv = Rvalue::Cast { cast_kind: CastKind::IntToInt, operand: cp(1), ty: U32_TY };
    let bad_cast =
        body("demo::cast", 1, vec![U8_TY, U32_TY], vec![ret_blk(vec![assign(0, cast_rv)])]);
    let stor = body(
        "demo::stor",
        0,
        vec![Ty::Unit],
        vec![ret_blk(vec![Statement::StorageLive { local: 9 }])],
    );
    for bad in [
        with_extra(2, noop.clone()),
        with_extra(1, body("", 0, vec![Ty::Unit], vec![ret_blk(vec![])])),
        with_extra(1, body("demo::empty", 0, vec![Ty::Unit], vec![])),
        with_extra(1, stor),
        with_extra(1, bad_cast),
        with_extra(1, body("demo::str_loc", 0, vec![Ty::Unit, Ty::Str], vec![ret_blk(vec![])])),
    ] {
        assert_unsup(
            validate_body_in_program(&bad, &entry, &v1_cfg),
            "transitive Profile v1 body static admission",
        );
    }
}

#[test]
fn v2_enum_overlap_ptr_offset_and_rodata_utf8_edges() {
    // `(Enum(u8), u32, u8)` exercises `overlap_abi_repr_v2` `Enum` arm.
    let ety = enum_ty(vec![0, 1]);
    let tup_ty = Ty::Tuple { fields: vec![Ty::Enum(ety.clone()), U32_TY, U8_TY] };
    let self_copy =
        body("demo::self_copy", 1, vec![Ty::Unit, tup_ty], vec![ret_blk(vec![use_op(1, cp(1))])]);
    let arg_tup = Val::Tuple(vec![Val::EnumVal { ty: ety, variant: 0 }, Val::u32(7), Val::u8(9)]);
    match eval_v2(&prog(2, vec![self_copy]), &[arg_tup], CallerMemory::default()) {
        Outcome::Fault(err) => {
            assert_eq!(err.kind, FaultKind::Undefined);
            assert_eq!(err.ub_class, Some(UbClass::OverlappingMemoryCopy), "got {err:?}");
        }
        other => panic!("expected OverlappingMemoryCopy fault, got {other:?}"),
    }

    // `eval_ptr_offset_v2` rejects non-`isize`/`usize` counts, accepts `isize`.
    let off_p = |count_ty: Ty| {
        let right = Operand::Constant { ty: count_ty, lit: ConstLit::Scalar { bits: 1 } };
        let stmt = assign(0, Rvalue::Binary { op: BinOp::Offset, left: cp(1), right });
        let tys = vec![raw_ty(U8_TY), raw_ty(U8_TY)];
        prog(2, vec![body("demo::off", 1, tys, vec![ret_blk(vec![stmt])])])
    };
    let cm = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 1,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: vec![AllocByte::Init { byte: 0, prov: None }; 4],
            live: true,
        }],
    };
    let p_arg = Val::Ptr(PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize });
    assert_v2_unsup(
        eval_v2(&off_p(U32_TY), std::slice::from_ref(&p_arg), cm.clone()),
        "pointer offset count must be isize or usize",
    );
    assert!(matches!(
        eval_v2(&off_p(ISIZE_TY), &[p_arg], cm),
        Outcome::Returned(TerminalOut::Returned {
            ret: Val::Ptr(PtrVal { alloc_id: Some(1), offset_bytes: 1, .. }),
            ..
        })
    ));

    // `eval_rodata_str_const_v2` fails closed on non-UTF-8 initialized bytes.
    let rodata_prog = |bytes: Vec<u8>| {
        let lit = ConstLit::RodataRef {
            bytes: bytes.into_iter().map(|byte| RodataByte::Init { byte }).collect(),
            align_log2: 0,
            offset_bytes: 0,
            slice_len: Some(2),
        };
        let str_ty = ref_ty(Mutability::Shared, Ty::Str);
        let s1 = use_op(1, Operand::Constant { ty: str_ty.clone(), lit });
        let s0 = use_op(0, Operand::Constant { ty: Ty::Unit, lit: ConstLit::ZeroSized });
        prog(2, vec![body("demo::ro", 0, vec![Ty::Unit, str_ty], vec![ret_blk(vec![s1, s0])])])
    };
    assert_v2_unsup(
        eval_v2(&rodata_prog(vec![0xff, 0xfe]), &[], CallerMemory::default()),
        "rodata constant is not valid UTF-8",
    );
    assert!(matches!(
        eval_v2(&rodata_prog(vec![b'o', b'k']), &[], CallerMemory::default()),
        Outcome::Returned(TerminalOut::Returned { ret: Val::Unit, .. })
    ));
}

#[test]
fn ir_unwind_action_map_memory_bool_spans_and_rodata_alloc_ids() {
    for (raw, expected) in [
        (r#"{"kind":"continue"}"#, UnwindAction::Continue),
        (r#"{"kind":"terminate"}"#, UnwindAction::Terminate),
        (r#"{"kind":"unreachable"}"#, UnwindAction::Unreachable),
        (r#"{"kind":"cleanup","block":2}"#, UnwindAction::Cleanup { block: 2 }),
    ] {
        assert_eq!(serde_json::from_str::<UnwindAction>(raw).unwrap(), expected);
    }
    for (bad, needle) in [
        (r#"{"kind":"continue","kind":"terminate"}"#, "duplicate field"),
        (r#"{"kind":"cleanup","block":1,"block":2}"#, "duplicate field"),
        (r#"{"kind":"continue","block":0}"#, "unexpected field"),
        (r#"{"kind":"terminate","block":0}"#, "unexpected field"),
    ] {
        let msg = serde_json::from_str::<UnwindAction>(bad).unwrap_err().to_string();
        assert!(msg.contains(needle), "expected {needle:?} in {msg:?}");
    }

    assert_eq!(eval_const_lit(&Ty::Bool, &ConstLit::Scalar { bits: 0 }), Ok(Val::Bool(false)));
    assert_eq!(eval_const_lit(&Ty::Bool, &ConstLit::Scalar { bits: 1 }), Ok(Val::Bool(true)));
    let bad_bool = eval_const_lit(&Ty::Bool, &ConstLit::Scalar { bits: 2 }).unwrap_err();
    assert_eq!(bad_bool.kind, FaultKind::Undefined);
    assert_eq!(bad_bool.ub_class, Some(UbClass::SyntheticInvalidConstOrSwitch));

    let ptr = PtrVal { alloc_id: Some(7), offset_bytes: 2, width: IntWidth::Isize };
    let sl = Val::SlicePtr { ptr, len: 5 };
    assert_eq!(
        ref_access_spans(&ref_ty(Mutability::Shared, Ty::Str), &sl),
        vec![RefAccessSpan { is_mut: false, alloc_id: 7, offset: 2, size: 5 }]
    );
    assert_eq!(
        ref_access_spans(&ref_ty(Mutability::Mut, Ty::Str), &sl),
        vec![RefAccessSpan { is_mut: true, alloc_id: 7, offset: 2, size: 5 }]
    );

    let cm = CallerMemory::default();
    let mut mem = MemoryState::entry_memory_with_caller(&cm).unwrap();
    let aid = mem.try_allocate_rodata(vec![AllocByte::Init { byte: b'a', prov: None }], 0).unwrap();
    let ro = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(aid), offset_bytes: 0, width: IntWidth::Isize },
        len: 1,
    };
    assert!(has_escaping_rodata_ptr(&cm, &mem, &ref_ty(Mutability::Shared, Ty::Str), &ro));
    assert!(!has_escaping_rodata_ptr(&cm, &mem, &raw_ty(Ty::Str), &ro));
    assert!(!has_escaping_rodata_ptr(&cm, &mem, &ref_ty(Mutability::Shared, U8_TY), &ro));
}

#[test]
fn cli_enum_byte_slice_endian_list_profile_and_trace_edges() {
    let dir = TempDir::new("cli-edges");
    let (v1_path, v2_path, m_path) =
        (dir.0.join("v1.json"), dir.0.join("v2.json"), dir.0.join("m.json"));
    let enum_b = body(
        "rust-path-v1::demo::enum_discr",
        1,
        vec![U8_TY, Ty::Enum(enum_ty(vec![10, 20]))],
        vec![ret_blk(vec![assign(0, Rvalue::Discriminant { place: Place::local(1) })])],
    );
    let slice_b = body(
        "rust-path-v1::demo::slice_len",
        1,
        vec![USIZE_TY, ref_ty(Mutability::Shared, Ty::Slice { elem: Box::new(U8_TY) })],
        vec![ret_blk(vec![assign(0, Rvalue::Unary { op: UnOp::PtrMetadata, operand: cp(1) })])],
    );
    fs::write(&v1_path, serde_json::to_string(&prog(1, vec![enum_b])).unwrap()).unwrap();
    fs::write(&v2_path, serde_json::to_string(&prog(2, vec![slice_b])).unwrap()).unwrap();
    let h = "a".repeat(64);
    let manifest_json = format!(
        "{{\
        \"schema_version\":5,\"compiler\":{{\"commit\":\"0123\",\"version\":\"1.100.0\",\
        \"sysroot\":\"/s\",\"rustc_sha256\":\"{h}\",\"driver\":{{\"linkage\":\"dynamic_dso\",\
        \"driver_sha256\":\"{h}\",\"dso_digests\":{{}}}}}},\"configuration\":{{\"crate_root\":\
        \"src/lib.rs\",\"crate_name\":\"demo\",\"crate_type\":\"lib\",\"panic\":\"unwind\",\
        \"edition\":\"2024\",\"target\":\"powerpc64-unknown-linux-gnu\",\"cfg\":[],\"env\":{{}},\
        \"opt_level\":0,\"debug_assertions\":false,\"overflow_checks\":false,\
        \"mir_preserve_ub\":true,\"pointer_bits\":64,\"endian\":\"big\",\
        \"declared_source_files\":[\"src/lib.rs\"]}},\"source_files\":[],\"census\":[],\
        \"selected\":[],\"unsupported\":[],\"program\":{{\"scope\":{{\"kind\":\"crate\"}},\
        \"mir_profile_version\":2,\"bodies\":[{{\"arg_count\":0,\"is_unsafe\":false,\
        \"identity\":\"rust-path-v1::demo::unit\",\"local_tys\":[{{\"kind\":\"unit\"}}],\
        \"blocks\":[{{\"statements\":[],\"terminator\":{{\"kind\":\"ret\"}}}}]}}]}}}}"
    );
    fs::write(&m_path, &manifest_json).unwrap();

    let (p1, p2, ms) =
        (v1_path.to_str().unwrap(), v2_path.to_str().unwrap(), m_path.to_str().unwrap());
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_anneal-mir-eval")).args(args).output().unwrap()
    };

    let out_v0 = run(&["eval", p1, "--arg", "variant:0"]);
    assert_eq!(out_v0.status.code(), Some(0));
    let s0 = String::from_utf8_lossy(&out_v0.stdout);
    assert!(s0.contains("RETURNED 10u8") && !s0.contains("    step "), "{s0}");

    let out_v1 = run(&["eval", p1, "--arg", "v1", "--trace"]);
    assert_eq!(out_v1.status.code(), Some(0));
    let s1 = String::from_utf8_lossy(&out_v1.stdout);
    assert!(s1.contains("RETURNED 20u8") && s1.contains("    step   0:"), "{s1}");

    let cases: [(&[&str], i32, &str, bool); 7] = [
        (&["eval", p1, "--arg", "variant:2"], 1, "variant index 2 out of bounds (len=2)", false),
        (&["eval", p2, "--profile-v2", "--arg", "[]"], 0, "RETURNED 0usize", true),
        (&["eval", p2, "--profile-v2", "--arg", "bytes:4,5"], 0, "RETURNED 2usize", true),
        // `--profile-v2` on big-endian manifest without `--endian`.
        (&["eval", ms, "--profile-v2"], 3, "only supports little-endian targets", false),
        (&["list", p1, "--bogus"], 1, "unexpected flag '--bogus'", false),
        (&["list", p1, p1], 1, "unexpected flag", false),
        (&["eval", ms, "--profile-v2", "--strict-v1"], 1, "cannot combine --strict-v1", false),
    ];
    for (args, code, needle, check_out) in cases {
        let out = run(args);
        assert_eq!(out.status.code(), Some(code), "args={args:?}");
        let txt = String::from_utf8_lossy(if check_out { &out.stdout } else { &out.stderr });
        assert!(txt.contains(needle), "args={args:?}, expected {needle:?} in {txt:?}");
    }
}
