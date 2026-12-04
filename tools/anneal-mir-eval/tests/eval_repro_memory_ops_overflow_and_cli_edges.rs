// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal_mir_eval` overflow-pair predicates, memory escape
//! and unadmitted enum checks, counterexample probing/shrinking, Rust
//! reproducer formatting, and CLI hex/exit-code precedence.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    env, fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallerMemory, ConstLit, CoreCallOp,
    EnumTagRepr, EnumTy, EvalConfig, FaultKind, IntTy, IntWidth, MemoryState,
    Mutability::Shared,
    Operand, Outcome, PanicStrategy, Place, ProbeConfig, Program,
    ProjectionElem::{self, Deref, Downcast, Field, Index},
    PtrVal, Rvalue, ScalarVal, Scope, Statement,
    TargetEndian::Little,
    Terminator::{self, Goto, Ret},
    TraceLocation, Ty, UbClass,
    UnwindAction::Continue,
    Val, check_val, eval_body_with_caller_mem, eval_const_lit, format_rust_panic_reproducer,
    minimize_panic_counterexample, probe_body, refs_stay_in_caller_mem, val_ty,
};

static NONCE: AtomicU64 = AtomicU64::new(0);
const U8_TY: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U8: Ty = Ty::Int(U8_TY);
const I8: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });
const U32: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const I32: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: true });
const USZ: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISZ: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });

struct TempFile(PathBuf);
impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

fn prj(local: u32, projection: Vec<ProjectionElem>) -> Operand {
    Operand::Copy { local, projection }
}
fn cp(local: u32) -> Operand {
    prj(local, vec![])
}
fn set(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: vec![], value }
}
fn uo(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn bin(op: BinOp, left: Operand, right: Operand) -> Rvalue {
    Rvalue::Binary { op, left, right }
}
fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}
fn ci(ty: Ty, bits: u128) -> Operand {
    Operand::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn sl_ty(elem: Ty) -> Ty {
    Ty::Ref { mutability: Shared, pointee: Box::new(Ty::Slice { elem: Box::new(elem) }) }
}
fn opt_ty(elem: Ty) -> Ty {
    Ty::Option { elem: Box::new(elem) }
}
fn sp(aid: u64, len: u64) -> Val {
    let ptr = PtrVal { alloc_id: Some(aid), offset_bytes: 0, width: IntWidth::Isize };
    Val::SlicePtr { ptr, len }
}
fn some_v(v: Val) -> Val {
    Val::OptionVal(Some(Box::new(v)))
}
fn sw(l: u32, t: u32, f: u32) -> Terminator {
    Terminator::SwitchInt { operand: cp(l), targets: vec![(1, t)], otherwise: f }
}
fn ab_t(target: u32) -> Terminator {
    let msg = AssertKind::BoundsCheck;
    Terminator::Assert { cond: ci(Ty::Bool, 0), expected: true, msg, target, unwind: Continue }
}
fn body_n(id: &str, arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: id.into() }
}
fn ret_b(id: &str, arg_count: usize, local_tys: Vec<Ty>, stmts: Vec<Statement>) -> Body {
    body_n(id, arg_count, local_tys, vec![blk(stmts, Ret)])
}
fn uncond(id: &str, args: Vec<Ty>) -> Body {
    let mut tys = vec![Ty::Unit];
    tys.extend(args);
    body_n(id, tys.len() - 1, tys, vec![blk(vec![], ab_t(1)), blk(vec![], Ret)])
}
fn sw_ab(id: &str, arg_count: usize, extra: Vec<Ty>, stmts: Vec<Statement>, l: u32) -> Body {
    let mut tys = vec![Ty::Unit];
    tys.extend(extra);
    body_n(
        id,
        arg_count,
        tys,
        vec![blk(stmts, sw(l, 1, 2)), blk(vec![], ab_t(2)), blk(vec![], Ret)],
    )
}
fn alloc1(bs: &[u8]) -> Allocation {
    let bytes = bs.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect();
    Allocation { alloc_id: 1, align_log2: 0, mutability: Shared, bytes, live: true }
}
fn v2_prog(bodies: Vec<Body>) -> Program {
    let scope = Scope::SelectedUnit { roots: BTreeSet::new(), instantiations: BTreeSet::new() };
    Program {
        scope,
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    }
}
fn run_shrink(body: Body, args: Vec<Val>, mem: CallerMemory) -> (Vec<Val>, CallerMemory) {
    let (prog, cfg) = (v2_prog(vec![body]), EvalConfig::profile_v2(Little));
    let tr = eval_body_with_caller_mem(&prog, 0, &args, mem.clone(), 200, &cfg);
    assert!(matches!(tr.outcome, Outcome::Aborted { .. }), "got {:?}", tr.outcome);
    let (ma, mm, _) = minimize_panic_counterexample(&prog, 0, args, mem, tr, 200, &cfg);
    let re = eval_body_with_caller_mem(&prog, 0, &ma, mm.clone(), 200, &cfg);
    assert!(matches!(re.outcome, Outcome::Aborted { .. }), "re-eval got {:?}", re.outcome);
    (ma, mm)
}

#[test]
fn overflow_pair_memory_and_counterexample_edges() {
    let bad = ScalarVal::from_raw_untruncated(IntWidth::I8, false, 300);
    assert_eq!(val_ty(&Val::Tuple(vec![Val::Scalar(bad), Val::Bool(false)])), None);
    let ovf_ty = Ty::OverflowPair(U8_TY);
    assert_eq!(val_ty(&Val::Tuple(vec![Val::u8(42), Val::Bool(true)])), Some(ovf_ty.clone()));
    assert!(!check_val(&Val::Tuple(vec![Val::u8(1), Val::u8(0)]), &ovf_ty, true));
    assert!(check_val(&Val::Tuple(vec![Val::u8(1), Val::Bool(false)]), &ovf_ty, true));

    let e_ty = |d| {
        Ty::Enum(EnumTy {
            id: 1,
            discr_width: IntWidth::I8,
            discr_signed: false,
            tag_repr: EnumTagRepr::Scalar(U8_TY),
            discriminants: d,
        })
    };
    let e0 = |d| eval_const_lit(&e_ty(d), &ConstLit::Scalar { bits: 0 });
    assert_eq!(e0(vec![0, 0]).unwrap_err().kind, FaultKind::Unsupported);
    assert!(matches!(e0(vec![0, 1]), Ok(Val::EnumVal { variant: 0, .. })));

    let ref_u8 = Ty::Ref { mutability: Shared, pointee: Box::new(U8) };
    let tup_ty = Ty::Tuple { fields: vec![U8, ref_u8.clone()] };
    let cm = CallerMemory { allocations: vec![alloc1(&[7])] };
    let pv = |id| Val::Ptr(PtrVal { alloc_id: Some(id), offset_bytes: 0, width: IntWidth::Isize });
    let chk_esc = |id| refs_stay_in_caller_mem(&cm, &tup_ty, &Val::Tuple(vec![Val::u8(1), pv(id)]));
    assert_eq!((chk_esc(99), chk_esc(1)), (Err(UbClass::StackRefEscaped), Ok(())));

    let stmts = vec![
        Statement::StorageLive { local: 1 },
        set(1, uo(ci(U8, 5))),
        set(2, Rvalue::Ref { mutability: Shared, place: Place::local(1) }),
        set(0, Rvalue::AggregateTuple { fields: vec![ci(U8, 1), cp(2)] }),
    ];
    let esc = v2_prog(vec![ret_b("demo::esc", 0, vec![tup_ty, U8, ref_u8], stmts)]);
    let (cfg, cm0) = (EvalConfig::profile_v2(Little), CallerMemory::default());
    let tr = eval_body_with_caller_mem(&esc, 0, &[], cm0.clone(), 32, &cfg);
    assert!(
        matches!(tr.outcome, Outcome::Fault(f) if f.ub_class == Some(UbClass::StackRefEscaped))
    );

    let ptr_u8 = Ty::RawPtr { mutability: Shared, pointee: Box::new(U8) };
    let bv = Val::Bytes(vec![AllocByte::Init { byte: 0, prov: Some(50) }]);
    let m = MemoryState::entry_memory_for_args_v2(&cm0, &[ptr_u8], &[bv]).unwrap();
    assert!(m.next_alloc_id >= 51);

    let inf = body_n("demo::inf", 0, vec![Ty::Unit], vec![blk(vec![], Goto { block: 0 })]);
    let un =
        ret_b("demo::un", 1, vec![Ty::Unit, Ty::Tuple { fields: vec![Ty::Never, U8] }], vec![]);
    let pay = prj(1, vec![Downcast { variant_idx: 1 }, Field { field_idx: 0, ty: U8 }]);
    let b1 = vec![
        set(3, uo(pay)),
        set(4, bin(BinOp::Ge, cp(3), ci(U8, 40))),
        set(5, bin(BinOp::Le, cp(3), ci(U8, 50))),
        set(6, bin(BinOp::BitAnd, cp(4), cp(5))),
    ];
    let opt = body_n(
        "demo::opt",
        1,
        vec![Ty::Unit, opt_ty(U8), ISZ, U8, Ty::Bool, Ty::Bool, Ty::Bool],
        vec![
            blk(vec![set(2, Rvalue::Discriminant { place: Place::local(1) })], sw(2, 1, 3)),
            blk(b1, sw(6, 2, 3)),
            blk(vec![], ab_t(3)),
            blk(vec![], Ret),
        ],
    );
    let prog = v2_prog(vec![inf, un, opt]);
    let rf = probe_body(&prog, 0, &ProbeConfig { max_cases: 1, fuel: 3, seed: 1 }, &cfg);
    assert_eq!(rf.first_out_of_fuel.unwrap().fault_location.unwrap().step, 3);
    let pcfg = ProbeConfig { max_cases: 128, fuel: 64, seed: 1 };
    let ru = probe_body(&prog, 1, &pcfg, &cfg);
    assert!(ru.uninhabited_params && !ru.unsupported_param_shape);
    assert!(probe_body(&prog, 2, &pcfg, &cfg).aborted_count > 0);
}

#[test]
fn panic_shrink_shared_alloc_zero_bounds_and_signed_edges() {
    let r0 = |b, a| run_shrink(b, vec![a], CallerMemory::default()).0.remove(0);
    let i32v = |v: i32| Val::Scalar(ScalarVal::new(IntWidth::I32, true, (v as i128) as u128));
    let ne0 = sw_ab(
        "demo::ne0",
        1,
        vec![I32, Ty::Bool],
        vec![set(2, bin(BinOp::Ne, cp(1), ci(I32, 0)))],
        2,
    );
    let rt0 = uncond("demo::rt0", vec![Ty::RangeTo { elem: Box::new(USZ) }]);
    let rf0 = uncond("demo::rf0", vec![Ty::RangeFrom { elem: Box::new(USZ) }]);
    let os = sw_ab(
        "demo::os",
        1,
        vec![opt_ty(U8), ISZ],
        vec![set(2, Rvalue::Discriminant { place: Place::local(1) })],
        2,
    );
    assert_eq!(r0(ne0, i32v(-5)), i32v(1));
    assert_eq!(r0(rt0, Val::RangeTo(8)), Val::RangeTo(0));
    assert_eq!(r0(rf0, Val::RangeFrom(8)), Val::RangeFrom(0));
    assert_eq!(r0(os, some_v(Val::u8(10))), some_v(Val::u8(0)));

    let sl0 = uncond("demo::sl0", vec![sl_ty(U8)]);
    let (ms, sm) =
        run_shrink(sl0, vec![sp(1, 4)], CallerMemory { allocations: vec![alloc1(&[1, 2, 3, 4])] });
    assert_eq!((ms[0].clone(), sm.allocations[0].bytes.len()), (sp(1, 0), 0));

    // Shared `alloc_id` across `(&[u8], &[u8])` and `(&[u8], Option<&[u8]>)`
    // must preserve bytes `[0x55, 0x66, 0x77, 0x88]` while still aborting.
    let smem = CallerMemory { allocations: vec![alloc1(&[0x55, 0x66, 0x77, 0x88])] };
    let idx3 = |sl| prj(sl, vec![Deref, Index { local: 5 }]);
    let tail = |sl| {
        vec![
            set(5, uo(ci(USZ, 3))),
            set(6, uo(idx3(sl))),
            set(7, bin(BinOp::Eq, cp(6), ci(U8, 0x88))),
        ]
    };
    let sp_b = sw_ab(
        "demo::sp",
        2,
        vec![sl_ty(U8), sl_ty(U8), ISZ, sl_ty(U8), USZ, U8, Ty::Bool],
        tail(2),
        7,
    );
    let o_in = prj(2, vec![Downcast { variant_idx: 1 }, Field { field_idx: 0, ty: sl_ty(U8) }]);
    let mut so_s = vec![set(4, uo(o_in))];
    so_s.extend(tail(4));
    let tys = vec![Ty::Unit, sl_ty(U8), opt_ty(sl_ty(U8)), ISZ, sl_ty(U8), USZ, U8, Ty::Bool];
    let bbs = vec![
        blk(vec![set(3, Rvalue::Discriminant { place: Place::local(2) })], sw(3, 1, 3)),
        blk(so_s, sw(7, 2, 3)),
        blk(vec![], ab_t(3)),
        blk(vec![], Ret),
    ];
    let so_b = body_n("demo::so", 2, tys, bbs);
    for (body, a2) in [(sp_b, sp(1, 4)), (so_b, some_v(sp(1, 4)))] {
        let (ma, mm) = run_shrink(body, vec![sp(1, 4), a2.clone()], smem.clone());
        assert_eq!(
            (ma, &mm.allocations[0].bytes),
            (vec![sp(1, 4), a2], &smem.allocations[0].bytes)
        );
    }
}

#[test]
fn format_reproducer_and_cli_hex_precedence_note_edges() {
    let ptr_u8 = Ty::RawPtr { mutability: Shared, pointee: Box::new(U8) };
    let b0 = uncond("rust-path-v1::demo::_helper", vec![opt_ty(ptr_u8), opt_ty(sl_ty(U8))]);
    let pt = Terminator::CoreCall {
        op: CoreCallOp::PanicAbort,
        args: vec![],
        dst: Place::local(0),
        target: Some(1),
        unwind: Continue,
    };
    let b1 = body_n(
        "rust-path-v1::demo::pa_some",
        0,
        vec![Ty::Unit],
        vec![blk(vec![], pt), blk(vec![], Ret)],
    );
    let idb = |id: &str, ty: Ty| ret_b(id, 1, vec![ty.clone(), ty], vec![set(0, uo(cp(1)))]);
    let mv = |l| Operand::Move { local: l, projection: vec![] };
    let ub_b =
        ret_b("demo::ub_div", 0, vec![U32], vec![set(0, bin(BinOp::Div, ci(U32, 1), ci(U32, 0)))]);
    let mv_b = ret_b("demo::move2", 1, vec![U8, U8], vec![set(0, uo(mv(1))), set(0, uo(mv(1)))]);
    let prog = v2_prog(vec![
        b0,
        b1,
        idb("demo::id_i8", I8),
        idb("demo::id_u8", U8),
        idb("demo::id_unit", Ty::Unit),
        uncond("demo::aborts", vec![]),
        ub_b,
        mv_b,
    ]);

    let loc = |def_id| TraceLocation {
        step: 0,
        def_id,
        is_sysroot: false,
        body_identity: None,
        block_idx: 0,
        stmt_idx: 0,
        is_terminator: true,
        kind: None,
    };
    let (mem, cm0) =
        (CallerMemory { allocations: vec![alloc1(&[0xaa, 0xbb])] }, CallerMemory::default());
    let args = vec![
        some_v(Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0x10, width: IntWidth::Isize })),
        some_v(sp(1, 2)),
    ];
    let fmt = |id, a: &[Val], m: &CallerMemory, l| {
        format_rust_panic_reproducer(&prog, id, a, m, Some(&loc(l)), Little)
    };
    let text = fmt(0, &args, &mem, 0);
    assert!(
        text.contains("Some(core::ptr::without_provenance(0x10))")
            && text.contains("Some(&[0xaa, 0xbb])")
            && text.contains("demo::_helper(")
            && text.contains("#[should_panic(expected = \"index out of bounds\")]")
            && !text.contains("#[ignore"),
        "{text}"
    );
    let t1 = fmt(1, &[], &cm0, 1);
    assert!(t1.contains("#[should_panic]") && !t1.contains("#[ignore"), "{t1}");

    let pp = env::temp_dir().join(format!(
        "mir-eval-repro-{}-{}.json",
        std::process::id(),
        NONCE.fetch_add(1, Ordering::Relaxed)
    ));
    let _guard = TempFile(pp.clone());
    fs::write(&pp, serde_json::to_string(&prog).unwrap()).unwrap();
    let p = pp.to_str().unwrap();
    let cli = |a: &[&str], rc: i32, nd: &[&str]| {
        let o = Command::new(env!("CARGO_BIN_EXE_anneal-mir-eval")).args(a).output().unwrap();
        let (out, err) = (String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
        assert_eq!(o.status.code(), Some(rc), "{a:?}: {err}\n{out}");
        if rc == 1 {
            assert!(nd.iter().all(|n| err.contains(n)), "{err}");
        } else {
            assert!(nd.iter().all(|n| out.contains(n)) && err.is_empty(), "{out}\n{err}");
        }
    };
    let ev = |b, a, rc, nd| cli(&["eval", "--body", b, "--arg", a, p], rc, &[nd]);
    ev("demo::id_i8", "0X7f", 0, "RETURNED 127i8");
    ev("demo::id_u8", "0XFF", 0, "RETURNED 255u8");
    ev("demo::id_unit", "", 0, "RETURNED ()");
    ev("demo::id_i8", "0X100", 1, "out of range");
    ev("demo::id_u8", "0X100", 1, "out of range");
    ev("demo::id_unit", "bad", 1, "expected unit argument");
    let fp = |sel: &[&str], rc, nd| {
        let mut a = vec!["--find-panic", "--cases", "4", p];
        a.extend_from_slice(sel);
        cli(&a, rc, nd);
    };
    fp(&["--all"], 2, &["PANIC_COUNTEREXAMPLE", "COUNTEREXAMPLE [class=replayable_miri_ub"]);
    fp(&["--body", "demo::aborts"], 4, &["PANIC_COUNTEREXAMPLE"]);
    cli(&["probe", "--body", "demo::move2", "--cases", "4", p], 2, &["    note: "]);
}
