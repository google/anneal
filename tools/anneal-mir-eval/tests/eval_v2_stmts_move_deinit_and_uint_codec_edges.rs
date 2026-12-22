// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Tests for Profile v2 statements, move-deinit tracking, call guards, and
//! `uint` memory codecs.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallerMemory, ConstLit, CoreCallOp,
    EnumTagRepr, EnumTy, EvalConfig, FaultDetail, FaultKind as Fk, IntTy, IntWidth as Iw,
    LocalSlot, MachineState, MemPlace, Mutability as Mut, Operand as Op, Outcome, PanicStrategy,
    Place, Program, ProjectionElem as Pe, PtrVal, Rvalue as Rv, Scope, Statement as St,
    StepOutcome, TargetEndian as Te, TerminalOut, Terminator as Term, Ty, UbClass as Ub,
    UnwindAction as Ua, Val,
    eval::is_fake_ptr_metadata_local_v2,
    eval_body_with_config,
    memory::{MemoryState, decode_uint, encode_uint, is_slice_all_init},
};

const U8_I: IntTy = IntTy { width: Iw::I8, signed: false };
const U8: Ty = Ty::Int(U8_I);
const U16: Ty = Ty::Int(IntTy { width: Iw::I16, signed: false });
const U32: Ty = Ty::Int(IntTy { width: Iw::I32, signed: false });

fn ptr(m: Mut, p: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(p) }
}
fn cp(local: u32) -> Op {
    Op::Copy { local, projection: vec![] }
}
fn mv(local: u32) -> Op {
    Op::Move { local, projection: vec![] }
}
fn pl(local: u32, projection: Vec<Pe>) -> Place {
    Place { local, projection }
}
fn lv(local: u32) -> St {
    St::StorageLive { local }
}
fn dd(local: u32) -> St {
    St::StorageDead { local }
}
fn cu(ty: Ty, bits: u128) -> Op {
    Op::Constant { ty, lit: ConstLit::Scalar { bits } }
}
fn rv(local: u32, value: Rv) -> St {
    St::Assign { local, projection: vec![], value }
}
fn asn(local: u32, op: Op) -> St {
    rv(local, Rv::Use { operand: op, with_retag: false })
}
fn ret_val(ret: Val) -> Outcome {
    Outcome::Returned(TerminalOut::Returned { ret, caller_mem: CallerMemory::default() })
}
fn prog(ver: u32, bodies: Vec<Body>) -> Program {
    let scope = if ver == 1 {
        Scope::SelectedUnit { roots: ["t::0".into()].into(), instantiations: BTreeSet::new() }
    } else {
        Scope::Crate
    };
    Program {
        scope,
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: ver,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: ver == 1,
    }
}
fn body(id: &str, arg_count: usize, tys: &[Ty], stmts: Vec<St>, is_unsafe: bool) -> Body {
    let blocks = vec![Block { statements: stmts, terminator: Term::Ret, cleanup: false }];
    Body { arg_count, is_unsafe, local_tys: tys.to_vec(), blocks, identity: id.into() }
}
fn b2(tys: &[Ty], stmts: Vec<St>) -> Body {
    body("t::0", 0, tys, stmts, true)
}
fn eval_v2(p: &Program) -> Outcome {
    eval_body_with_config(p, 0, &[], 32, &EvalConfig::for_program(p, None).expect("v2")).outcome
}
fn eval_s(tys: &[Ty], stmts: Vec<St>) -> Outcome {
    eval_v2(&prog(2, vec![b2(tys, stmts)]))
}
fn chk_f(out: &Outcome, kind: Fk, msg: &str) -> FaultDetail {
    let Outcome::Fault(d) = out else { panic!("{msg}: got {out:?}") };
    assert_eq!(d.kind, kind, "{msg}: {d:?}");
    d.clone()
}
fn chk_s(step: StepOutcome, kind: Fk, msg: &str) -> FaultDetail {
    let StepOutcome::Fault(d) = step else { panic!("{msg}: got {step:?}") };
    assert_eq!(d.kind, kind, "{msg}: {d:?}");
    d
}
fn step_v2(base: &MachineState, tys: &[Ty], stmt: St) -> StepOutcome {
    let mut st = base.clone();
    (st.frames[0].block_idx, st.frames[0].stmt_idx) = (0, 0);
    let p = prog(2, vec![b2(tys, vec![stmt])]);
    st.step(&p, &EvalConfig::for_program(&p, None).expect("v2"))
}
fn run_v2(st: &mut MachineState, base: &Program, cfg: &EvalConfig, stmts: &[St]) {
    for s in stmts {
        let mut p = base.clone();
        p.bodies[0].blocks[0].statements = vec![s.clone()];
        st.frames[0].stmt_idx = 0;
        let r = st.step(&p, cfg);
        assert!(matches!(r, StepOutcome::Stepped { .. }), "step: {r:?}");
    }
}
fn byte_ub(base: &MachineState, mp: MemPlace, delta: u64, want: Ub) {
    let mut st = base.clone();
    let idx = st.frames[0].locals.len() as u32;
    let pv =
        PtrVal { alloc_id: Some(mp.alloc_id), offset_bytes: mp.offset + delta, width: Iw::Isize };
    st.frames[0].locals.push(LocalSlot::Immediate { val: Some(Val::Ptr(pv)) });
    let mut tys = vec![U8; idx as usize];
    tys.push(ptr(Mut::Shared, U8));
    let op = Op::Copy { local: idx, projection: vec![Pe::Deref] };
    assert_eq!(chk_s(step_v2(&st, &tys, asn(0, op)), Fk::Undefined, "byte").ub_class, Some(want));
}

#[test]
fn v2_fake_address_of_and_terminator_metadata_guards() {
    let (cu8, mu8) = (ptr(Mut::Shared, U8), ptr(Mut::Mut, U8));
    let op_ty = Ty::OverflowPair(U8_I);
    let addr = |l, s| rv(l, Rv::AddressOf { mutability: Mut::Shared, place: pl(s, vec![]) });
    let fa = |l, p| rv(l, Rv::FakeAddressOf { place: p });
    let d_ref = |l| pl(l, vec![Pe::Deref]);
    let ok_s =
        vec![lv(1), lv(2), lv(3), asn(1, cu(U8, 7)), addr(2, 1), fa(3, d_ref(2)), asn(0, cp(1))];
    let ok_b = b2(&[U8, U8, cu8.clone(), cu8.clone()], ok_s);
    assert!(is_fake_ptr_metadata_local_v2(&ok_b, 3));
    assert_eq!(eval_v2(&prog(2, vec![ok_b])), ret_val(Val::u8(7)));

    let arr = Ty::Array { elem: Box::new(U8), len: 2 };
    let idx_op = Op::Copy { local: 4, projection: vec![Pe::Index { local: 3 }] };
    let pop = ptr(Mut::Shared, op_ty);
    let bad_fa = [
        (1, b2(&[U8, cu8.clone()], vec![fa(1, d_ref(1))])),
        (2, b2(&[U8, cu8.clone(), mu8], vec![fa(2, d_ref(1))])),
        (2, b2(&[U8, pop.clone(), pop], vec![fa(2, d_ref(1))])),
        (3, b2(&[U8, U8, cu8.clone(), cu8.clone(), arr], vec![fa(3, d_ref(2)), asn(1, idx_op)])),
    ];
    for (lid, b) in bad_fa {
        assert!(!is_fake_ptr_metadata_local_v2(&b, lid), "meta lid {lid}");
        let d = chk_f(&eval_v2(&prog(2, vec![b])), Fk::Unsupported, "bad fake_addr");
        assert!(d.reason.contains("FakeAddressOf"), "{d:?}");
    }

    let cc = CoreCallOp::PanicAbort;
    let ac = AssertKind::BoundsCheck;
    let t1 = Term::Assert { cond: cp(3), expected: true, msg: ac, target: 1, unwind: Ua::Continue };
    let t2 = Term::CoreCall {
        op: cc,
        args: vec![cp(3)],
        dst: pl(0, vec![]),
        target: Some(1),
        unwind: Ua::Continue,
    };
    for term in [Term::SwitchInt { operand: cp(3), targets: vec![(0, 1)], otherwise: 1 }, t1, t2] {
        let s = vec![lv(1), lv(2), lv(3), asn(1, cu(U8, 5)), addr(2, 1), fa(3, d_ref(2))];
        let mut b = b2(&[U8, U8, cu8.clone(), cu8.clone()], s);
        b.blocks[0].terminator = Term::Goto { block: 1 };
        b.blocks.push(Block { statements: vec![], terminator: term, cleanup: false });
        b.blocks.push(Block {
            statements: vec![asn(0, cu(U8, 9))],
            terminator: Term::Ret,
            cleanup: false,
        });
        assert!(!is_fake_ptr_metadata_local_v2(&b, 3));
        let d = chk_f(&eval_v2(&prog(2, vec![b])), Fk::Unsupported, "term mention");
        assert!(d.reason.contains("FakeAddressOf"), "{d:?}");
    }
}

#[test]
fn v1_call_terminator_defensive_arg_and_dst_guards() {
    let c1 = body("t::c1", 1, &[U8, U8], vec![asn(0, cp(1))], false);
    let c2 = body("t::c2", 2, &[U8, U8, U8], vec![asn(0, cp(1))], false);
    let caller = body("t::0", 2, &[U8, U8, U8, U8], vec![lv(3)], false);
    let admitted = prog(1, vec![caller, c1, c2]);
    let cfg = EvalConfig::for_program(&admitted, None).expect("v1 cfg");
    let mut st = MachineState::init(&admitted, 0, &[Val::u8(10), Val::u8(20)], &cfg).expect("init");
    assert!(matches!(st.step(&admitted, &cfg), StepOutcome::Stepped { .. }));
    st.force_allocation(&admitted, 1, &cfg).expect("alloc arg1");

    let mk = |callee: u32, args: Vec<Op>, dst_local: u32| {
        let mut p = admitted.clone();
        p.bodies[0].blocks[0].terminator = Term::Call {
            callee,
            args,
            dst_local,
            dst_projection: vec![],
            target: Some(0),
            unwind: Ua::Continue,
        };
        p
    };
    let ok = st.clone().step(&mk(1, vec![cp(1)], 3), &cfg);
    assert!(matches!(ok, StepOutcome::Stepped { .. }), "ok: {ok:?}");
    chk_s(st.clone().step(&mk(2, vec![cp(1), mv(2)], 3), &cfg), Fk::Unsupported, "c+m");
    chk_s(st.clone().step(&mk(1, vec![mv(1)], 3), &cfg), Fk::Unsupported, "mv indirect");
    let mm = chk_s(st.clone().step(&mk(1, vec![cu(Ty::Bool, 1)], 3), &cfg), Fk::Unsupported, "arg");
    assert!(mm.reason.contains("static admission"), "expected static admission reject: {mm:?}");
    let oob_d =
        chk_s(st.clone().step(&mk(1, vec![cp(2)], 99), &cfg), Fk::Unsupported, "static oob");
    assert!(oob_d.reason.contains("static admission"), "{oob_d:?}");
    let mut st_pop = st.clone();
    st_pop.frames[0].locals.pop();
    let miss = chk_s(st_pop.step(&mk(1, vec![cp(2)], 3), &cfg), Fk::Unsupported, "runtime oob dst");
    assert!(miss.reason.contains("out of bounds"), "{miss:?}");

    st.force_allocation(&admitted, 3, &cfg).expect("alloc local3");
    let u = chk_s(st.clone().step(&mk(1, vec![cp(3)], 0), &cfg), Fk::Undefined, "uninit");
    assert_eq!(u.ub_class, Some(Ub::UninitMemoryRead), "expected UninitMemoryRead on {u:?}");
    chk_s(st.step(&mk(1, vec![cp(2)], 3), &cfg), Fk::Unsupported, "indirect dst");
}

#[test]
fn v2_statement_nop_place_mention_storage_assign_and_unsupported() {
    let cu8 = ptr(Mut::Shared, U8);
    let addr = |d, s| rv(d, Rv::AddressOf { mutability: Mut::Shared, place: pl(s, vec![]) });
    let pm = |l, p| St::PlaceMention { local: l, projection: p };
    let ok_s = vec![
        St::Nop,
        lv(1),
        lv(2),
        asn(1, cu(U8, 7)),
        pm(1, vec![]),
        asn(2, mv(1)),
        lv(1),
        asn(1, cu(U8, 88)),
        asn(0, cp(1)),
    ];
    assert_eq!(eval_s(&[U8, U8, U8], ok_s), ret_val(Val::u8(88)));

    // Re-live StorageLive(1) clears moved_locals -> UninitLocalRead.
    let p_rl = prog(2, vec![b2(&[U8, U8, U8], vec![])]);
    let c2 = EvalConfig::for_program(&p_rl, None).expect("v2");
    let mut st_rl = MachineState::init(&p_rl, 0, &[], &c2).expect("init");
    run_v2(&mut st_rl, &p_rl, &c2, &[lv(1), lv(2), asn(1, cu(U8, 7)), asn(2, mv(1)), lv(1)]);
    assert_eq!(
        chk_s(step_v2(&st_rl, &[U8, U8, U8], asn(0, cp(1))), Fk::Undefined, "rl").ub_class,
        Some(Ub::UninitLocalRead)
    );

    let d2 = Op::Copy { local: 2, projection: vec![Pe::Deref] };
    let rl_out = eval_s(
        &[U8, U8, cu8.clone()],
        vec![lv(1), lv(2), asn(1, cu(U8, 9)), addr(2, 1), lv(1), asn(0, d2)],
    );
    chk_f(&rl_out, Fk::Undefined, "relive");

    for s in [pm(1, vec![Pe::Deref]), dd(0), St::Unsupported] {
        chk_f(&eval_s(&[U8, cu8.clone()], vec![s, asn(0, cu(U8, 1))]), Fk::Unsupported, "unsup");
    }

    let init_p = prog(2, vec![b2(&[U8, U8], vec![asn(1, cu(U8, 4))])]);
    let st = MachineState::init(&init_p, 0, &[], &c2).expect("init");
    for s in [pm(99, vec![]), lv(99), dd(99), asn(99, cu(U8, 1))] {
        chk_s(step_v2(&st, &[U8, U8], s), Fk::Unsupported, "oob stmt");
    }
    chk_s(step_v2(&st, &[U8, Ty::Str], pm(1, vec![])), Fk::Unsupported, "unsized");

    // `*const` store refusal during dest resolution precedes rvalue `Move(99)`.
    let d_wr = St::Assign {
        local: 1,
        projection: vec![Pe::Deref],
        value: Rv::Use { operand: mv(99), with_retag: false },
    };
    let ord_out = eval_s(&[U8, cu8, U8], vec![lv(1), lv(2), asn(2, cu(U8, 3)), addr(1, 2), d_wr]);
    let ord_d = chk_f(&ord_out, Fk::Undefined, "const-store dest resolves before rvalue");
    assert!(ord_d.reason.contains("store through"), "{ord_d:?}");
}

#[test]
fn v2_move_deinit_byte_tracking_and_zst_enum_live_slot() {
    let base = prog(2, vec![b2(&[U8, U16, U16, U16], vec![])]);
    let cfg = EvalConfig::for_program(&base, None).expect("v2 cfg");
    let mut st_a = MachineState::init(&base, 0, &[], &cfg).expect("init a");
    let sa = [
        lv(1),
        lv(2),
        lv(3),
        asn(1, cu(U16, 0x1234)),
        asn(2, cu(U16, 0x5678)),
        asn(3, mv(1)),
        asn(3, mv(2)),
    ];
    run_v2(&mut st_a, &base, &cfg, &sa);
    let p1 = st_a.force_allocation(&base, 1, &cfg).expect("alloc 1");
    let p2 = st_a.force_allocation(&base, 2, &cfg).expect("alloc 2");
    byte_ub(&st_a, p1, 0, Ub::MoveDeinitLocalRead);
    byte_ub(&st_a, p1, 1, Ub::MoveDeinitLocalRead);

    let mut st_b = MachineState::init(&base, 0, &[], &cfg).expect("init b");
    run_v2(&mut st_b, &base, &cfg, &[lv(1), lv(2), lv(3), asn(2, cu(U16, 0x5678)), asn(3, mv(2))]);
    let b1 = st_b.force_allocation(&base, 1, &cfg).expect("alloc b1");
    st_b.force_allocation(&base, 2, &cfg).expect("alloc b2");
    byte_ub(&st_b, b1, 0, Ub::UninitMemoryRead);

    run_v2(&mut st_a, &base, &cfg, &[dd(1)]);
    run_v2(&mut st_b, &base, &cfg, &[dd(1)]);
    byte_ub(&st_a, p2, 0, Ub::MoveDeinitLocalRead);
    st_b.step_count = st_a.step_count;
    assert_eq!(st_a, st_b, "StorageDead(1) must clear only alloc 1");

    // deinit_indirect_tracked on OverflowPair(I32): 0..5 tracked, 5 Uninit.
    let pair_ty = Ty::OverflowPair(IntTy { width: Iw::I32, signed: false });
    let pair_p = prog(2, vec![b2(&[U8, pair_ty.clone(), pair_ty.clone()], vec![])]);
    let mut st_p = MachineState::init(&pair_p, 0, &[], &cfg).expect("init pair");
    let mk_pair =
        rv(1, Rv::Binary { op: BinOp::AddWithOverflow, left: cu(U32, 10), right: cu(U32, 20) });
    run_v2(&mut st_p, &pair_p, &cfg, &[lv(1), lv(2), mk_pair]);
    let pp = st_p.force_allocation(&pair_p, 1, &cfg).expect("alloc pair");
    run_v2(&mut st_p, &pair_p, &cfg, &[asn(2, mv(1))]);
    byte_ub(&st_p, pp, 0, Ub::MoveDeinitLocalRead);
    byte_ub(&st_p, pp, 4, Ub::MoveDeinitLocalRead);
    byte_ub(&st_p, pp, 5, Ub::UninitMemoryRead);
    let d_cp =
        chk_s(step_v2(&st_p, &[U8, pair_ty.clone(), pair_ty], asn(2, cp(1))), Fk::Undefined, "cp");
    assert_eq!(d_cp.ub_class, Some(Ub::MoveDeinitLocalRead));

    let mk_ref = rv(2, Rv::Ref { mutability: Mut::Shared, place: pl(1, vec![]) });
    let mk_fa = rv(3, Rv::FakeAddressOf { place: pl(2, vec![Pe::Deref]) });
    let ru8 = Ty::Ref { mutability: Mut::Shared, pointee: Box::new(U8) };
    let fd = eval_s(
        &[U8, U8, ru8, ptr(Mut::Shared, U8)],
        vec![lv(1), lv(2), lv(3), asn(1, cu(U8, 5)), mk_ref, dd(1), mk_fa],
    );
    // FakeAddressOf intentionally strips ref ub_class to None (conservative).
    assert_eq!(chk_f(&fd, Fk::Undefined, "dangling FakeAddr").ub_class, None);

    let ety = |id, w, s, tag, d| EnumTy {
        id,
        discr_width: w,
        discr_signed: s,
        tag_repr: tag,
        discriminants: d,
    };
    let zst = ety(7, Iw::Isize, true, EnumTagRepr::ZeroSized, vec![42]);
    let ez = Ty::Enum(zst.clone());
    let zr = eval_s(&[ez.clone(), ez], vec![lv(1), asn(0, cp(1))]);
    assert_eq!(zr, ret_val(Val::EnumVal { ty: zst, variant: 0 }));

    let sc = ety(8, Iw::I8, false, EnumTagRepr::Scalar(U8_I), vec![1, 2]);
    let es = Ty::Enum(sc);
    chk_f(&eval_s(&[es.clone(), es], vec![lv(1), asn(0, cp(1))]), Fk::Undefined, "non-ZST");
}

#[test]
fn memory_bounds_alignment_init_slice_and_uint_codecs() {
    let bytes = vec![AllocByte::Uninit; 8];
    let alloc = Allocation { alloc_id: 1, align_log2: 2, mutability: Mut::Mut, bytes, live: true };
    let (ib, ia) = (MemoryState::is_in_bounds, MemoryState::is_aligned);
    assert!(!ib(&alloc, u64::MAX - 2, 4) && ib(&alloc, 4, 4) && !ib(&alloc, 4, 5));
    assert!(ib(&alloc, 8, 0) && !ib(&alloc, 9, 0));
    assert!(!ia(&alloc, 0, 3) && ia(&alloc, 4, 2) && !ia(&alloc, 6, 2) && ia(&alloc, 6, 1));

    let (ba, bb) =
        (AllocByte::Init { byte: 1, prov: None }, AllocByte::Init { byte: 2, prov: Some(7) });
    assert!(is_slice_all_init(&[]) && is_slice_all_init(&[ba, bb]));
    assert!(!is_slice_all_init(&[ba, AllocByte::Uninit]));

    let (e, d) = (encode_uint, decode_uint);
    assert_eq!((e(Te::Little, 0, 0xff), e(Te::Big, 0, 0xff)), (vec![], vec![]));
    assert_eq!((d(Te::Little, &[]), d(Te::Big, &[])), (0, 0));

    let (le3, be3) = (e(Te::Little, 3, 0x12_3456), e(Te::Big, 3, 0x12_3456));
    assert_eq!((&le3[..], &be3[..]), (&[0x56, 0x34, 0x12][..], &[0x12, 0x34, 0x56][..]));
    assert_eq!((d(Te::Little, &le3), d(Te::Big, &be3)), (0x12_3456, 0x12_3456));

    let v16 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210_u128;
    let (le16, be16) = (e(Te::Little, 16, v16), e(Te::Big, 16, v16));
    assert_ne!(le16, be16);
    assert_eq!((d(Te::Little, &le16), d(Te::Big, &be16)), (v16, v16));

    let (le8, be8) =
        (e(Te::Little, 8, 0x0102_0304_0506_0708), e(Te::Big, 8, 0x0102_0304_0506_0708));
    assert_eq!((le8[0], be8[0]), (0x08, 0x01));
    assert_eq!(
        (d(Te::Little, &le8), d(Te::Big, &be8)),
        (0x0102_0304_0506_0708, 0x0102_0304_0506_0708)
    );
}
