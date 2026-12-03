// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Profile v2 `read_place_v2` projection and deref
//! edges, `Ref`/`AddressOf`/`FakeAddressOf` guards, `Use`/`UseRetag`,
//! `BinOp::Offset`, and `UnOp::PtrMetadata`.

#![forbid(unsafe_code)]

use std::{collections::BTreeSet, slice};

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, EvalConfig, FaultDetail, FaultKind,
    IntTy, IntWidth, LocalSlot, MachineState, Mutability, Operand, Outcome, PanicStrategy, Place,
    Program, ProjectionElem, PtrVal, Rvalue, Scope, Statement, StepOutcome, TargetEndian,
    Terminator, Ty, UbClass, UnOp, Val, eval_body_with_caller_mem,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const SHARED: Mutability = Mutability::Shared;
const MUT: Mutability = Mutability::Mut;
const UB_UNINIT_LOC: Option<UbClass> = Some(UbClass::UninitLocalRead);
const UB_UNINIT_MEM: Option<UbClass> = Some(UbClass::UninitMemoryRead);
const UB_MOVED: Option<UbClass> = Some(UbClass::MoveDeinitLocalRead);
const UB_DEAD: Option<UbClass> = Some(UbClass::DeadLocalAccess);
const UB_ZST_NULL: Option<UbClass> = Some(UbClass::ZstNullRawPtrDeref);
const UB_NO_PROV: Option<UbClass> = Some(UbClass::NullOrNoProvPtrAccess);

fn ptr_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::RawPtr { mutability, pointee: Box::new(pointee) }
}
fn ref_ty(mutability: Mutability, pointee: Ty) -> Ty {
    Ty::Ref { mutability, pointee: Box::new(pointee) }
}
fn pair(first: &Ty, second: &Ty) -> Vec<Ty> {
    vec![first.clone(), second.clone()]
}
fn ptr_val(alloc_id: Option<u64>, offset_bytes: u64) -> Val {
    Val::Ptr(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}
fn slice_val(alloc_id: Option<u64>, len: u64) -> Val {
    Val::slice_ptr(PtrVal { alloc_id, offset_bytes: 0, width: IntWidth::Isize }, len)
}
fn field(field_idx: u32, ty: Ty) -> ProjectionElem {
    ProjectionElem::Field { field_idx, ty }
}
fn copy_proj(local: u32, projection: Vec<ProjectionElem>) -> Operand {
    Operand::Copy { local, projection }
}
fn move_proj(local: u32, projection: Vec<ProjectionElem>) -> Operand {
    Operand::Move { local, projection }
}
fn assign0(value: Rvalue) -> Statement {
    Statement::Assign { local: 0, projection: Vec::new(), value }
}
fn use_op(operand: Operand) -> Rvalue {
    Rvalue::Use { operand, with_retag: false }
}
fn body_of(arg_count: usize, local_tys: Vec<Ty>, statements: Vec<Statement>) -> Body {
    let block = Block { statements, terminator: Terminator::Ret, cleanup: false };
    Body { arg_count, is_unsafe: false, local_tys, blocks: vec![block], identity: "entry".into() }
}
fn prog_v2(body: Body) -> Program {
    let mut roots = BTreeSet::new();
    roots.insert("entry".into());
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies: vec![body],
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 2,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
    }
}
fn assert_detail(detail: &FaultDetail, kind: FaultKind, ub: Option<UbClass>, substr: &str) {
    assert_eq!(detail.kind, kind, "kind mismatch for `{substr}` in {detail:?}");
    assert_eq!(detail.ub_class, ub, "ub_class mismatch for `{substr}` in {detail:?}");
    assert!(detail.reason.contains(substr), "expected `{substr}` in `{}`", detail.reason);
}
fn run_v2(body: Body, args: &[Val], mem: &CallerMemory) -> Outcome {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    eval_body_with_caller_mem(&prog_v2(body), 0, args, mem.clone(), 128, &cfg).outcome
}
fn expect_err(out: Outcome, kind: FaultKind, ub: Option<UbClass>, substr: &str) {
    match out {
        Outcome::Fault(detail) => assert_detail(&detail, kind, ub, substr),
        other => panic!("expected fault for `{substr}`, got {other:?}"),
    }
}
fn unsup_rv(tys: Vec<Ty>, args: &[Val], mem: &CallerMemory, rv: Rvalue, sub: &str) {
    let body = body_of(args.len(), tys, vec![assign0(rv)]);
    expect_err(run_v2(body, args, mem), FaultKind::Unsupported, None, sub);
}
fn ub_rv(
    tys: Vec<Ty>,
    args: &[Val],
    mem: &CallerMemory,
    rv: Rvalue,
    ub: Option<UbClass>,
    sub: &str,
) {
    let body = body_of(args.len(), tys, vec![assign0(rv)]);
    expect_err(run_v2(body, args, mem), FaultKind::Undefined, ub, sub);
}
fn live_ub(tys: Vec<Ty>, rv: Rvalue, ub: Option<UbClass>, sub: &str) {
    let body = body_of(0, tys, vec![Statement::StorageLive { local: 1 }, assign0(rv)]);
    expect_err(run_v2(body, &[], &CallerMemory::default()), FaultKind::Undefined, ub, sub);
}
fn dead_ub(tys: Vec<Ty>, arg: &Val, mem: &CallerMemory, rv: Rvalue, sub: &str) {
    let body = body_of(1, tys, vec![Statement::StorageDead { local: 1 }, assign0(rv)]);
    expect_err(run_v2(body, slice::from_ref(arg), mem), FaultKind::Undefined, UB_DEAD, sub);
}
fn step_e(seed: &Body, fl: (bool, bool), step_body: Body, ub: Option<UbClass>, sub: &str) {
    step_fault(seed, &[], &CallerMemory::default(), fl, step_body, ub, sub);
}
fn step_fault(
    seed: &Body,
    args: &[Val],
    mem: &CallerMemory,
    fl: (bool, bool),
    step_body: Body,
    ub: Option<UbClass>,
    sub: &str,
) {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let sp = prog_v2(seed.clone());
    let mut st = MachineState::init_with_caller_mem(&sp, 0, args, mem.clone(), &cfg).unwrap();
    if fl.0 {
        st.force_allocation(&sp, 1, &cfg).unwrap();
    }
    if fl.1 {
        st.frames[0].locals[1] = LocalSlot::PartialTuple { fields: vec![None, Some(Val::u8(5))] };
    }
    let kind = if ub.is_some() { FaultKind::Undefined } else { FaultKind::Unsupported };
    let StepOutcome::Fault(d) = st.step(&prog_v2(step_body), &cfg) else { panic!("{sub}") };
    assert_detail(&d, kind, ub, sub);
}
fn ro_mem_u8(byte: u8) -> CallerMemory {
    let bytes = vec![AllocByte::Init { byte, prov: None }];
    let alloc = Allocation { alloc_id: 1, align_log2: 0, mutability: SHARED, bytes, live: true };
    CallerMemory { allocations: vec![alloc] }
}

#[test]
fn read_place_v2_deref_tuple_and_downcast_edges() {
    let empty = CallerMemory::default();
    let cu8_p = ptr_ty(SHARED, U8_TY);
    let cu_p = ptr_ty(SHARED, Ty::Unit);
    let pair_ty = Ty::Tuple { fields: pair(&U8_TY, &U8_TY) };
    let pair_val = Val::Tuple(vec![Val::u8(3), Val::u8(4)]);
    let opt_u8 = Ty::Option { elem: Box::new(U8_TY) };
    let arr_ty = Ty::Array { elem: Box::new(U8_TY), len: 1 };
    let seed_u8 = body_of(1, pair(&U8_TY, &U8_TY), Vec::new());
    let one = [Val::u8(1)];

    let bad_frag = body_of(0, pair(&arr_ty, &arr_ty), vec![assign0(use_op(copy_proj(1, vec![])))]);
    step_fault(&seed_u8, &one, &empty, (false, false), bad_frag, None, "outside Profile v2");

    let mv0 = Statement::Assign {
        local: 2,
        projection: vec![],
        value: use_op(move_proj(1, vec![field(0, U8_TY)])),
    };
    let ok_s = vec![mv0.clone(), assign0(use_op(copy_proj(1, vec![field(1, U8_TY)])))];
    let ok_p = body_of(1, vec![U8_TY, pair_ty.clone(), U8_TY], ok_s);
    assert!(matches!(run_v2(ok_p, slice::from_ref(&pair_val), &empty), Outcome::Returned(_)));
    let whole_s = vec![mv0.clone(), assign0(use_op(copy_proj(1, vec![])))];
    let whole_p = body_of(1, vec![pair_ty.clone(), pair_ty.clone(), U8_TY], whole_s);
    let whole_o = run_v2(whole_p, slice::from_ref(&pair_val), &empty);
    expect_err(whole_o, FaultKind::Undefined, UB_MOVED, "as a whole");

    let cp_d = use_op(copy_proj(1, vec![ProjectionElem::Deref]));
    let u_one = |tys, arg: Val, rv, sub| unsup_rv(tys, &[arg], &empty, rv, sub);
    let ub_one = |tys, arg: Val, rv, ub, sub| ub_rv(tys, &[arg], &empty, rv, ub, sub);
    u_one(pair(&U8_TY, &U8_TY), Val::u8(1), cp_d.clone(), "requires reference or raw");

    let deref_b = body_of(0, pair(&U8_TY, &cu8_p), vec![assign0(cp_d.clone())]);
    let seed_p = body_of(0, pair(&U8_TY, &cu8_p), Vec::new());
    let no_lay =
        body_of(0, pair(&pair_ty, &ptr_ty(SHARED, pair_ty.clone())), vec![assign0(cp_d.clone())]);
    step_e(&seed_p, (false, false), no_lay, None, "no Profile v2 layout");
    step_e(&seed_p, (false, true), deref_b.clone(), UB_MOVED, "partially moved slot");
    step_e(&seed_p, (true, false), deref_b.clone(), UB_UNINIT_MEM, "uninitialized pointer");
    live_ub(pair(&U8_TY, &cu8_p), cp_d.clone(), UB_UNINIT_LOC, "uninitialized pointer");
    step_fault(&seed_u8, &one, &empty, (false, false), deref_b, None, "does not hold thin");

    let np = ptr_val(None, 0);
    ub_one(pair(&Ty::Unit, &cu_p), np.clone(), cp_d.clone(), UB_ZST_NULL, "null pointer");
    ub_one(pair(&U8_TY, &cu8_p), np, cp_d.clone(), UB_NO_PROV, "dereferencing null pointer");
    ub_one(pair(&U8_TY, &cu8_p), ptr_val(None, 4), cp_d, UB_NO_PROV, "non-zero-sized deref");

    let chain_rv = use_op(copy_proj(1, vec![ProjectionElem::Deref, field(0, U8_TY)]));
    let r_ro = pair(&U8_TY, &ref_ty(SHARED, U8_TY));
    unsup_rv(r_ro, &[ptr_val(Some(1), 0)], &ro_mem_u8(9), chain_rv, "chained projection");
    let nest_rv = use_op(move_proj(1, vec![field(0, pair_ty.clone()), field(0, U8_TY)]));
    let nest_t = Ty::Tuple { fields: vec![pair_ty.clone()] };
    u_one(pair(&U8_TY, &nest_t), Val::Tuple(vec![pair_val.clone()]), nest_rv, "nested field move");

    let mv_f0 = use_op(move_proj(1, vec![field(0, U8_TY)]));
    live_ub(pair(&U8_TY, &pair_ty), mv_f0.clone(), UB_UNINIT_LOC, "field move from uninit");
    u_one(pair(&U8_TY, &U8_TY), Val::u8(1), mv_f0.clone(), "requires immediate or partially");
    let mv_oob = use_op(move_proj(1, vec![field(3, U8_TY)]));
    u_one(pair(&U8_TY, &pair_ty), pair_val.clone(), mv_oob, "index out of bounds");
    let mv2 = body_of(1, vec![U8_TY, pair_ty.clone(), U8_TY], vec![mv0, assign0(mv_f0)]);
    let mv2_out = run_v2(mv2, slice::from_ref(&pair_val), &empty);
    expect_err(mv2_out, FaultKind::Undefined, UB_MOVED, "already-moved tuple field");
    let mv_bad = use_op(move_proj(1, vec![field(0, U16_TY)]));
    u_one(pair(&U16_TY, &pair_ty), pair_val, mv_bad, "move type mismatch");

    let cp_f0 = use_op(copy_proj(1, vec![field(0, U8_TY)]));
    live_ub(pair(&U8_TY, &pair_ty), cp_f0.clone(), UB_UNINIT_LOC, "field copy from uninit");
    let ovf_ty = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    let seed_ovf = body_of(0, pair(&U8_TY, &ovf_ty), Vec::new());
    let cp_ovf = body_of(0, pair(&U8_TY, &ovf_ty), vec![assign0(cp_f0.clone())]);
    step_e(&seed_ovf, (true, false), cp_ovf, UB_UNINIT_MEM, "field copy from uninitialized");
    let seed_pair = body_of(0, pair(&U8_TY, &pair_ty), Vec::new());
    let cp_pair = body_of(0, pair(&U8_TY, &pair_ty), vec![assign0(cp_f0)]);

    let nest_cp = use_op(copy_proj(1, vec![field(0, U8_TY), field(0, U8_TY)]));
    let oob_cp = use_op(copy_proj(1, vec![field(3, U8_TY)]));
    let bad_cp = use_op(copy_proj(1, vec![field(1, U16_TY)]));
    let sf_pair = |b, ub, sub| step_e(&seed_pair, (false, true), b, ub, sub);
    sf_pair(body_of(0, pair(&U8_TY, &pair_ty), vec![assign0(nest_cp)]), None, "nested field copy");
    sf_pair(body_of(0, pair(&U8_TY, &pair_ty), vec![assign0(oob_cp)]), None, "index out of bounds");
    sf_pair(cp_pair, UB_MOVED, "copying already-moved");
    sf_pair(body_of(0, pair(&U16_TY, &pair_ty), vec![assign0(bad_cp)]), None, "copy type mismatch");

    let dc_prj = vec![ProjectionElem::Downcast { variant_idx: 1 }, field(0, U8_TY)];
    let s5 = Val::OptionVal(Some(Box::new(Val::u8(5))));
    u_one(pair(&U8_TY, &opt_u8), s5, use_op(move_proj(1, dc_prj.clone())), "Move through Downcast");
    let dc_cp = use_op(copy_proj(1, dc_prj));
    live_ub(pair(&U8_TY, &opt_u8), dc_cp.clone(), UB_UNINIT_LOC, "Downcast copy from uninit");
    let seed_opt = body_of(0, pair(&U8_TY, &opt_u8), Vec::new());
    let dc_b = body_of(0, pair(&U8_TY, &opt_u8), vec![assign0(dc_cp)]);
    step_e(&seed_opt, (false, true), dc_b, None, "requires an immediate");
}

#[test]
fn eval_ref_and_address_of_rvalue_v2_edges() {
    let empty = CallerMemory::default();
    let ro = ro_mem_u8(5);
    let p1 = ptr_val(Some(1), 0);
    let null_p = ptr_val(None, 0);
    let r_u8 = ref_ty(SHARED, U8_TY);
    let rm_u8 = ref_ty(MUT, U8_TY);
    let r_u16 = ref_ty(SHARED, U16_TY);
    let p_u8 = ptr_ty(SHARED, U8_TY);
    let pm_u8 = ptr_ty(MUT, U8_TY);
    let p_u16 = ptr_ty(SHARED, U16_TY);
    let deref = vec![ProjectionElem::Deref];
    let bad_p = vec![field(0, U8_TY)];
    let ref_rv =
        |m, loc, prj| Rvalue::Ref { mutability: m, place: Place { local: loc, projection: prj } };
    let addr_rv = |m, loc, prj| Rvalue::AddressOf {
        mutability: m,
        place: Place { local: loc, projection: prj },
    };
    let ref_d = ref_rv(SHARED, 1, deref.clone());
    let addr_d = addr_rv(SHARED, 1, deref.clone());
    let one = [Val::u8(1)];

    let u_ro = |tys, rv, sub| unsup_rv(tys, slice::from_ref(&p1), &ro, rv, sub);
    let u_np = |tys, rv, sub| unsup_rv(tys, slice::from_ref(&null_p), &empty, rv, sub);
    let u_one = |tys, rv, sub| unsup_rv(tys, &one, &empty, rv, sub);

    u_one(pair(&r_u16, &U8_TY), ref_rv(SHARED, 1, vec![]), "Ref destination type");
    u_one(pair(&r_u8, &U8_TY), ref_rv(SHARED, 9, deref.clone()), "reborrow local out");
    dead_ub(pair(&r_u8, &r_u8), &p1, &ro, ref_d.clone(), "reborrowing dead reference");
    u_one(pair(&r_u8, &U8_TY), ref_d.clone(), "only supports reborrowing");
    let mut_reb = ref_rv(MUT, 1, deref.clone());
    ub_rv(pair(&rm_u8, &r_u8), slice::from_ref(&p1), &ro, mut_reb, None, "mutable reborrow");
    u_ro(pair(&r_u16, &r_u8), ref_d.clone(), "reborrow destination");
    u_ro(pair(&r_u8, &r_u8), ref_rv(SHARED, 1, bad_p.clone()), "unsupported Ref place");
    live_ub(pair(&r_u8, &r_u8), ref_d.clone(), UB_UNINIT_LOC, "reborrowing uninit");

    let seed_ref = body_of(0, pair(&r_u8, &r_u8), Vec::new());
    let step_reb = body_of(0, pair(&r_u8, &r_u8), vec![assign0(ref_d)]);
    step_e(&seed_ref, (true, false), step_reb.clone(), UB_UNINIT_MEM, "reborrowing uninit");
    step_e(&seed_ref, (false, true), step_reb, UB_MOVED, "reborrowing partially moved");

    u_one(pair(&p_u16, &U8_TY), addr_rv(SHARED, 1, vec![]), "disagrees with borrowed");
    u_one(pair(&p_u8, &U8_TY), addr_rv(SHARED, 9, deref.clone()), "AddressOf local out");
    dead_ub(pair(&p_u8, &p_u8), &null_p, &empty, addr_d.clone(), "AddressOf on dead raw pointer");
    u_one(pair(&p_u8, &U8_TY), addr_d.clone(), "only supports raw pointer");
    let mut_raw = addr_rv(MUT, 1, deref);
    ub_rv(pair(&pm_u8, &p_u8), slice::from_ref(&null_p), &empty, mut_raw, None, "mutable raw");
    u_np(pair(&p_u16, &p_u8), addr_d.clone(), "disagrees with raw pointer");
    u_np(pair(&p_u8, &p_u8), addr_rv(SHARED, 1, bad_p), "unsupported AddressOf");
    live_ub(pair(&p_u8, &p_u8), addr_d.clone(), UB_UNINIT_LOC, "AddressOf on uninitialized");

    let seed_ptr = body_of(0, pair(&p_u8, &p_u8), Vec::new());
    let step_addr = body_of(0, pair(&p_u8, &p_u8), vec![assign0(addr_d)]);
    step_e(&seed_ptr, (true, false), step_addr.clone(), UB_UNINIT_MEM, "AddressOf on uninit");
    step_e(&seed_ptr, (false, true), step_addr, UB_MOVED, "partially moved");
}

#[test]
fn eval_fake_address_of_rvalue_v2_edges() {
    let ro = ro_mem_u8(5);
    let r_u8 = ref_ty(SHARED, U8_TY);
    let p_u8 = ptr_ty(SHARED, U8_TY);
    let p_u16 = ptr_ty(SHARED, U16_TY);
    let deref = vec![ProjectionElem::Deref];
    let fake =
        |loc, prj| assign0(Rvalue::FakeAddressOf { place: Place { local: loc, projection: prj } });
    let seed_p = body_of(0, pair(&p_u8, &p_u8), Vec::new());
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);

    let dead_seed = body_of(0, pair(&p_u8, &p_u8), vec![Statement::StorageDead { local: 1 }]);
    let mut state = MachineState::init(&prog_v2(dead_seed.clone()), 0, &[], &cfg).unwrap();
    assert!(matches!(state.step(&prog_v2(dead_seed), &cfg), StepOutcome::Stepped { .. }));
    let dead_b = body_of(0, pair(&p_u8, &p_u8), vec![Statement::Nop, fake(1, deref.clone())]);
    let StepOutcome::Fault(d) = state.step(&prog_v2(dead_b), &cfg) else { panic!("dead fault") };
    assert_detail(&d, FaultKind::Undefined, UB_DEAD, "FakeAddressOf on dead");

    let sf_u = |tys, s, sub| step_e(&seed_p, (false, false), body_of(0, tys, vec![s]), None, sub);
    let sf_ub = |fl, s, ub, sub| {
        step_e(&seed_p, fl, body_of(0, pair(&p_u8, &p_u8), vec![s]), ub, sub);
    };
    sf_u(pair(&p_u8, &p_u8), fake(9, deref.clone()), "FakeAddressOf local out");
    sf_ub((false, true), fake(1, deref.clone()), UB_MOVED, "FakeAddressOf on partially");
    sf_ub((true, false), fake(1, deref.clone()), UB_UNINIT_MEM, "FakeAddressOf on uninit");
    sf_u(pair(&p_u16, &p_u8), fake(1, deref.clone()), "disagrees with raw pointer");
    sf_u(pair(&p_u8, &U8_TY), fake(1, deref.clone()), "requires reference or raw pointer");
    sf_u(pair(&p_u8, &p_u8), fake(1, vec![]), "unsupported FakeAddressOf");

    let seed_r = body_of(1, pair(&U8_TY, &r_u8), Vec::new());
    let ref_bad = body_of(0, pair(&p_u16, &r_u8), vec![fake(1, deref)]);
    let ref_msg = "disagrees with reference pointee";
    step_fault(&seed_r, &[ptr_val(Some(1), 0)], &ro, (false, false), ref_bad, None, ref_msg);
}

#[test]
fn use_retag_offset_and_ptr_metadata_edges() {
    let empty = CallerMemory::default();
    let ro = ro_mem_u8(5);
    let r_u8 = ref_ty(SHARED, U8_TY);
    let p_u8 = ptr_ty(SHARED, U8_TY);
    let p_sl = ptr_ty(SHARED, Ty::Slice { elem: Box::new(U8_TY) });
    let r_sl = ref_ty(SHARED, Ty::Slice { elem: Box::new(U8_TY) });
    let p1 = ptr_val(Some(1), 0);
    let s1 = slice_val(Some(1), 1);
    let null_p = ptr_val(None, 0);
    let cp1 = copy_proj(1, Vec::new());
    let one = [Val::u8(1)];

    let rtg = Rvalue::Use { operand: cp1.clone(), with_retag: true };
    unsup_rv(pair(&r_u8, &r_u8), slice::from_ref(&p1), &ro, rtg, "requires UseRetag");
    unsup_rv(pair(&U16_TY, &U8_TY), &one, &empty, use_op(cp1.clone()), "Use operand type");
    live_ub(pair(&U8_TY, &U8_TY), use_op(cp1.clone()), UB_UNINIT_LOC, "Use reading uninit");
    let rt_op = Rvalue::UseRetag { operand: cp1.clone() };
    unsup_rv(pair(&U16_TY, &U8_TY), &one, &empty, rt_op.clone(), "UseRetag operand type");
    live_ub(pair(&U8_TY, &U8_TY), rt_op, UB_UNINIT_LOC, "UseRetag reading uninit");

    let off = Rvalue::Binary { op: BinOp::Offset, left: cp1.clone(), right: copy_proj(2, vec![]) };
    let z_i = Val::isize_val(0);
    let o_u = |d, s, a0: Val, m, sub| {
        unsup_rv(vec![d, s, ISIZE_TY], &[a0, z_i.clone()], m, off.clone(), sub);
    };
    let ptr3 = vec![p_u8.clone(), p_u8.clone(), ISIZE_TY];
    live_ub(ptr3.clone(), off.clone(), UB_UNINIT_LOC, "Offset reading uninitialized pointer");
    o_u(p_sl.clone(), p_sl.clone(), slice_val(None, 0), &empty, "thin raw pointer");
    o_u(r_u8.clone(), r_u8.clone(), p1.clone(), &ro, "raw pointer operand type");
    o_u(ptr_ty(SHARED, U16_TY), p_u8.clone(), null_p.clone(), &empty, "sized pointee and");
    let ui_stmts = vec![Statement::StorageLive { local: 2 }, assign0(off)];
    let ui_cnt = body_of(1, ptr3, ui_stmts);
    expect_err(run_v2(ui_cnt, &[null_p], &empty), FaultKind::Undefined, UB_UNINIT_LOC, "count");

    let meta = Rvalue::Unary { op: UnOp::PtrMetadata, operand: cp1 };
    let pm_u = |d, s, a: &Val, m, sub| {
        unsup_rv(pair(&d, &s), slice::from_ref(a), m, meta.clone(), sub);
    };
    live_ub(pair(&USIZE_TY, &p_u8), meta.clone(), UB_UNINIT_LOC, "PtrMetadata reading uninit");
    pm_u(U8_TY, r_sl, &s1, &ro, "slice PtrMetadata");
    pm_u(U8_TY, p_sl, &slice_val(None, 0), &empty, "slice PtrMetadata");
    pm_u(U8_TY, ref_ty(SHARED, Ty::Str), &s1, &ro, "str PtrMetadata");
    pm_u(U8_TY, r_u8, &p1, &ro, "thin PtrMetadata");
    pm_u(U8_TY, p_u8, &ptr_val(None, 0), &empty, "thin PtrMetadata");
    let b_mstr = body_of(0, pair(&USIZE_TY, &ref_ty(MUT, Ty::Str)), vec![assign0(meta.clone())]);
    let s_mstr = body_of(0, pair(&USIZE_TY, &U8_TY), Vec::new());
    step_e(&s_mstr, (false, false), b_mstr, None, "outside Profile v2 fragment");
    unsup_rv(pair(&USIZE_TY, &U8_TY), &one, &empty, meta, "unsupported PtrMetadata operand");
}
