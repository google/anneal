// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration edge tests for `memory.rs` (`str_slice_utf8_in_mem`,
//! `slice_from_raw_parts_check`, `read_ptr_prov`, span disjointness,
//! rodata/stack escapes) and static program/body admission validation.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, CastKind, EnumTagRepr, EnumTy,
    EvalConfig, FaultDetail, FaultKind, ISIZE_MAX_BYTES, IntTy, IntWidth, LayoutData, MemoryState,
    Mutability, Operand, PanicStrategy, Place, Program, ProjectionElem, PtrVal, RefAccessSpan,
    Rvalue, Scope, Statement, TargetEndian, Terminator, Ty, UbClass, UnOp, UnwindAction, Val,
    has_escaping_rodata_ptr, read_ptr_prov, ref_access_spans, ref_access_spans_list,
    refs_stay_in_caller_mem, slice_from_raw_parts_check, spans_pairwise_disjoint,
    str_slice_utf8_in_mem, validate_body_entry, validate_body_in_program,
};

const U8_T: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_T: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U32_T: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const ISZ_T: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
const SH: Mutability = Mutability::Shared;
const MU: Mutability = Mutability::Mut;

fn pv(alloc_id: Option<u64>, offset_bytes: u64) -> PtrVal {
    PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }
}
fn init_alloc(bytes: &[u8]) -> Vec<AllocByte> {
    bytes.iter().map(|&byte| AllocByte::Init { byte, prov: None }).collect()
}
fn prov_byte(byte: u8, prov: Option<u64>) -> AllocByte {
    AllocByte::Init { byte, prov }
}
fn ref_ty(m: Mutability, pt: Ty) -> Ty {
    Ty::Ref { mutability: m, pointee: Box::new(pt) }
}
fn ptr_ty(m: Mutability, pt: Ty) -> Ty {
    Ty::RawPtr { mutability: m, pointee: Box::new(pt) }
}
fn slice_ty(elem: Ty) -> Ty {
    Ty::Slice { elem: Box::new(elem) }
}
fn opt_ty(elem: Ty) -> Ty {
    Ty::Option { elem: Box::new(elem) }
}
fn copy_op(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}
fn move_op(local: u32) -> Operand {
    Operand::Move { local, projection: Vec::new() }
}
fn assign0(value: Rvalue) -> Statement {
    Statement::Assign { local: 0, projection: Vec::new(), value }
}
fn simple_body(ac: usize, lt: Vec<Ty>, st: Vec<Statement>, term: Terminator) -> Body {
    let blk = Block { statements: st, terminator: term, cleanup: false };
    Body { arg_count: ac, is_unsafe: false, local_tys: lt, blocks: vec![blk], identity: "f".into() }
}
fn v1_prog(bodies: Vec<Body>) -> Program {
    let roots = BTreeSet::from(["f".into()]);
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        mir_profile_version: 1,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
    }
}
#[track_caller]
fn check_ub_detail(res: Result<Val, FaultDetail>, cls: UbClass, needle: &str) {
    let err = res.expect_err("expected Undefined fault");
    assert_eq!((err.kind, err.ub_class), (FaultKind::Undefined, Some(cls)), "{err:?}");
    assert!(err.reason.contains(needle), "expected {needle:?} in {:?}", err.reason);
}
#[track_caller]
fn check_unsup(res: Result<(), FaultDetail>, needle: &str) {
    let err = res.expect_err("expected Unsupported fault");
    assert_eq!(err.kind, FaultKind::Unsupported, "{err:?}");
    assert!(err.reason.contains(needle), "expected {needle:?} in {:?}", err.reason);
}

#[test]
fn memory_str_utf8_and_slice_from_raw_parts_edges() {
    let mut b_mixed = init_alloc(&[0x61, 0xC3, 0xA9, 0xFF]);
    b_mixed.push(AllocByte::Uninit);
    let cm = CallerMemory {
        allocations: vec![
            Allocation { alloc_id: 1, align_log2: 0, mutability: SH, bytes: b_mixed, live: true },
            Allocation {
                alloc_id: 2,
                align_log2: 2,
                mutability: SH,
                bytes: init_alloc(&[1; 8]),
                live: true,
            },
            Allocation {
                alloc_id: 3,
                align_log2: 1,
                mutability: MU,
                bytes: vec![AllocByte::Uninit; 4],
                live: false,
            },
        ],
    };
    let mem = MemoryState::entry_memory_with_caller(&cm).unwrap();

    // `str_slice_utf8_in_mem`: len==0 ok on null/dead; non-empty checks UTF-8.
    assert!(str_slice_utf8_in_mem(&mem, pv(None, 0), 0));
    assert!(str_slice_utf8_in_mem(&mem, pv(Some(99), 99), 0));
    assert!(!str_slice_utf8_in_mem(&mem, pv(None, 4), 1));
    assert!(!str_slice_utf8_in_mem(&mem, pv(Some(99), 0), 1));
    assert!(!str_slice_utf8_in_mem(&mem, pv(Some(1), u64::MAX), 2));
    assert!(!str_slice_utf8_in_mem(&mem, pv(Some(1), 4), 3));
    assert!(!str_slice_utf8_in_mem(&mem, pv(Some(1), 4), 1));
    assert!(!str_slice_utf8_in_mem(&mem, pv(Some(1), 2), 2));
    assert!(str_slice_utf8_in_mem(&mem, pv(Some(1), 0), 3));

    // `slice_from_raw_parts_check`: length, null/prov, ZST vs non-ZST, align.
    let (inv, zst) = (UbClass::InvalidReferenceProduced, UbClass::ZstProvenanceDeadOrOob);
    let sl_chk =
        |m, es, ea, aid, off, len| slice_from_raw_parts_check(&mem, m, es, ea, pv(aid, off), len);
    let sl_ub = |m, es, ea, aid, off, len, cls, msg| {
        check_ub_detail(sl_chk(m, es, ea, aid, off, len), cls, msg)
    };
    assert_eq!(sl_chk(false, 4, 2, None, 4, 0).unwrap(), Val::slice_ptr(pv(None, 4), 0));
    assert_eq!(sl_chk(true, 4, 2, Some(2), 0, 0).unwrap(), Val::slice_ptr(pv(Some(2), 0), 0));
    sl_ub(false, 4, 2, Some(2), 0, ISIZE_MAX_BYTES / 4, inv, "isize::MAX");
    sl_ub(false, 4, 2, None, 0, 0, inv, "provenance-free");
    sl_ub(false, 4, 2, None, 4, 1, inv, "provenance-free");
    sl_ub(false, 4, 2, None, 2, 0, inv, "misaligned");
    sl_ub(false, 4, 2, Some(99), 0, 0, zst, "unknown");
    sl_ub(false, 4, 2, Some(99), 0, 1, inv, "unknown");
    sl_ub(false, 4, 2, Some(3), 0, 0, zst, "dangling");
    sl_ub(false, 4, 2, Some(2), 8, 1, inv, "out of bounds");
    sl_ub(false, 4, 3, Some(2), 0, 1, UbClass::SymbolicAllocAlignment, "misaligned");
    sl_ub(false, 4, 2, Some(2), 2, 1, inv, "misaligned");
    sl_ub(true, 4, 2, Some(2), 0, 1, inv, "immutable");

    let mut mem_u = mem;
    let uid = mem_u.try_allocate_stack(LayoutData { size: 4, align_log2: 2 }).unwrap().alloc_id;
    let o_uninit = slice_from_raw_parts_check(&mem_u, true, 2, 1, pv(Some(uid), 0), 1);
    check_ub_detail(o_uninit, UbClass::RefPointeeUninitOrInvalid, "uninitialized");
}

#[test]
fn memory_prov_spans_and_escape_edges() {
    // `read_ptr_prov`: empty/uninit -> None, mixed -> Some(None), same -> Some.
    assert_eq!(read_ptr_prov(&[]), None);
    assert_eq!(read_ptr_prov(&[AllocByte::Uninit]), None);
    assert_eq!(read_ptr_prov(&[prov_byte(1, Some(5)), AllocByte::Uninit]), None);
    assert_eq!(read_ptr_prov(&[prov_byte(1, Some(5)), prov_byte(2, Some(6))]), Some(None));
    assert_eq!(read_ptr_prov(&[prov_byte(1, Some(5)), prov_byte(2, None)]), Some(None));
    assert_eq!(read_ptr_prov(&[prov_byte(1, Some(5)), prov_byte(2, Some(5))]), Some(Some(5)));

    // `ref_access_spans_list` & `spans_pairwise_disjoint`.
    let (r_str, r_ms16) = (ref_ty(SH, Ty::Str), ref_ty(MU, slice_ty(U16_T)));
    let tup_t = Ty::Tuple { fields: vec![ref_ty(SH, U32_T), opt_ty(ref_ty(MU, U16_T))] };
    let opt_p = Val::OptionVal(Some(Box::new(Val::Ptr(pv(Some(1), 4)))));
    let tup_v = Val::Tuple(vec![Val::Ptr(pv(Some(1), 0)), opt_p]);
    let vs = [Val::slice_ptr(pv(Some(1), 2), 5), Val::slice_ptr(pv(Some(1), 4), 3), tup_v];
    let spans = ref_access_spans_list(&[r_str.clone(), r_ms16, tup_t], &vs);
    assert_eq!(spans.len(), 4);
    assert_eq!((spans[0].is_mut, spans[0].offset, spans[0].size), (false, 2, 5));
    assert_eq!((spans[1].is_mut, spans[1].offset, spans[1].size), (true, 4, 6));
    assert_eq!((spans[2].size, spans[3].is_mut, spans[3].size), (4, true, 2));

    let sp = |is_mut, alloc_id, offset, size| RefAccessSpan { is_mut, alloc_id, offset, size };
    assert!(spans_pairwise_disjoint(&[sp(false, 1, 0, 4), sp(false, 1, 2, 4)]));
    assert!(spans_pairwise_disjoint(&[sp(true, 1, 2, 0), sp(false, 1, 0, 4)]));
    assert!(spans_pairwise_disjoint(&[sp(true, 1, 0, 4), sp(true, 2, 0, 4)]));
    assert!(spans_pairwise_disjoint(&[sp(true, 1, 0, 4), sp(false, 1, 4, 4)]));
    assert!(!spans_pairwise_disjoint(&[sp(true, 1, 0, 4), sp(false, 1, 3, 2)]));
    assert!(!spans_pairwise_disjoint(&[sp(false, 1, 3, 2), sp(true, 1, 0, 4)]));
    assert!(!spans_pairwise_disjoint(&[sp(true, 1, 0, 4), sp(true, 1, 2, 4)]));

    // `has_escaping_rodata_ptr` & `refs_stay_in_caller_mem` nested checks.
    let a1 = Allocation {
        alloc_id: 1,
        align_log2: 2,
        mutability: MU,
        bytes: init_alloc(&[1; 4]),
        live: true,
    };
    let cm = CallerMemory { allocations: vec![a1] };
    let mut mem = MemoryState::entry_memory_with_caller(&cm).unwrap();
    let ro_id = mem.try_allocate_rodata(init_alloc(&[0x61, 0x62]), 0).unwrap();
    let st_id = mem.try_allocate_stack(LayoutData { size: 4, align_log2: 2 }).unwrap().alloc_id;
    let esc_t = Ty::Tuple { fields: vec![r_str, opt_ty(ptr_ty(SH, U8_T))] };
    let opt_pv = |id| Val::OptionVal(Some(Box::new(Val::Ptr(pv(Some(id), 0)))));
    let esc_ro = Val::Tuple(vec![Val::slice_ptr(pv(Some(1), 0), 2), opt_pv(ro_id)]);
    let esc_st = Val::Tuple(vec![Val::slice_ptr(pv(Some(1), 0), 0), opt_pv(st_id)]);
    assert!(has_escaping_rodata_ptr(&cm, &mem, &esc_t, &esc_ro));
    assert!(!has_escaping_rodata_ptr(&cm, &mem, &esc_t, &esc_st));

    let sl_u8 = ref_ty(SH, slice_ty(U8_T));
    let nest_opt = opt_ty(ref_ty(SH, U32_T));
    assert_eq!(
        refs_stay_in_caller_mem(&cm, &sl_u8, &Val::slice_ptr(pv(Some(st_id), 0), 0)),
        Err(UbClass::ZstStackRefEscape)
    );
    assert_eq!(
        refs_stay_in_caller_mem(&cm, &ref_ty(SH, Ty::Unit), &Val::Ptr(pv(Some(st_id), 0))),
        Err(UbClass::ZstStackRefEscape)
    );
    assert_eq!(
        refs_stay_in_caller_mem(&cm, &nest_opt, &opt_pv(st_id)),
        Err(UbClass::StackRefEscaped)
    );
    assert_eq!(refs_stay_in_caller_mem(&cm, &nest_opt, &opt_pv(1)), Ok(()));
    assert!(ref_access_spans(&opt_ty(U8_T), &Val::OptionVal(None)).is_empty());
}

#[test]
fn eval_validate_body_entry_edges() {
    let (cfg_v1, cfg_v2) = (EvalConfig::profile_v1(), EvalConfig::profile_v2(TargetEndian::Little));
    let mut b_empty_id = simple_body(0, vec![Ty::Unit], vec![], Terminator::Ret);
    b_empty_id.identity = String::new();
    check_unsup(validate_body_entry(&b_empty_id, &cfg_v2), "identity is empty");

    let b_no_blk = Body {
        arg_count: 0,
        is_unsafe: false,
        local_tys: vec![Ty::Unit],
        blocks: vec![],
        identity: "f".into(),
    };
    check_unsup(validate_body_entry(&b_no_blk, &cfg_v2), "no basic blocks");
    let v_ent = |ac, lt, st, cfg, msg| {
        check_unsup(validate_body_entry(&simple_body(ac, lt, st, Terminator::Ret), cfg), msg);
    };
    v_ent(1, vec![Ty::Unit], vec![], &cfg_v2, "arg_count");
    v_ent(0, vec![Ty::Unit], vec![Statement::StorageLive { local: 9 }], &cfg_v2, "out of bounds");

    // `discriminant_types_valid`: Enum, Ordering, and Option dest checks.
    let ety = EnumTy {
        id: 1,
        discr_width: IntWidth::I8,
        discr_signed: false,
        tag_repr: EnumTagRepr::ZeroSized,
        discriminants: vec![0],
    };
    let disc1 = vec![assign0(Rvalue::Discriminant { place: Place::local(1) })];
    v_ent(0, vec![U32_T, Ty::Enum(ety)], disc1.clone(), &cfg_v1, "discriminant");
    v_ent(0, vec![U8_T, Ty::Ordering], disc1.clone(), &cfg_v1, "discriminant");
    v_ent(0, vec![U32_T, opt_ty(U8_T)], disc1.clone(), &cfg_v2, "discriminant");
    let b_opt_ok = simple_body(0, vec![ISZ_T, opt_ty(U8_T)], disc1, Terminator::Ret);
    assert!(validate_body_entry(&b_opt_ok, &cfg_v2).is_ok());

    // `cast_types_valid`, `FakeAddressOf`, mixed ref/ptr, unsupported local ty.
    let bad_cast = vec![assign0(Rvalue::Cast {
        cast_kind: CastKind::IntToInt,
        operand: copy_op(1),
        ty: U16_T,
    })];
    v_ent(0, vec![U32_T, U8_T], bad_cast, &cfg_v1, "cast assignment");
    v_ent(0, vec![Ty::Unit, ref_ty(SH, U8_T), ptr_ty(SH, U8_T)], vec![], &cfg_v2, "mixing");
    let fao = vec![assign0(Rvalue::FakeAddressOf { place: Place::local(1) })];
    v_ent(0, vec![ptr_ty(SH, U8_T), ptr_ty(SH, U8_T)], fao, &cfg_v2, "FakeAddressOf");
    v_ent(0, vec![Ty::Range { elem: Box::new(U8_T) }], vec![], &cfg_v2, "unsupported local");
}

#[test]
fn eval_validate_body_in_program_and_admission_edges() {
    let cfg_v1 = EvalConfig::profile_v1();
    let callee_ok = simple_body(
        1,
        vec![U32_T, U32_T],
        vec![assign0(Rvalue::Use { operand: copy_op(1), with_retag: false })],
        Terminator::Ret,
    );
    let mut callee_unsafe = callee_ok.clone();
    callee_unsafe.is_unsafe = true;

    let call_t = |args, dst_local, dst_projection, unwind| Terminator::Call {
        callee: 1,
        args,
        dst_local,
        dst_projection,
        target: Some(0),
        unwind,
    };
    let chk_p = |bodies: Vec<Body>, msg| {
        let entry = bodies[0].clone();
        check_unsup(validate_body_in_program(&v1_prog(bodies), &entry, &cfg_v1), msg);
    };

    // Callee admission: unsafe/missing, cleanup unwind, duplicate/proj moves.
    let c_unsf = simple_body(
        0,
        vec![U32_T, U32_T],
        vec![],
        call_t(vec![copy_op(1)], 0, vec![], UnwindAction::Continue),
    );
    chk_p(vec![c_unsf.clone(), callee_unsafe], "fails static admission");
    chk_p(vec![c_unsf], "fails static admission");
    let c_cln = simple_body(
        0,
        vec![U32_T, U32_T],
        vec![],
        call_t(vec![copy_op(1)], 0, vec![], UnwindAction::Cleanup { block: 0 }),
    );
    chk_p(vec![c_cln, callee_ok.clone()], "fails static admission");

    let callee2 = simple_body(2, vec![U32_T, U32_T, U32_T], vec![], Terminator::Ret);
    let c_dup = simple_body(
        0,
        vec![U32_T, U32_T],
        vec![],
        call_t(vec![move_op(1), move_op(1)], 0, vec![], UnwindAction::Continue),
    );
    chk_p(vec![c_dup, callee2], "fails static admission");
    let c_col = simple_body(
        0,
        vec![U32_T, U32_T],
        vec![],
        call_t(vec![move_op(1)], 1, vec![], UnwindAction::Continue),
    );
    chk_p(vec![c_col, callee_ok.clone()], "fails static admission");
    let proj_m = Operand::Move {
        local: 1,
        projection: vec![ProjectionElem::Field { field_idx: 0, ty: U32_T }],
    };
    let c_pmv = simple_body(
        0,
        vec![U32_T, U32_T],
        vec![],
        call_t(vec![proj_m], 0, vec![], UnwindAction::Continue),
    );
    chk_p(vec![c_pmv, callee_ok.clone()], "fails static admission");

    // Caller checks `assign_types_valid` & transitive strict v1 admission.
    let c_ok_t = call_t(vec![copy_op(1)], 0, vec![], UnwindAction::Continue);
    let eq_bad = Statement::Assign {
        local: 3,
        projection: vec![],
        value: Rvalue::Binary { op: BinOp::Eq, left: copy_op(1), right: copy_op(2) },
    };
    for stmt in [
        assign0(Rvalue::Use { operand: copy_op(2), with_retag: false }),
        assign0(Rvalue::Binary { op: BinOp::Shl, left: copy_op(2), right: copy_op(1) }),
        eq_bad,
        assign0(Rvalue::Unary { op: UnOp::Neg, operand: copy_op(2) }),
    ] {
        let caller = simple_body(0, vec![U32_T, U32_T, U8_T, Ty::Bool], vec![stmt], c_ok_t.clone());
        chk_p(vec![caller, callee_ok.clone()], "transitive Profile v1");
    }

    let caller_ok = simple_body(0, vec![U32_T, U32_T], vec![], c_ok_t);
    let sibling_bad = simple_body(0, vec![ref_ty(SH, U8_T)], vec![], Terminator::Ret);
    chk_p(vec![caller_ok.clone(), callee_ok.clone(), sibling_bad], "transitive Profile v1");
    let mut p_32 = v1_prog(vec![caller_ok.clone(), callee_ok.clone()]);
    p_32.pointer_width_bits = 32;
    check_unsup(validate_body_in_program(&p_32, &caller_ok, &cfg_v1), "transitive Profile v1");
    assert!(
        validate_body_in_program(&v1_prog(vec![caller_ok.clone(), callee_ok]), &caller_ok, &cfg_v1)
            .is_ok()
    );
}
