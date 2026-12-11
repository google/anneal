// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use anneal_mir_eval::{
    AllocByte, Allocation, BinOp, Block, Body, CallerMemory, CastKind, EvalConfig, FaultDetail,
    FaultKind, IntTy, IntWidth, LayoutData, MemPlace, MemoryState, Mutability, PanicStrategy,
    Program, PtrVal, RefAccessSpan, ScalarVal, Scope, TargetEndian, Terminator, Ty, UnOp, Val,
    eval_bin_op, eval_int_to_int_cast, eval_un_op, has_escaping_rodata_ptr, int_layout,
    layout_of_ty, load_indirect,
    memory::{ISIZE_MAX_BYTES, decode_val, deinit_indirect, encode_val, overflow_pair_layout},
    offset_is_aligned, ptr_add_in_mem, read_ptr_prov, ref_access_spans_list, ref_valid_in_mem,
    refs_stay_in_caller_mem, refs_valid_in_mem_list, slice_from_raw_parts_check,
    slice_get_unchecked_check, spans_pairwise_disjoint, store_indirect, str_slice_utf8_in_mem,
    valid_caller_memory, validate_program_config,
    value::{OrderingVal, UbClass},
};

const fn ity(width: IntWidth, signed: bool) -> Ty {
    Ty::Int(IntTy { width, signed })
}

const fn sc(width: IntWidth, signed: bool, bits: u128) -> Val {
    Val::Scalar(ScalarVal::new(width, signed, bits))
}

const fn i8v(v: i8) -> Val {
    sc(IntWidth::I8, true, v as u8 as u128)
}

const fn u8v(v: u8) -> Val {
    sc(IntWidth::I8, false, v as u128)
}

const fn ptr(alloc_id: Option<u64>, offset_bytes: u64) -> PtrVal {
    PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }
}

fn init_raw(bytes: &[u8], prov: Option<u64>) -> Vec<AllocByte> {
    bytes.iter().map(|&byte| AllocByte::Init { byte, prov }).collect()
}

fn mk_alloc(id: u64, align_log2: u32, mutability: Mutability, bytes: Vec<AllocByte>) -> Allocation {
    Allocation { alloc_id: id, align_log2, mutability, bytes, live: true }
}

fn assert_ub<T: core::fmt::Debug>(res: Result<T, FaultDetail>, expected: UbClass) {
    let err = res.expect_err("expected Undefined fault");
    assert_eq!(err.kind, FaultKind::Undefined, "{err:?}");
    assert_eq!(err.ub_class, Some(expected), "{err:?}");
}

fn assert_unsup<T: core::fmt::Debug>(res: Result<T, FaultDetail>) {
    let err = res.expect_err("expected Unsupported fault");
    assert_eq!(err.kind, FaultKind::Unsupported, "{err:?}");
}

fn bin(op: BinOp, l: &Val, r: &Val) -> Result<Val, FaultDetail> {
    eval_bin_op(op, l, r)
}

fn cast(v: &Val, target: &Ty) -> Result<Val, FaultDetail> {
    eval_int_to_int_cast(CastKind::IntToInt, v, target)
}

#[test]
fn memory_alloc_zst_bounds_align_rodata_uaf_and_oob_edges() {
    assert_eq!(TargetEndian::from_manifest_str("little"), Some(TargetEndian::Little));
    assert_eq!(TargetEndian::from_manifest_str("big"), Some(TargetEndian::Big));
    assert_eq!(TargetEndian::from_manifest_str("other"), None);

    // Profile v1 vs v2 layouts, overflow pairs, and >= 64 alignment shifts.
    let ptr_u8 =
        Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(ity(IntWidth::I8, false)) };
    let ref_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(Ty::Bool) }),
    };
    let r_usize = Ty::RangeTo { elem: Box::new(ity(IntWidth::Isize, false)) };
    let r_u32 = Ty::RangeFrom { elem: Box::new(ity(IntWidth::I32, false)) };
    assert_eq!(layout_of_ty(&ptr_u8, false), None);
    assert_eq!(layout_of_ty(&ptr_u8, true), Some(LayoutData { size: 8, align_log2: 3 }));
    assert_eq!(layout_of_ty(&ref_slice, true), Some(LayoutData { size: 16, align_log2: 3 }));
    assert_eq!(layout_of_ty(&r_usize, true), Some(LayoutData { size: 8, align_log2: 3 }));
    assert_eq!(layout_of_ty(&r_u32, true), None);
    assert_eq!(overflow_pair_layout(IntWidth::I128), LayoutData { size: 32, align_log2: 4 });
    assert_eq!(int_layout(IntWidth::Isize), LayoutData { size: 8, align_log2: 3 });
    assert!(offset_is_aligned(0, 64) && !offset_is_aligned(1, 64));

    // Caller memory checks: id 0, u64::MAX, duplicate ids, and align > 29.
    let a = |id, align| mk_alloc(id, align, Mutability::Mut, vec![AllocByte::Uninit; 8]);
    assert!(valid_caller_memory(&CallerMemory { allocations: vec![a(1, 29)] }));
    assert!(!valid_caller_memory(&CallerMemory { allocations: vec![a(0, 0)] }));
    assert!(!valid_caller_memory(&CallerMemory { allocations: vec![a(u64::MAX, 0)] }));
    assert!(!valid_caller_memory(&CallerMemory { allocations: vec![a(1, 30)] }));
    assert!(!valid_caller_memory(&CallerMemory { allocations: vec![a(5, 0), a(5, 0)] }));

    // Provenance in caller bytes and raw-ptr args advances `next_alloc_id`.
    let prov_cm = CallerMemory {
        allocations: vec![mk_alloc(2, 3, Mutability::Mut, init_raw(&[0; 8], Some(40)))],
    };
    let args = [Val::Ptr(ptr(Some(99), 0))];
    let mem = MemoryState::entry_memory_for_args_v2(&prov_cm, std::slice::from_ref(&ptr_u8), &args)
        .unwrap();
    assert_eq!(mem.next_alloc_id, 100);
    let max_prov_cm = CallerMemory {
        allocations: vec![mk_alloc(2, 0, Mutability::Shared, init_raw(&[1], Some(u64::MAX)))],
    };
    assert_unsup(MemoryState::entry_memory_with_caller(&max_prov_cm));
    assert_unsup(MemoryState::entry_memory_for_args_v2(
        &CallerMemory::default(),
        &[ptr_u8],
        &[Val::Ptr(ptr(Some(u64::MAX), 0))],
    ));

    // Stack/rodata allocation, dealloc errors, ZST vs non-ZST access edges.
    let mut mem = MemoryState::entry_memory();
    let ro = mem.try_allocate_rodata(init_raw(&[0xaa, 0xbb], None), 1).unwrap();
    let st = mem.allocate_stack(LayoutData { size: 4, align_log2: 2 });
    let mp = |alloc_id, offset| MemPlace { alloc_id, offset };
    assert_ub(mem.write_bytes(mp(ro, 0), 0, &[AllocByte::Uninit]), UbClass::WriteToReadOnlyMemory);
    assert_ub(mem.write_bytes(mp(ro, 0), 2, &[]), UbClass::SymbolicAllocAlignment);
    assert!(mem.write_bytes(mp(ro, 99), 0, &[]).is_ok());
    assert_ub(mem.read_bytes(mp(st.alloc_id, 2), 4, 2), UbClass::OutOfBoundsMemoryAccess);
    assert_ub(mem.read_bytes(mp(st.alloc_id, u64::MAX), 1, 0), UbClass::OutOfBoundsMemoryAccess);
    assert_ub(mem.read_bytes(mp(st.alloc_id, 1), 2, 1), UbClass::MisalignedMemoryAccess);
    assert_ub(mem.read_bytes(mp(st.alloc_id, 0), 0, 3), UbClass::SymbolicAllocAlignment);
    assert_ub(mem.read_bytes(mp(999, 0), 0, 0), UbClass::ZstProvenanceDeadOrOob);
    assert_ub(mem.read_bytes(mp(999, 0), 1, 0), UbClass::DanglingOrUnknownAllocAccess);

    // `write_uninit` / `deinit_indirect` clear init bytes; UAF checks size > 0.
    let i32_t = ity(IntWidth::I32, true);
    let neg7 = sc(IntWidth::I32, true, (-7i32) as u32 as u128);
    store_indirect(&mut mem, TargetEndian::Little, &i32_t, st, &neg7, false).unwrap();
    assert_eq!(load_indirect(&mem, TargetEndian::Little, &i32_t, st, false).unwrap(), Some(neg7));
    deinit_indirect(&mut mem, &i32_t, st, false).unwrap();
    assert_eq!(load_indirect(&mem, TargetEndian::Little, &i32_t, st, false).unwrap(), None);

    assert_ub(mem.deallocate_stack(mp(st.alloc_id, 1)), UbClass::DanglingOrUnknownAllocAccess);
    assert_ub(mem.deallocate_stack(mp(ro, 0)), UbClass::WriteToReadOnlyMemory);
    mem.deallocate_stack(st).unwrap();
    assert_ub(mem.deallocate_stack(st), UbClass::DanglingOrUnknownAllocAccess);
    assert_ub(mem.read_bytes(st, 1, 0), UbClass::DanglingOrUnknownAllocAccess);
    assert!(mem.read_bytes(st, 0, 2).is_ok());
}

#[test]
fn memory_provenance_endian_ptr_slice_str_and_ref_span_edges() {
    let mut mem = MemoryState::entry_memory();
    let slot = mem.allocate_stack(LayoutData { size: 16, align_log2: 4 });
    let buf = mem.allocate_stack(LayoutData { size: 4, align_log2: 2 });

    // `ptr_add_in_mem` edges: delta >= isize::MAX (wrapping u64), null, dead.
    assert_ub(
        ptr_add_in_mem(&mem, 1, ptr(None, 0), ISIZE_MAX_BYTES),
        UbClass::PtrOffsetOverflowOrOob,
    );
    assert_ub(
        ptr_add_in_mem(&mem, 2, ptr(None, 0), ISIZE_MAX_BYTES),
        UbClass::PtrOffsetOverflowOrOob,
    );
    assert_eq!(ptr_add_in_mem(&mem, 4, ptr(None, 0), 0).unwrap(), ptr(None, 0));
    assert_ub(ptr_add_in_mem(&mem, 4, ptr(None, 0), 1), UbClass::PtrOffsetOverflowOrOob);
    assert_ub(ptr_add_in_mem(&mem, 1, ptr(Some(888), 0), 0), UbClass::ZeroOffsetDeadOrOobPtr);
    let end = ptr_add_in_mem(&mem, 1, ptr(Some(buf.alloc_id), 0), 4).unwrap();
    assert_eq!(end, ptr(Some(buf.alloc_id), 4));
    assert_ub(
        ptr_add_in_mem(&mem, 1, ptr(Some(buf.alloc_id), 0), 5),
        UbClass::PtrOffsetOverflowOrOob,
    );

    // Big-endian vs little-endian multi-byte codec and provenance preservation.
    let i16_t = ity(IntWidth::I16, false);
    let val_1234 = sc(IntWidth::I16, false, 0x1234);
    let be = encode_val(TargetEndian::Big, &i16_t, &val_1234, false).unwrap();
    assert_eq!(be, init_raw(&[0x12, 0x34], None));
    assert_eq!(decode_val(TargetEndian::Big, &i16_t, &be, false).unwrap(), Some(val_1234));

    let ptr_t = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(Ty::Unit) };
    let target = ptr(Some(buf.alloc_id), 2);
    store_indirect(&mut mem, TargetEndian::Little, &ptr_t, slot, &Val::Ptr(target), true).unwrap();
    assert_eq!(read_ptr_prov(&mem.read_bytes(slot, 8, 3).unwrap()), Some(Some(buf.alloc_id)));
    assert_eq!(
        load_indirect(&mem, TargetEndian::Little, &ptr_t, slot, true).unwrap(),
        Some(Val::Ptr(target))
    );

    // Mixed distinct provenance strips provenance; uninit yields `None`.
    let tail = MemPlace { alloc_id: slot.alloc_id, offset: 7 };
    mem.write_bytes(tail, 0, &[AllocByte::Init { byte: 0, prov: Some(slot.alloc_id) }]).unwrap();
    assert_eq!(
        load_indirect(&mem, TargetEndian::Little, &ptr_t, slot, true).unwrap(),
        Some(Val::Ptr(ptr(None, 2)))
    );
    mem.write_bytes(slot, 0, &[AllocByte::Uninit]).unwrap();
    assert_eq!(load_indirect(&mem, TargetEndian::Little, &ptr_t, slot, true).unwrap(), None);

    // Invalid scalar memory bit patterns fault with `InvalidMemoryValue`.
    assert_ub(
        decode_val(TargetEndian::Little, &Ty::Bool, &init_raw(&[2], None), false),
        UbClass::InvalidMemoryValue,
    );
    assert_ub(
        decode_val(TargetEndian::Little, &Ty::Char, &init_raw(&[0, 0xd8, 0, 0], None), false),
        UbClass::InvalidMemoryValue,
    );

    // UTF-8 slice, `slice_from_raw_parts_check`, `slice_get_unchecked_check`.
    assert!(str_slice_utf8_in_mem(&mem, ptr(None, 1), 0));
    assert!(!str_slice_utf8_in_mem(&mem, ptr(Some(buf.alloc_id), 0), 2));
    mem.write_bytes(buf, 0, &init_raw(b"ok\xff!", None)).unwrap();
    assert!(str_slice_utf8_in_mem(&mem, ptr(Some(buf.alloc_id), 0), 2));
    assert!(!str_slice_utf8_in_mem(&mem, ptr(Some(buf.alloc_id), 2), 2));

    let ro = mem.try_allocate_rodata(init_raw(b"abcd", None), 2).unwrap();
    let sl = |m, is_mut, p, l| slice_from_raw_parts_check(m, is_mut, 1, 0, p, l);
    assert_ub(sl(&mem, false, ptr(None, 0), 0), UbClass::InvalidReferenceProduced);
    assert!(slice_from_raw_parts_check(&mem, false, 4, 2, ptr(None, 8), 0).is_ok());
    assert_ub(sl(&mem, true, ptr(Some(ro), 0), 2), UbClass::InvalidReferenceProduced);
    assert!(sl(&mem, true, ptr(Some(ro), 0), 0).is_ok());
    assert_eq!(
        slice_get_unchecked_check(&mem, ptr(Some(ro), 0), 4, 4, 4, 1).unwrap(),
        Val::SlicePtr { ptr: ptr(Some(ro), 4), len: 0 }
    );
    assert_ub(
        slice_get_unchecked_check(&mem, ptr(Some(ro), 0), 4, 3, 2, 1),
        UbClass::SliceGetUncheckedOutOfBounds,
    );

    // Reference validity, access-span disjointness, rodata/stack escapes.
    let mut_u8 =
        Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(ity(IntWidth::I8, false)) };
    let sh_u8 =
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(ity(IntWidth::I8, false)) };
    let sh_str = Val::SlicePtr { ptr: ptr(Some(ro), 0), len: 4 };
    assert!(
        ref_valid_in_mem(&mem, TargetEndian::Little, Mutability::Shared, &Ty::Str, &sh_str).is_ok()
    );
    assert!(
        refs_valid_in_mem_list(
            &mem,
            TargetEndian::Little,
            std::slice::from_ref(&sh_u8),
            &[Val::Ptr(ptr(Some(ro), 0))],
        )
        .is_ok()
    );
    let spans = ref_access_spans_list(
        &[mut_u8.clone(), sh_u8.clone()],
        &[Val::Ptr(ptr(Some(buf.alloc_id), 0)), Val::Ptr(ptr(Some(buf.alloc_id), 1))],
    );
    assert_eq!(
        spans,
        vec![
            RefAccessSpan { is_mut: true, alloc_id: buf.alloc_id, offset: 0, size: 1 },
            RefAccessSpan { is_mut: false, alloc_id: buf.alloc_id, offset: 1, size: 1 },
        ]
    );
    assert!(spans_pairwise_disjoint(&spans));
    assert!(!spans_pairwise_disjoint(&[spans[0], RefAccessSpan { is_mut: false, ..spans[0] }]));
    assert!(spans_pairwise_disjoint(&[spans[1], RefAccessSpan { offset: 1, ..spans[1] }]));
    let cm = CallerMemory::default();
    assert!(has_escaping_rodata_ptr(&cm, &mem, &sh_u8, &Val::Ptr(ptr(Some(ro), 0))));
    assert_eq!(
        refs_stay_in_caller_mem(&cm, &mut_u8, &Val::Ptr(ptr(Some(buf.alloc_id), 0))),
        Err(UbClass::StackRefEscaped)
    );
    let sh_zst = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Unit) };
    assert_eq!(
        refs_stay_in_caller_mem(&cm, &sh_zst, &Val::Ptr(ptr(Some(buf.alloc_id), 0))),
        Err(UbClass::ZstStackRefEscape)
    );
}

#[test]
fn ops_arith_div_rem_shift_overflow_and_width_edges() {
    // Signed & unsigned arithmetic wrapping, overflow pairs, unchecked UB.
    let (i8_max, i8_min) = (i8v(127), i8v(-128));
    assert_eq!(bin(BinOp::Add, &i8_max, &i8v(1)).unwrap(), i8_min);
    assert_eq!(
        bin(BinOp::AddWithOverflow, &i8_max, &i8v(1)).unwrap(),
        Val::overflow_pair(ScalarVal::new(IntWidth::I8, true, (-128i8) as u8 as u128), true)
    );
    assert_ub(bin(BinOp::AddUnchecked, &i8_max, &i8v(1)), UbClass::UncheckedArithOverflow);
    assert_eq!(
        bin(BinOp::SubWithOverflow, &u8v(0), &u8v(1)).unwrap(),
        Val::overflow_pair(ScalarVal::new(IntWidth::I8, false, 255), true)
    );
    assert_ub(bin(BinOp::SubUnchecked, &u8v(0), &u8v(1)), UbClass::UncheckedArithOverflow);

    // 128-bit host overflow checks and 64-bit `isize` wrap.
    let i128_max = sc(IntWidth::I128, true, i128::MAX as u128);
    let i128_min = sc(IntWidth::I128, true, i128::MIN as u128);
    let (i128_one, i128_neg1) =
        (sc(IntWidth::I128, true, 1), sc(IntWidth::I128, true, (-1i128) as u128));
    let u128_max = sc(IntWidth::I128, false, u128::MAX);
    assert_ub(bin(BinOp::AddUnchecked, &i128_max, &i128_one), UbClass::UncheckedArithOverflow);
    assert_ub(bin(BinOp::SubUnchecked, &i128_min, &i128_one), UbClass::UncheckedArithOverflow);
    assert_ub(
        bin(BinOp::MulUnchecked, &u128_max, &sc(IntWidth::I128, false, 2)),
        UbClass::UncheckedArithOverflow,
    );
    let isize_max = sc(IntWidth::Isize, true, i64::MAX as u64 as u128);
    let isize_min = sc(IntWidth::Isize, true, i64::MIN as u64 as u128);
    assert_eq!(bin(BinOp::Add, &isize_max, &sc(IntWidth::Isize, true, 1)).unwrap(), isize_min);

    // `Div`/`Rem` by zero and signed `MIN / -1`, `MIN % -1` across widths.
    assert_ub(bin(BinOp::Div, &i8v(1), &i8v(0)), UbClass::DivByZero);
    assert_ub(bin(BinOp::Rem, &u8v(1), &u8v(0)), UbClass::DivByZero);
    assert_ub(bin(BinOp::Div, &i8_min, &i8v(-1)), UbClass::SignedDivOverflow);
    assert_ub(bin(BinOp::Rem, &i8_min, &i8v(-1)), UbClass::SignedDivOverflow);
    assert_ub(bin(BinOp::Div, &i128_min, &i128_neg1), UbClass::SignedDivOverflow);
    assert_ub(bin(BinOp::Rem, &i128_min, &i128_neg1), UbClass::SignedDivOverflow);

    // Arithmetic vs logical shift, negative/oversized counts, unchecked UB.
    assert_eq!(bin(BinOp::Shr, &i8v(-8), &u8v(1)).unwrap(), i8v(-4));
    assert_eq!(bin(BinOp::Shr, &u8v(0x80), &u8v(1)).unwrap(), u8v(0x40));
    assert_eq!(bin(BinOp::Shl, &u8v(1), &i8v(-1)).unwrap(), u8v(128));
    assert_eq!(
        bin(BinOp::Shl, &sc(IntWidth::I32, true, 1), &u8v(33)).unwrap(),
        sc(IntWidth::I32, true, 2)
    );
    assert_ub(bin(BinOp::ShlUnchecked, &u8v(1), &u8v(8)), UbClass::UncheckedShiftOverflow);
    assert_ub(bin(BinOp::ShrUnchecked, &u8v(1), &i8v(-1)), UbClass::UncheckedShiftOverflow);
    assert_unsup(bin(BinOp::Offset, &u8v(1), &u8v(1)));
}

#[test]
fn ops_cmp_bitwise_unary_casts_and_pointer_width_edges() {
    // Comparisons, bitwise ops, and mismatched-operand refusal.
    assert_eq!(bin(BinOp::Lt, &i8v(-1), &i8v(0)).unwrap(), Val::Bool(true));
    assert_eq!(bin(BinOp::Cmp, &i8v(0), &i8v(-1)).unwrap(), Val::Ordering(OrderingVal::Greater));
    assert_eq!(bin(BinOp::BitXor, &i8v(-1), &i8v(0x55)).unwrap(), i8v(-0x56));
    assert_unsup(bin(BinOp::Lt, &i8v(-1), &u8v(1)));
    assert_eq!(bin(BinOp::Lt, &Val::Bool(false), &Val::Bool(true)).unwrap(), Val::Bool(true));
    assert_eq!(
        bin(BinOp::Cmp, &Val::Char('a'), &Val::Char('z')).unwrap(),
        Val::Ordering(OrderingVal::Less)
    );

    // Unary `Not` and `Neg` (including signed `MIN` wrap, unsigned refusal).
    assert_eq!(eval_un_op(UnOp::Not, &Val::Bool(true)).unwrap(), Val::Bool(false));
    assert_eq!(eval_un_op(UnOp::Not, &i8v(0)).unwrap(), i8v(-1));
    assert_eq!(eval_un_op(UnOp::Neg, &i8v(-128)).unwrap(), i8v(-128));
    assert_eq!(eval_un_op(UnOp::Neg, &i8v(-1)).unwrap(), i8v(1));
    assert_unsup(eval_un_op(UnOp::Neg, &u8v(1)));

    // Sign-extension, zero-extension, truncation, bool/char casts, error paths.
    let (i32_t, u32_t, u8_t) =
        (ity(IntWidth::I32, true), ity(IntWidth::I32, false), ity(IntWidth::I8, false));
    assert_eq!(cast(&i8v(-1), &u32_t).unwrap(), sc(IntWidth::I32, false, u32::MAX as u128));
    assert_eq!(cast(&u8v(0xff), &i32_t).unwrap(), sc(IntWidth::I32, true, 255));
    assert_eq!(cast(&sc(IntWidth::I16, false, 0x12ff), &u8_t).unwrap(), u8v(0xff));
    assert_eq!(cast(&Val::Bool(true), &i32_t).unwrap(), sc(IntWidth::I32, true, 1));
    assert_eq!(cast(&Val::Char('\u{1f600}'), &u32_t).unwrap(), sc(IntWidth::I32, false, 0x1f600));
    assert_eq!(cast(&u8v(65), &Ty::Char).unwrap(), Val::Char('A'));
    assert_unsup(cast(&sc(IntWidth::I16, false, 256), &Ty::Char));
    assert_unsup(eval_int_to_int_cast(CastKind::PtrToPtr, &i8v(0), &u8_t));

    // Only 64-bit targets are admitted (`pointer_width_bits: 32` fails closed).
    let prog = Program {
        scope: Scope::Crate,
        bodies: vec![Body {
            identity: "test::noop".into(),
            arg_count: 0,
            is_unsafe: false,
            local_tys: vec![Ty::Unit],
            blocks: vec![Block { statements: vec![], terminator: Terminator::Ret, cleanup: false }],
        }],
        entry_def_id: 0,
        pointer_width_bits: 32,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    };
    assert_unsup(validate_program_config(&prog, &EvalConfig::profile_v2(TargetEndian::Little)));
}
