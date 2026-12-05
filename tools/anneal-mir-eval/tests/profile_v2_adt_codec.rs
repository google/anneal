// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for Schema v5 Profile v2 ADT/heap layouts, value
//! representations, and byte codecs (`Trusted.MirSemantics.{Layout,Bytes}`).

use anneal_mir_eval::{
    AdtEnumLayout, AdtEnumTy,
    AdtTagEncoding::{self, Direct, Niche, Single},
    AllocByte, Allocation, CallerMemory, FaultKind, ISIZE_MAX_BYTES, IntTy, IntWidth, LayoutData,
    MAX_HOST_ALLOC_BYTES, MAX_HOST_ZST_ARRAY_ELEMS, MemPlace, MemoryState, Mutability, PtrVal,
    STRUCT_SIZE_BOUND, ScalarVal, StructLayout, StructTy, TargetEndian, Ty, VEC_CAP_OFFSET_V2,
    VEC_LEN_OFFSET_V2, VEC_NONE_NICHE_V2, VEC_PTR_OFFSET_V2, Val, check_val, decode_val,
    encode_val, layout_of_ty,
};

const LE: TargetEndian = TargetEndian::Little;
const U8: IntTy = IntTy { width: IntWidth::I8, signed: false };
const I8: IntTy = IntTy { width: IntWidth::I8, signed: true };
const U16: IntTy = IntTy { width: IntWidth::I16, signed: false };
const U32: IntTy = IntTy { width: IntWidth::I32, signed: false };
const USIZE: IntTy = IntTy { width: IntWidth::Isize, signed: false };

fn st(id: u32, size: usize, align_log2: u32, offs: &[usize], fields: Vec<Ty>) -> Ty {
    let layout = StructLayout { id, size, align_log2, field_offsets: offs.to_vec() };
    Ty::Struct(StructTy { layout, fields })
}
fn adt(
    (id, size, align_log2, tag): (u32, usize, u32, IntTy),
    encoding: AdtTagEncoding,
    (tag_valid_start, tag_valid_end): (u128, u128),
    ds: &[u128],
    variants: Vec<Ty>,
) -> Ty {
    let layout = AdtEnumLayout {
        id,
        size,
        align_log2,
        tag_offset: 0,
        tag,
        discr: tag,
        encoding,
        tag_valid_start,
        tag_valid_end,
        discriminants: ds.to_vec(),
    };
    Ty::AdtEnum(Box::new(AdtEnumTy { layout, local: true, variants }))
}
fn opt(t: Ty) -> Ty {
    Ty::Option { elem: Box::new(t) }
}
fn bx(t: Ty) -> Ty {
    Ty::Box { pointee: Box::new(t) }
}
fn ptr(alloc_id: Option<u64>, offset_bytes: u64) -> PtrVal {
    PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize }
}
fn sc(w: IntWidth, n: u128) -> Val {
    Val::Scalar(ScalarVal::new(w, false, n))
}
fn av(variant: usize, fs: Vec<Val>) -> Val {
    Val::AdtVal { variant, payload: Box::new(Val::Tuple(fs)) }
}
fn init_b(bs: &[u8], prov: Option<u64>) -> Vec<AllocByte> {
    bs.iter().map(|&byte| AllocByte::Init { byte, prov }).collect()
}
fn rt(ty: &Ty, v: &Val) -> Vec<AllocByte> {
    let bs = encode_val(LE, ty, v, true).unwrap();
    assert_eq!(decode_val(LE, ty, &bs, true).unwrap(), Some(v.clone()));
    bs
}

#[test]
fn struct_layout_padding_reordered_fields_and_decode_precedence() {
    let padded = st(1, 8, 2, &[0, 4], vec![Ty::Int(U8), Ty::Int(U32)]);
    assert_eq!(layout_of_ty(&padded, true), Some(LayoutData { size: 8, align_log2: 2 }));
    let val = Val::Tuple(vec![sc(IntWidth::I8, 0xAB), sc(IntWidth::I32, 0x1122_3344)]);
    let mut enc = rt(&padded, &val);
    assert_eq!(enc[0], AllocByte::Init { byte: 0xAB, prov: None });
    assert_eq!(&enc[1..4], &[AllocByte::Uninit; 3]);
    enc[2] = AllocByte::Init { byte: 0xEE, prov: None };
    assert_eq!(decode_val(LE, &padded, &enc, true).unwrap(), Some(val));
    enc[5] = AllocByte::Uninit;
    assert_eq!(decode_val(LE, &padded, &enc, true).unwrap(), None);

    // Reordered #[repr(Rust)] offsets and zerocopy-style [u8; 4] wrapper.
    let reord = st(2, 8, 2, &[4, 0], vec![Ty::Int(U32), Ty::Int(U8)]);
    let rv = Val::Tuple(vec![sc(IntWidth::I32, 7), sc(IntWidth::I8, 9)]);
    let rb = encode_val(TargetEndian::Big, &reord, &rv, true).unwrap();
    assert_eq!(decode_val(TargetEndian::Big, &reord, &rb, true).unwrap(), Some(rv));
    let wrap = st(3, 4, 0, &[0], vec![Ty::Array { elem: Box::new(Ty::Int(U8)), len: 4 }]);
    rt(&wrap, &Val::Tuple(vec![Val::Array(vec![sc(IntWidth::I8, 1); 4])]));

    for bad in [
        st(4, 4, 1, &[0, 1], vec![Ty::Int(U16), Ty::Int(U16)]),
        st(5, 8, 2, &[1], vec![Ty::Int(U32)]),
        st(6, 4, 2, &[2], vec![Ty::Int(U32)]),
        st(7, STRUCT_SIZE_BOUND as usize, 0, &[], vec![]),
        st(8, 0, 30, &[], vec![]),
    ] {
        assert_eq!(layout_of_ty(&bad, true), None);
    }
    let err = decode_val(LE, &Ty::RecSelf { id: 9 }, &[], true).unwrap_err();
    assert_eq!(err.kind, FaultKind::Unsupported);
}

#[test]
fn adt_enum_single_direct_and_niche_codecs() {
    let v_u16 = st(11, 2, 1, &[0], vec![Ty::Int(U16)]);
    let s_vs = vec![v_u16.clone(), st(12, 2, 1, &[0], vec![Ty::Never])];
    rt(&adt((10, 2, 1, U8), Single, (0, 0), &[0, 1], s_vs), &av(0, vec![sc(IntWidth::I16, 42)]));
    let b_vs = vec![v_u16, st(15, 2, 1, &[0], vec![Ty::Unit])];
    assert_eq!(layout_of_ty(&adt((13, 2, 1, U8), Single, (0, 0), &[0, 1], b_vs), true), None);

    // Direct encoding with signed i8 discriminants (-1 = 0xff, 1).
    let d_vs = vec![st(17, 4, 1, &[2], vec![Ty::Int(U16)]), st(18, 4, 1, &[1], vec![Ty::Int(U8)])];
    let direct = adt((16, 4, 1, I8), Direct, (0, 255), &[0xff, 1], d_vs);
    let mut db = rt(&direct, &av(0, vec![sc(IntWidth::I16, 9)]));
    assert_eq!(db[0], AllocByte::Init { byte: 0xff, prov: None });
    db[0] = AllocByte::Init { byte: 2, prov: None };
    assert_eq!(decode_val(LE, &direct, &db, true).unwrap(), None);

    // Niche encoding: pointer provenance {0} niche and wrapping valid range.
    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Int(U8)) };
    let p_enc = Niche { untagged: 0, first: 1, last: 1, start: 0 };
    let p_vs = vec![st(20, 8, 3, &[0], vec![ref_u8]), st(21, 8, 3, &[], vec![])];
    let ptr_niche = adt((19, 8, 3, USIZE), p_enc, (0, u128::from(u64::MAX)), &[0, 1], p_vs);
    rt(&ptr_niche, &av(0, vec![Val::Ptr(ptr(Some(7), 0))]));
    rt(&ptr_niche, &av(1, vec![]));
    let w_enc = Niche { untagged: 0, first: 1, last: 2, start: 254 };
    let z = st(24, 1, 0, &[], vec![]);
    let w_vs = vec![st(23, 1, 0, &[0], vec![Ty::Int(U8)]), z.clone(), z];
    let wrap = adt((22, 1, 0, U8), w_enc, (250, 5), &[0, 1, 2], w_vs);
    assert_eq!(decode_val(LE, &wrap, &init_b(&[255], None), true).unwrap(), Some(av(2, vec![])));
    assert_eq!(decode_val(LE, &wrap, &init_b(&[10], None), true).unwrap(), None);
}

#[test]
fn vec_box_rec_adt_option_and_serde_parity() {
    let vec_u8 = Ty::Vec { elem: Box::new(Ty::Int(U8)) };
    assert_eq!(layout_of_ty(&vec_u8, true), Some(LayoutData { size: 24, align_log2: 3 }));
    let vv = Val::Vec { ptr: ptr(Some(4), 16), cap: 32, len: 5 };
    let mut vb = rt(&vec_u8, &vv);
    assert_eq!(&vb[VEC_CAP_OFFSET_V2..8], &init_b(&32u64.to_le_bytes(), None));
    assert_eq!(&vb[VEC_PTR_OFFSET_V2..16], &init_b(&16u64.to_le_bytes(), Some(4)));
    assert_eq!(&vb[VEC_LEN_OFFSET_V2..24], &init_b(&5u64.to_le_bytes(), None));
    let hi = Val::Vec { ptr: ptr(Some(4), 0), cap: ISIZE_MAX_BYTES, len: 0 };
    assert_eq!(encode_val(LE, &vec_u8, &hi, true).unwrap_err().kind, FaultKind::Unsupported);
    vb[0..8].copy_from_slice(&init_b(&ISIZE_MAX_BYTES.to_le_bytes(), None));
    assert_eq!(decode_val(LE, &vec_u8, &vb, true).unwrap(), None);

    // Option<Vec<u8>>, Option<Box<[u8]>>, Box<str>, Option<bool|()|u32>.
    let none = Val::OptionVal(None);
    let ov_none = rt(&opt(vec_u8), &none);
    assert_eq!(&ov_none[0..8], &init_b(&VEC_NONE_NICHE_V2.to_le_bytes(), None));
    assert_eq!(&ov_none[8..24], &[AllocByte::Uninit; 16]);
    let opt_box = opt(bx(Ty::Slice { elem: Box::new(Ty::Int(U8)) }));
    let mut ob = rt(&opt_box, &none);
    assert_eq!(&ob[8..16], &[AllocByte::Uninit; 8]);
    ob[0] = AllocByte::Init { byte: 0, prov: Some(1) };
    assert_eq!(decode_val(LE, &opt_box, &ob, true).unwrap(), None);
    let bad_bs = decode_val(LE, &bx(Ty::Str), &init_b(&[0; 16], None), true).unwrap_err();
    assert_eq!(bad_bs.kind, FaultKind::Unsupported);
    assert_eq!(rt(&opt(Ty::Bool), &none), init_b(&[2], None));
    assert_eq!(rt(&opt(Ty::Unit), &none), init_b(&[0], None));
    assert_eq!(rt(&opt(Ty::Int(U32)), &none)[4..8], [AllocByte::Uninit; 4]);

    // RecAdt: struct Node { val: u32, next: Option<Box<Node>> } + Val serde.
    let node_s = st(30, 16, 3, &[0, 8], vec![Ty::Int(U32), opt(bx(Ty::RecSelf { id: 30 }))]);
    let node = Ty::RecAdt { id: 30, defn: Box::new(node_s) };
    let bptr = Val::BoxPtr { ptr: ptr(Some(9), 0), len: None };
    let nval = Val::Tuple(vec![sc(IntWidth::I32, 11), Val::OptionVal(Some(Box::new(bptr)))]);
    assert!(check_val(&nval, &node, true));
    rt(&node, &nval);
    let bv = Val::BoxPtr { ptr: ptr(Some(2), 0), len: Some(3) };
    for v in [vv, bv, av(1, vec![]), Val::Array(vec![sc(IntWidth::I8, 1)])] {
        assert_eq!(serde_json::from_str::<Val>(&serde_json::to_string(&v).unwrap()).unwrap(), v);
    }
}

#[test]
fn host_codec_zst_array_and_memory_cap_bounds() {
    let val = Val::Tuple(vec![sc(IntWidth::I8, 0)]);
    // Struct encoding succeeds at the exact host byte cap and fails closed
    // above it before allocating.
    let at_alloc = st(89, MAX_HOST_ALLOC_BYTES as usize, 0, &[0], vec![Ty::Int(U8)]);
    assert_eq!(encode_val(LE, &at_alloc, &val, true).unwrap().len(), MAX_HOST_ALLOC_BYTES as usize);
    for size in [1usize << 60, (MAX_HOST_ALLOC_BYTES as usize) * 2] {
        let huge = st(90, size, 0, &[0], vec![Ty::Int(U8)]);
        assert_eq!(encode_val(LE, &huge, &val, true).unwrap_err().kind, FaultKind::Unsupported);
    }

    // Array encoding fails closed above the host byte cap and ZST element cap.
    let arr = |elem: Ty, len: u64| Ty::Array { elem: Box::new(elem), len };
    let half_plus = st(91, (MAX_HOST_ALLOC_BYTES / 2 + 1) as usize, 0, &[0], vec![Ty::Int(U8)]);
    let pair_over = Val::Array(vec![val.clone(), val]);
    assert_eq!(
        encode_val(LE, &arr(half_plus, 2), &pair_over, true).unwrap_err().kind,
        FaultKind::Unsupported
    );
    let over_zst_v = Val::Array(vec![Val::Unit; (MAX_HOST_ZST_ARRAY_ELEMS + 1) as usize]);
    assert_eq!(
        encode_val(LE, &arr(Ty::Unit, MAX_HOST_ZST_ARRAY_ELEMS + 1), &over_zst_v, true)
            .unwrap_err()
            .kind,
        FaultKind::Unsupported
    );

    // Zero-sized array decoding accepts up to the host element bound, fails
    // closed above it (flat, nested, and wrapped in a sized struct array), and
    // rejects uninhabited arrays fast.
    let at_cap = decode_val(LE, &arr(Ty::Unit, MAX_HOST_ZST_ARRAY_ELEMS), &[], true).unwrap();
    assert!(matches!(at_cap, Some(Val::Array(vs)) if vs.len() as u64 == MAX_HOST_ZST_ARRAY_ELEMS));
    for over in [MAX_HOST_ZST_ARRAY_ELEMS + 1, 1u64 << 22] {
        assert_eq!(
            decode_val(LE, &arr(Ty::Unit, over), &[], true).unwrap_err().kind,
            FaultKind::Unsupported
        );
    }
    let nested = arr(arr(Ty::Unit, 1024), 1024);
    assert_eq!(decode_val(LE, &nested, &[], true).unwrap_err().kind, FaultKind::Unsupported);
    let wrap_zst =
        st(92, 1, 0, &[0, 1], vec![Ty::Int(U8), arr(Ty::Unit, MAX_HOST_ZST_ARRAY_ELEMS)]);
    let raw_256 = init_b(&[0u8; 256], None);
    assert_eq!(
        decode_val(LE, &arr(wrap_zst, 256), &raw_256, true).unwrap_err().kind,
        FaultKind::Unsupported
    );
    assert_eq!(decode_val(LE, &arr(Ty::Never, 1u64 << 40), &[], true).unwrap(), None);

    // `write_uninit` validates bounds before writing; `deallocate_stack` frees
    // backing bytes for callee-created allocations while retaining caller-owned
    // bytes so `extract_caller_memory` matches `Memory.lean:176-178, 449-451`.
    let caller_bytes = init_b(&42u32.to_le_bytes(), None);
    let cm = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 20,
            align_log2: 2,
            mutability: Mutability::Mut,
            bytes: caller_bytes.clone(),
            live: true,
        }],
    };
    let mut mem = MemoryState::entry_memory_with_caller(&cm).unwrap();
    let place = mem.try_allocate_stack(LayoutData { size: 4, align_log2: 2 }).unwrap();
    assert_eq!(place.alloc_id, 21);
    assert_eq!(mem.write_uninit(place, u64::MAX, 2).unwrap_err().kind, FaultKind::Undefined);
    mem.deallocate_stack(place).unwrap();
    let dead = mem.find(place.alloc_id).unwrap();
    assert!(!dead.live && dead.bytes.is_empty() && dead.align_log2 == 2);
    assert_eq!(mem.alloc_byte_len(place.alloc_id), Some(4));
    assert!(!check_val(
        &Val::Vec {
            ptr: PtrVal { alloc_id: None, offset_bytes: 8, width: IntWidth::Isize },
            cap: ISIZE_MAX_BYTES,
            len: 0
        },
        &Ty::Vec { elem: Box::new(Ty::Int(U8)) },
        true,
    ));
    mem.deallocate_stack(MemPlace { alloc_id: 20, offset: 0 }).unwrap();
    let dead_caller = mem.extract_caller_memory(&cm);
    assert!(!dead_caller.allocations[0].live && dead_caller.allocations[0].bytes == caller_bytes);
}
