// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema v5 Profile v2 layout and byte codecs for structs, payload enums,
//! recursive ADTs, arrays, `Vec`, `Box`, and addressable `Option` payloads,
//! aligned with `Trusted.MirSemantics.{Layout,Bytes,Enum}` up to the host
//! bounds `MAX_HOST_ALLOC_BYTES`, `MAX_HOST_ZST_ARRAY_ELEMS`, and
//! `MAX_HOST_DECODE_NODES`.

use alloc::{boxed::Box, collections::BTreeSet, vec, vec::Vec};

use super::{
    HOST_ZST_ARRAY_LIMIT_MSG, ISIZE_MAX_BYTES, LayoutData, MAX_HOST_ALLOC_BYTES,
    MAX_HOST_ZST_ARRAY_ELEMS, TargetEndian, charge_decode_nodes, decode_uint,
    decode_val_with_budget, encode_uint, encode_val, init_alloc_bytes, init_bytes, int_layout,
    layout_of_ty, offset_is_aligned, read_ptr_prov,
};
use crate::{
    ir::{AdtEnumLayout, AdtTagEncoding, IntWidth, StructTy, Ty},
    value::{AllocByte, FaultDetail, PtrVal, Val, find_discr_variant, tag_bits_to_discr_bits},
};

/// Upper size bound for well-formed structs and payload enums (`2^61` bytes).
pub const STRUCT_SIZE_BOUND: u64 = 1u64 << 61;
/// Byte offsets and `Option<Vec<T>>::None` niche for a Profile v2 `Vec` handle.
pub const VEC_CAP_OFFSET_V2: usize = 0;
pub const VEC_PTR_OFFSET_V2: usize = 8;
pub const VEC_LEN_OFFSET_V2: usize = 16;
pub const VEC_NONE_NICHE_V2: u64 = u64::MAX;

fn unsup(m: &'static str) -> FaultDetail {
    FaultDetail::unsupported(m)
}
fn req(ok: bool, m: &'static str) -> Result<(), FaultDetail> {
    ok.then_some(()).ok_or_else(|| unsup(m))
}
fn opt_some(v: Option<Val>) -> Option<Val> {
    v.map(|x| Val::OptionVal(Some(Box::new(x))))
}
fn enc_u64(e: TargetEndian, v: u64, prov: Option<u64>) -> Vec<AllocByte> {
    init_alloc_bytes(encode_uint(e, 8, u128::from(v)), prov)
}
fn enc_pad(e: TargetEndian, w: u64, total: usize) -> Vec<AllocByte> {
    let mut b = enc_u64(e, w, None);
    b.resize(total, AllocByte::Uninit);
    b
}
fn dec_u64(e: TargetEndian, bs: &[AllocByte]) -> Option<u64> {
    init_bytes(bs).map(|r| decode_uint(e, &r) as u64)
}
fn dec_ptr(e: TargetEndian, bs: &[AllocByte]) -> Option<PtrVal> {
    let (alloc_id, offset_bytes) = (read_ptr_prov(bs)?, dec_u64(e, bs)?);
    Some(PtrVal { alloc_id, offset_bytes, width: IntWidth::Isize })
}
fn is_null(p: &PtrVal) -> bool {
    p.alloc_id.is_none() && p.offset_bytes == 0
}

fn span_disj(a: (u64, u64), rest: &[(u64, u64)]) -> bool {
    rest.iter().all(|&b| a.1 == 0 || b.1 == 0 || a.0 + a.1 <= b.0 || b.0 + b.1 <= a.0)
}
fn spans_disj(sp: &[(u64, u64)]) -> bool {
    sp.iter().enumerate().all(|(i, &a)| span_disj(a, &sp[i + 1..]))
}
const fn adt_tagged(enc: AdtTagEncoding, i: usize) -> bool {
    !matches!(enc, AdtTagEncoding::Single)
        && !matches!(enc, AdtTagEncoding::Niche { untagged, .. } if i == untagged as usize)
}

fn adt_head_wf(l: &AdtEnumLayout, n: usize) -> bool {
    let (sz, mut seen, tm) = (l.size as u64, BTreeSet::new(), l.tag.width.mask());
    let base = n > 0
        && l.discriminants.len() == n
        && sz < STRUCT_SIZE_BOUND
        && l.align_log2 <= 29
        && offset_is_aligned(sz, l.align_log2)
        && l.discriminants.iter().all(|&d| d <= l.discr.width.mask() && seen.insert(d));
    let te = (l.tag_offset as u64).checked_add(l.tag.width.byte_size() as u64);
    let tf = te.is_some_and(|e| e <= sz) && l.tag_valid_start <= tm && l.tag_valid_end <= tm;
    let ds = &l.discriminants;
    base && match l.encoding {
        AdtTagEncoding::Single => {
            l.tag_valid_start < n as u128 && l.tag_valid_start == l.tag_valid_end
        }
        AdtTagEncoding::Direct => {
            tf && ds.iter().all(|&d| tag_bits_to_discr_bits(l.tag, l.discr.width, d & tm) == d)
        }
        AdtTagEncoding::Niche { untagged, first, last, start } => {
            tf && (untagged as usize) < n
                && first <= last
                && (last as usize) < n
                && start <= tm
                && u128::from(last - first) <= tm
                && ds.iter().enumerate().all(|(i, &d)| d == i as u128)
        }
    }
}

fn struct_spans(s: &StructTy) -> Option<Vec<(u64, u64)>> {
    let (sz, al) = (s.layout.size as u64, s.layout.align_log2);
    (s.layout.field_offsets.len() == s.fields.len()).then_some(())?;
    s.layout
        .field_offsets
        .iter()
        .zip(&s.fields)
        .map(|(&off, f)| {
            let (fl, o) = (layout_of_ty(f, true)?, off as u64);
            let ok = o.checked_add(fl.size)? <= sz
                && fl.align_log2 <= al
                && offset_is_aligned(o, fl.align_log2);
            ok.then_some((o, fl.size))
        })
        .collect()
}

pub(super) fn layout_of_ty_v2(ty: &Ty) -> Option<LayoutData> {
    let pl = |pt: &Ty| LayoutData { size: if pt.is_unsized() { 16 } else { 8 }, align_log2: 3 };
    match ty {
        Ty::Array { elem, len } => {
            let el = layout_of_ty(elem, true)?;
            Some(LayoutData { size: len.checked_mul(el.size)?, align_log2: el.align_log2 })
        }
        Ty::Struct(s) => {
            let (sz, al) = (s.layout.size as u64, s.layout.align_log2);
            let ok = sz < STRUCT_SIZE_BOUND && al <= 29 && offset_is_aligned(sz, al);
            (ok && spans_disj(&struct_spans(s)?)).then_some(LayoutData { size: sz, align_log2: al })
        }
        Ty::Box { pointee } => Some(pl(pointee)),
        Ty::Vec { .. } => Some(LayoutData { size: 24, align_log2: 3 }),
        Ty::Option { elem } => match &**elem {
            Ty::Box { pointee } => Some(pl(pointee)),
            Ty::Vec { .. } => Some(LayoutData { size: 24, align_log2: 3 }),
            Ty::Bool | Ty::Unit => Some(LayoutData { size: 1, align_log2: 0 }),
            Ty::Int(ity) => {
                let l = int_layout(ity.width);
                Some(LayoutData { size: (1u64 << l.align_log2) + l.size, align_log2: l.align_log2 })
            }
            _ => None,
        },
        Ty::RecAdt { defn, .. } => layout_of_ty(defn, true),
        Ty::AdtEnum(a) => {
            let l = &a.layout;
            let tsz = if matches!(l.encoding, AdtTagEncoding::Single) {
                0
            } else {
                l.tag.width.byte_size()
            };
            let ts = (l.tag_offset as u64, tsz as u64);
            let ok = adt_head_wf(l, a.variants.len())
                && a.variants.iter().enumerate().all(|(i, v)| {
                    let Ty::Struct(sv) = v else { return false };
                    let other = matches!(l.encoding, AdtTagEncoding::Single)
                        && i as u128 != l.tag_valid_start;
                    sv.layout.size == l.size
                        && sv.layout.align_log2 == l.align_log2
                        && (!other || sv.fields.iter().any(|f| matches!(f, Ty::Never)))
                        && struct_spans(sv).is_some_and(|sp| {
                            spans_disj(&sp) && (!adt_tagged(l.encoding, i) || span_disj(ts, &sp))
                        })
                });
            ok.then_some(LayoutData { size: l.size as u64, align_log2: l.align_log2 })
        }
        _ => None,
    }
}

fn adt_decode_var(
    e: TargetEndian,
    l: &AdtEnumLayout,
    bs: &[AllocByte],
) -> Result<Option<usize>, FaultDetail> {
    if matches!(l.encoding, AdtTagEncoding::Single) {
        return Ok(usize::try_from(l.tag_valid_start).ok());
    }
    let tb = &bs[l.tag_offset..l.tag_offset + l.tag.width.byte_size()];
    let Some(raw) = init_bytes(tb) else { return Ok(None) };
    if tb.iter().any(|b| matches!(b, AllocByte::Init { prov: Some(_), .. })) {
        return match (read_ptr_prov(tb), l.encoding) {
            (Some(Some(_)), AdtTagEncoding::Niche { untagged, first, last, start })
                if l.tag.width == IntWidth::Isize && start == 0 && first == last =>
            {
                Ok(Some(untagged as usize))
            }
            _ => Err(unsup("unsupported provenance in AdtEnum tag")),
        };
    }
    let tag = decode_uint(e, &raw);
    let in_r = if l.tag_valid_start <= l.tag_valid_end {
        l.tag_valid_start <= tag && tag <= l.tag_valid_end
    } else {
        l.tag_valid_start <= tag || tag <= l.tag_valid_end
    };
    match l.encoding {
        AdtTagEncoding::Niche { untagged, first, last, start } => {
            let rel = tag.wrapping_sub(start) & l.tag.width.mask();
            if rel <= u128::from(last - first) {
                let v = first as usize + rel as usize;
                Ok((v != untagged as usize).then_some(v))
            } else {
                Ok(in_r.then_some(untagged as usize))
            }
        }
        _ => {
            let d = tag_bits_to_discr_bits(l.tag, l.discr.width, tag);
            Ok(in_r.then(|| find_discr_variant(d, &l.discriminants)).flatten())
        }
    }
}

pub(super) fn encode_val_v2(
    e: TargetEndian,
    ty: &Ty,
    val: &Val,
) -> Result<Option<Vec<AllocByte>>, FaultDetail> {
    let out = match (ty, val) {
        (Ty::Box { pointee }, Val::BoxPtr { ptr, len: None }) => {
            req(!pointee.is_unsized(), "thin Box for unsized pointee")?;
            enc_u64(e, ptr.offset_bytes, ptr.alloc_id)
        }
        (Ty::Box { pointee }, Val::BoxPtr { ptr, len: Some(len) })
            if matches!(**pointee, Ty::Slice { .. }) =>
        {
            [enc_u64(e, ptr.offset_bytes, ptr.alloc_id), enc_u64(e, *len, None)].concat()
        }
        (Ty::Vec { .. }, Val::Vec { ptr, cap, len }) => {
            req(*cap < ISIZE_MAX_BYTES, "Vec cap exceeds isize::MAX")?;
            let (c, p) = (enc_u64(e, *cap, None), enc_u64(e, ptr.offset_bytes, ptr.alloc_id));
            [c, p, enc_u64(e, *len, None)].concat()
        }
        (Ty::Array { elem, len }, Val::Array(vs)) => {
            let el = layout_of_ty(elem, true).ok_or_else(|| unsup("array codec"))?;
            req(vs.len() as u64 == *len, "array codec")?;
            let total = len.checked_mul(el.size).ok_or_else(|| unsup("array byte len overflow"))?;
            if total > MAX_HOST_ALLOC_BYTES {
                return Err(unsup("allocation exceeds evaluator host byte limit"));
            }
            if el.size == 0 && *len > MAX_HOST_ZST_ARRAY_ELEMS {
                return Err(unsup(HOST_ZST_ARRAY_LIMIT_MSG));
            }
            let mut b = Vec::new();
            for v in vs {
                b.extend(encode_val(e, elem, v, true)?);
            }
            b
        }
        (Ty::Option { elem }, Val::OptionVal(opt)) => match (&**elem, opt.as_deref()) {
            (Ty::Box { pointee }, None) => enc_pad(e, 0, if pointee.is_unsized() { 16 } else { 8 }),
            (Ty::Box { .. }, Some(Val::BoxPtr { ptr, .. })) if is_null(ptr) => {
                return Err(unsup("Option<Box>::Some null"));
            }
            (Ty::Box { .. }, Some(v @ Val::BoxPtr { .. }))
            | (Ty::Vec { .. }, Some(v @ Val::Vec { .. })) => encode_val(e, elem, v, true)?,
            (Ty::Vec { .. }, None) => enc_pad(e, VEC_NONE_NICHE_V2, 24),
            (Ty::Bool, ov) => {
                let byte = ov.map_or(2, |v| u8::from(matches!(v, Val::Bool(true))));
                vec![AllocByte::Init { byte, prov: None }]
            }
            (Ty::Unit, ov) => vec![AllocByte::Init { byte: u8::from(ov.is_some()), prov: None }],
            (Ty::Int(ity), ov) => {
                let (l, tb) = (int_layout(ity.width), 1usize << int_layout(ity.width).align_log2);
                let mut b = init_alloc_bytes(encode_uint(e, tb, u128::from(ov.is_some())), None);
                match ov {
                    None => b.resize(tb + l.size as usize, AllocByte::Uninit),
                    Some(iv) => b.extend(encode_val(e, elem, iv, true)?),
                }
                b
            }
            _ => return Err(unsup("unsupported Option encoding")),
        },
        (Ty::Struct(s), Val::Tuple(vs)) => {
            req(layout_of_ty(ty, true).is_some() && vs.len() == s.fields.len(), "invalid struct")?;
            if s.layout.size as u64 > MAX_HOST_ALLOC_BYTES {
                return Err(unsup("allocation exceeds evaluator host byte limit"));
            }
            let mut buf = vec![AllocByte::Uninit; s.layout.size];
            for ((&off, f), v) in s.layout.field_offsets.iter().zip(&s.fields).zip(vs) {
                let bs = encode_val(e, f, v, true)?;
                let end = off.checked_add(bs.len()).filter(|&n| n <= buf.len());
                buf[off..end.ok_or_else(|| unsup("field oob"))?].copy_from_slice(&bs);
            }
            buf
        }
        (Ty::RecAdt { defn, .. }, v) => encode_val(e, defn, v, true)?,
        (Ty::AdtEnum(a), Val::AdtVal { variant: v, payload }) => {
            req(layout_of_ty(ty, true).is_some(), "AdtEnum layout")?;
            let vty = a.variants.get(*v).ok_or_else(|| unsup("AdtEnum variant oob"))?;
            let (mut buf, l) = (encode_val(e, vty, payload, true)?, &a.layout);
            if adt_tagged(l.encoding, *v) {
                let m = l.tag.width.mask();
                let tag = match l.encoding {
                    AdtTagEncoding::Direct => l.discriminants.get(*v).map(|&d| d & m),
                    AdtTagEncoding::Niche { untagged, first, last, start }
                        if *v != untagged as usize
                            && (first as usize..=last as usize).contains(v) =>
                    {
                        Some(u128::from((*v - first as usize) as u32).wrapping_add(start) & m)
                    }
                    _ => None,
                };
                let t = tag.ok_or_else(|| unsup("tag"))?;
                let tb = init_alloc_bytes(encode_uint(e, l.tag.width.byte_size(), t), None);
                let end = l.tag_offset.checked_add(tb.len()).filter(|&n| n <= buf.len());
                buf[l.tag_offset..end.ok_or_else(|| unsup("tag oob"))?].copy_from_slice(&tb);
            }
            req(adt_decode_var(e, l, &buf)? == Some(*v), "AdtEnum tag mismatch")?;
            buf
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}

fn dec_all<'a>(
    e: TargetEndian,
    items: impl Iterator<Item = (&'a Ty, &'a [AllocByte])>,
    budget: &mut u64,
) -> Result<Option<Vec<Val>>, FaultDetail> {
    let (mut out, mut none) = (Vec::new(), false);
    for (ty, sl) in items {
        match decode_val_with_budget(e, ty, sl, true, budget)? {
            Some(v) if !none => out.push(v),
            Some(_) => {}
            None => none = true,
        }
    }
    Ok((!none).then_some(out))
}

pub(super) fn decode_val_v2(
    e: TargetEndian,
    ty: &Ty,
    bs: &[AllocByte],
    budget: &mut u64,
) -> Result<Option<Option<Val>>, FaultDetail> {
    let dec = match ty {
        Ty::Box { pointee } if pointee.is_unsized() => {
            req(matches!(**pointee, Ty::Slice { .. }) && bs.len() == 16, "wide Box codec")?;
            let (p, l) = (dec_ptr(e, &bs[..8]), dec_u64(e, &bs[8..]));
            p.zip(l).map(|(ptr, len)| Val::BoxPtr { ptr, len: Some(len) })
        }
        Ty::Box { .. } => {
            req(bs.len() == 8, "thin Box codec")?;
            dec_ptr(e, bs).map(|ptr| Val::BoxPtr { ptr, len: None })
        }
        Ty::Vec { .. } => {
            req(bs.len() == 24, "Vec byte len")?;
            let (c, p, l) = (dec_u64(e, &bs[..8]), dec_ptr(e, &bs[8..16]), dec_u64(e, &bs[16..24]));
            c.filter(|&cap| cap < ISIZE_MAX_BYTES)
                .and_then(|cap| Some(Val::Vec { ptr: p?, cap, len: l? }))
        }
        Ty::Option { elem } => match &**elem {
            Ty::Box { pointee } => {
                req(bs.len() == if pointee.is_unsized() { 16 } else { 8 }, "Option<Box> len")?;
                if bs[..8].iter().all(|b| matches!(b, AllocByte::Init { byte: 0, prov: None })) {
                    return Ok(Some(Some(Val::OptionVal(None))));
                }
                match decode_val_with_budget(e, elem, bs, true, budget)? {
                    Some(Val::BoxPtr { ptr, .. }) if is_null(&ptr) => None,
                    other => opt_some(other),
                }
            }
            Ty::Vec { .. } => {
                req(bs.len() == 24, "Option<Vec> len")?;
                match dec_u64(e, &bs[..8]) {
                    None => None,
                    Some(VEC_NONE_NICHE_V2) => Some(Val::OptionVal(None)),
                    Some(_) => opt_some(decode_val_with_budget(e, elem, bs, true, budget)?),
                }
            }
            Ty::Bool | Ty::Unit => {
                req(bs.len() == 1, "Option tag len")?;
                match (&**elem, init_bytes(bs).as_deref()) {
                    (Ty::Bool, Some([b @ (0 | 1)])) => {
                        charge_decode_nodes(budget, 1)?;
                        opt_some(Some(Val::Bool(*b == 1)))
                    }
                    (Ty::Bool, Some([2])) | (Ty::Unit, Some([0])) => Some(Val::OptionVal(None)),
                    (Ty::Unit, Some([1])) => {
                        charge_decode_nodes(budget, 1)?;
                        opt_some(Some(Val::Unit))
                    }
                    _ => None,
                }
            }
            Ty::Int(ity) => {
                let (l, tb) = (int_layout(ity.width), 1usize << int_layout(ity.width).align_log2);
                req(bs.len() == tb + l.size as usize, "Option<int> len")?;
                match init_bytes(&bs[..tb]).map(|r| decode_uint(e, &r)) {
                    Some(0) => Some(Val::OptionVal(None)),
                    Some(1) => opt_some(decode_val_with_budget(e, elem, &bs[tb..], true, budget)?),
                    _ => None,
                }
            }
            _ => return Err(unsup("Option inner not addressable")),
        },
        Ty::Array { elem, len } => {
            let el = layout_of_ty(elem, true).ok_or_else(|| unsup("array elem layout"))?;
            req(len.checked_mul(el.size) == Some(bs.len() as u64), "array byte len")?;
            if el.size == 0 {
                if *len == 0 {
                    return Ok(Some(Some(Val::Array(Vec::new()))));
                }
                let before = *budget;
                let Some(v0) = decode_val_with_budget(e, elem, &[], true, budget)? else {
                    return Ok(Some(None));
                };
                let elem_nodes = before.saturating_sub(*budget).max(1);
                if *len > MAX_HOST_ZST_ARRAY_ELEMS {
                    return Err(unsup(HOST_ZST_ARRAY_LIMIT_MSG));
                }
                charge_decode_nodes(budget, (*len - 1).saturating_mul(elem_nodes))?;
                let n = usize::try_from(*len).map_err(|_| unsup("array len"))?;
                return Ok(Some(Some(Val::Array(vec![v0; n]))));
            }
            let (n, st) =
                (usize::try_from(*len).map_err(|_| unsup("array len"))?, el.size as usize);
            dec_all(e, (0..n).map(|i| (&**elem, &bs[i * st..(i + 1) * st])), budget)?
                .map(Val::Array)
        }
        Ty::Struct(s) => {
            let lay = layout_of_ty(ty, true).ok_or_else(|| unsup("struct layout"))?;
            req(bs.len() as u64 == lay.size, "struct byte len")?;
            let it = s.layout.field_offsets.iter().zip(&s.fields).map(|(&off, f)| {
                let fl = layout_of_ty(f, true).expect("validated struct field layout");
                (f, &bs[off..off + fl.size as usize])
            });
            dec_all(e, it, budget)?.map(Val::Tuple)
        }
        Ty::RecAdt { defn, .. } => decode_val_with_budget(e, defn, bs, true, budget)?,
        Ty::RecSelf { .. } => return Err(unsup("inline RecSelf")),
        Ty::AdtEnum(a) => {
            let lay = layout_of_ty(ty, true).ok_or_else(|| unsup("AdtEnum layout"))?;
            req(bs.len() as u64 == lay.size, "AdtEnum byte len")?;
            let Some(i) = adt_decode_var(e, &a.layout, bs)? else { return Ok(Some(None)) };
            let vty = a.variants.get(i).ok_or_else(|| unsup("variant oob"))?;
            decode_val_with_budget(e, vty, bs, true, budget)?
                .map(|p| Val::AdtVal { variant: i, payload: Box::new(p) })
        }
        _ => return Ok(None),
    };
    Ok(Some(dec))
}
