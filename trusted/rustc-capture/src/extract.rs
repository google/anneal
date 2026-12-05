// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Direct translation of the admitted MIR syntax: the Profile v1 scalar
//! fragment plus the Profile v2 borrowed-slice and raw-pointer fragment
//! (single-level references and raw pointers, `Deref`/`Field` place
//! projections, and the closed [`ir::CoreCallOp`] call table). Unsupported
//! variants remain errors; this adapter performs no control-flow or expression
//! simplification.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::ops::ControlFlow;
use rustc_abi::{
    BackendRepr, Endian, ExternAbi, FieldIdx, FieldsShape, HasDataLayout, Integer, Primitive,
    Scalar, Size, TagEncoding, VariantIdx, Variants,
};
use rustc_ast::Mutability;
use rustc_hir as hir;
use rustc_hir::attrs::{InlineAttr, OptimizeAttr};
use rustc_hir::def::DefKind;
use rustc_hir::intravisit;
use rustc_middle::middle::codegen_fn_attrs::{
    CodegenFnAttrFlags, CodegenFnAttrs, SanitizerFnAttrs,
};
use rustc_middle::mir::interpret::{AllocRange, Allocation, GlobalAlloc, Provenance};
use rustc_middle::mir::{self, MirPhase, RuntimePhase};
use rustc_middle::ty::trait_def::{ImplRestrictionKind, TraitSpecializationKind};
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::{DefId, LocalDefId};
use sha2::{Digest, Sha256};

use crate::ctfe;
use crate::ir::{self, ConstLit, IntTy, IntWidth};

pub type Result<T> = std::result::Result<T, String>;

/// Decode a `TyKind::Int` or `TyKind::Uint` into [`IntTy`], preserving pointer-
/// sized `isize`/`usize` (`bit_width() == None`) as [`IntWidth::Isize`] on the
/// separately checked 64-bit target and mapping 8..=128-bit integers 1-to-1.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ast_ir/src/lib.rs#L58-L67
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ast_ir/src/lib.rs#L134-L143
fn int_ty(t: ty::Ty<'_>) -> Result<IntTy> {
    let (bit_width, signed) = match *t.kind() {
        ty::Uint(u) => (u.bit_width(), false),
        ty::Int(i) => (i.bit_width(), true),
        _ => return Err(format!("expected integer type, got {t:?}")),
    };
    let width = match bit_width {
        None => IntWidth::Isize,
        Some(8) => IntWidth::I8,
        Some(16) => IntWidth::I16,
        Some(32) => IntWidth::I32,
        Some(64) => IntWidth::I64,
        Some(128) => IntWidth::I128,
        Some(bits) => {
            return Err(format!("unsupported integer width {bits}"));
        }
    };
    Ok(IntTy { width, signed })
}

/// Extract the in-memory tag representation of a fieldless enum from `rustc`'s
/// monomorphized `Variants` layout (`Empty`, `Single { index }`, `Multiple`
/// where "each variant comes with a *discriminant* ... encoded as a *tag* on
/// the machine").
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1937-L1952
///
/// The tag representation alone fixes the layout that
/// `Trusted.MirSemantics.layoutOfTy` assigns the enum: `ZeroSized` is size 0
/// with alignment 1, and `Scalar(w)` is `intLayout w`, whose size and
/// alignment both equal `w`'s byte width. `#[repr(align(N))]` can raise the
/// enum's own `LayoutData` size and alignment above its tag's ("pub align:
/// AbiAlign, pub size: Size,"), which would change pointer stride and access
/// alignment under Profile v2. So the computed `layout.size` and
/// `layout.align.abi` must equal those values exactly; any other layout is
/// refused rather than modeled with the tag's layout.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L2133-L2134
fn enum_tag_repr<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    variant_count: usize,
) -> Result<ir::EnumTagRepr> {
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute enum layout for {t:?}: {err}"))?;
    match &layout.variants {
        Variants::Empty => Err(format!(
            "uninhabited zero-variant enums are unsupported: {t:?}"
        )),
        Variants::Single { index } => {
            if index.as_usize() == 0
                && layout.size.bytes() == 0
                && layout.align.abi.bytes() == 1
                && variant_count == 1
            {
                Ok(ir::EnumTagRepr::ZeroSized)
            } else {
                Err(format!(
                    "non-zero-sized or over-aligned single-variant enum \
                     representations are unsupported (size {}, align {}): {t:?}",
                    layout.size.bytes(),
                    layout.align.abi.bytes(),
                ))
            }
        }
        Variants::Multiple {
            tag,
            tag_encoding: TagEncoding::Direct,
            tag_field,
            ..
        } if tag_field.as_usize() == 0 => match tag.primitive() {
            Primitive::Int(integer, signed) => {
                let width = match integer {
                    Integer::I8 => IntWidth::I8,
                    Integer::I16 => IntWidth::I16,
                    Integer::I32 => IntWidth::I32,
                    Integer::I64 => IntWidth::I64,
                    Integer::I128 => IntWidth::I128,
                };
                let tag_bytes = integer.size().bytes();
                if layout.size.bytes() != tag_bytes || layout.align.abi.bytes() != tag_bytes {
                    return Err(format!(
                        "enum layout (size {}, align {}) differs from its {tag_bytes}-byte \
                         tag; over-aligned enum representations are unsupported: {t:?}",
                        layout.size.bytes(),
                        layout.align.abi.bytes(),
                    ));
                }
                Ok(ir::EnumTagRepr::Scalar(IntTy { width, signed }))
            }
            other => Err(format!("non-integer enum tag primitive {other:?}: {t:?}")),
        },
        other => Err(format!("unsupported enum variant layout {other:?}: {t:?}")),
    }
}

/// Cross-check `rustc`'s monomorphized layout for an addressable Profile v2
/// `core::option::Option<T>` (either a supported scalar/unit/int payload where
/// `elem.is_sized_no_ref() && elem.is_option_payload_supported_v2()` or a
/// niche-encoded owned handle `Box<T>`, `Box<[T]>`, or `Vec<T>`) against the
/// exact size, alignment, tag encoding, tag offset, payload offset, and
/// variant discriminants assumed by `Trusted.MirSemantics.{Layout,Bytes,Step}`.
fn verify_addressable_option_layout<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    elem: &ir::Ty,
) -> Result<()> {
    let opt_ty = ir::Ty::Option {
        elem: Box::new(elem.clone()),
    };
    let Some((expected_size, expected_align_log2)) = opt_ty.v2_layout() else {
        return Err(format!("addressable Option lacks a Profile v2 layout: {t:?}"));
    };
    let expected_align = 1u64
        .checked_shl(expected_align_log2)
        .ok_or_else(|| format!("Option alignment shift overflow for {t:?}"))?;
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute Option layout for {t:?}: {err}"))?;
    if layout.size.bytes() != expected_size as u64 || layout.align.abi.bytes() != expected_align {
        return Err(format!(
            "Option layout (size {}, align {}) disagrees with modeled Profile v2 layout \
             (size {expected_size}, align {expected_align}): {t:?}",
            layout.size.bytes(),
            layout.align.abi.bytes(),
        ));
    }
    let discrs: Vec<(usize, u128)> = adt
        .discriminants(tcx)
        .map(|(v, d)| (v.as_usize(), d.val))
        .collect();
    if discrs != [(0, 0), (1, 1)] {
        return Err(format!(
            "Option discriminants {discrs:?} disagree with modeled (None=0, Some=1): {t:?}"
        ));
    }
    let Variants::Multiple {
        tag,
        tag_encoding,
        tag_field,
        variants,
        ..
    } = &layout.variants
    else {
        return Err(format!(
            "Option layout is not Variants::Multiple ({:?}): {t:?}",
            layout.variants
        ));
    };
    let tag_offset = layout.fields.offset(tag_field.as_usize()).bytes();
    if tag_field.as_usize() != 0 || tag_offset != 0 {
        return Err(format!(
            "Option tag is not at field 0 offset 0 (tag_field={}, offset={tag_offset}): {t:?}",
            tag_field.as_usize(),
        ));
    }
    let dl = tcx.data_layout();
    let tag_bytes = tag.size(dl).bytes();
    let some_variant = variants
        .get(VariantIdx::from_usize(1))
        .ok_or_else(|| format!("Option layout missing Some variant 1: {t:?}"))?;
    match elem {
        ir::Ty::Bool => {
            let TagEncoding::Niche {
                untagged_variant,
                niche_variants,
                niche_start,
            } = tag_encoding
            else {
                return Err(format!(
                    "Option<bool> layout is not niche-encoded ({tag_encoding:?}): {t:?}"
                ));
            };
            if untagged_variant.as_usize() != 1
                || niche_variants.start.as_usize() != 0
                || niche_variants.last.as_usize() != 0
                || *niche_start != 2
                || tag_bytes != 1
                || some_variant
                    .field_offsets
                    .get(FieldIdx::from_usize(0))
                    .copied()
                    .map(Size::bytes)
                    != Some(0)
            {
                return Err(format!(
                    "Option<bool> niche layout disagrees with modeled (None=2, Some=0/1): {t:?}"
                ));
            }
        }
        ir::Ty::Unit => {
            if !matches!(tag_encoding, TagEncoding::Direct) || tag_bytes != 1 {
                return Err(format!(
                    "Option<()> layout disagrees with modeled 1-byte direct tag: {t:?}"
                ));
            }
        }
        ir::Ty::Int(_) => {
            let (inner_size, _) = elem
                .v2_layout()
                .ok_or_else(|| format!("Option payload lacks Profile v2 layout: {t:?}"))?;
            if !matches!(tag_encoding, TagEncoding::Direct)
                || tag_bytes != expected_align
                || some_variant
                    .field_offsets
                    .get(FieldIdx::from_usize(0))
                    .copied()
                    .map(Size::bytes)
                    != Some(expected_align)
                || layout.size.bytes() != expected_align + inner_size as u64
            {
                return Err(format!(
                    "Option<int> direct layout disagrees with modeled \
                     (tag_size={expected_align}, payload_offset={expected_align}): {t:?}"
                ));
            }
        }
        ir::Ty::Box { .. } | ir::Ty::Vec { .. } => {
            let kind = match elem {
                ir::Ty::Box { .. } => ir::OptionHandleNicheKind::Box,
                ir::Ty::Vec { .. } => ir::OptionHandleNicheKind::Vec,
                _ => unreachable!(),
            };
            let TagEncoding::Niche {
                untagged_variant,
                niche_variants,
                niche_start,
            } = tag_encoding
            else {
                return Err(format!(
                    "Option<{kind:?}> layout is not niche-encoded ({tag_encoding:?}): {t:?}"
                ));
            };
            let some_payload_offset = some_variant
                .field_offsets
                .get(FieldIdx::from_usize(0))
                .copied()
                .map(Size::bytes);
            ir::check_niche_option_handle_layout(
                kind,
                tag_bytes,
                tag_offset,
                untagged_variant.as_usize(),
                (niche_variants.start.as_usize(), niche_variants.last.as_usize()),
                *niche_start,
                some_payload_offset,
            )
            .map_err(|reason| format!("{reason}: {t:?}"))?;
        }
        other => {
            return Err(format!(
                "unexpected addressable Option payload {other:?} in {t:?}"
            ));
        }
    }
    Ok(())
}

/// The type grammar is `TyKind` at the pinned compiler revision:
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs
///
/// Enum values in the owned syntax carry raw tag bits. The table below records
/// the compiler's `Discr` ("Bit representation of the discriminant (e.g.,
/// `-1i8` is `0xFF_u128`)") and layout tag representation separately because
/// MIR warns: "the value of the discriminant is not the same thing as the
/// variant index."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L35-L39
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1433-L1443
pub fn ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<ir::Ty> {
    ty_in(tcx, t, &mut Vec::new())
}

/// A crate-local struct or payload enum whose translation is in progress, and
/// whether a recursive occurrence of it has been emitted as
/// [`ir::Ty::RecSelf`].
struct RecVisit {
    did: DefId,
    back_edge: bool,
}

/// [`ty`] with the crate-local structs currently being translated in
/// `visiting`, innermost last. A struct can reach itself only through a
/// pointer or an owning `Box`/`Vec` handle, and [`struct_ty`] refuses
/// reference and raw-pointer fields before recursing. A `Box` or `Vec` whose
/// pointee is the innermost struct in `visiting` becomes the back edge
/// [`ir::Ty::RecSelf`] ([`handle_pointee_ty`]), and that struct is emitted as
/// the closed [`ir::Ty::RecAdt`], the same term wherever the struct occurs.
/// Every other re-entry of a struct in `visiting` fails closed: inline
/// recursion (which `rustc` rejects with `E0072`), recursion through any
/// other type constructor (such as `Box<[Self]>`), and mutual recursion.
fn ty_in<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    // Every admitted value must fit the owned scalar representation. Rejecting
    // a type is deliberate: replacing a pointer, payload, or unmodeled
    // aggregate with a machine word would assign semantics the proof model does
    // not provide.
    match *t.kind() {
        ty::Bool => Ok(ir::Ty::Bool),
        ty::Char => Ok(ir::Ty::Char),
        ty::Str => Ok(ir::Ty::Str),
        ty::Never => Ok(ir::Ty::Never),
        ty::Dynamic(preds, ..) => {
            let info = dyn_trait_info(tcx, preds, visiting)?;
            Ok(ir::Ty::DynTrait { trait_id: info.trait_id })
        }
        ty::Tuple(elements) if elements.is_empty() => Ok(ir::Ty::Unit),
        // `BinOp::{Add,Sub,Mul}WithOverflow` "returns `(T, bool)` of both the
        // wrapped result and a bool indicating whether it overflowed", which is
        // the sole non-empty tuple type `Trusted.MirSemantics.isOverflowPairTy`
        // executes; every other non-empty tuple remains refused.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1626-L1642
        ty::Tuple(elements) if elements.len() == 2 => {
            if let (Ok(ir::Ty::Int(ity)), Ok(ir::Ty::Bool)) =
                (ty_in(tcx, elements[0], visiting), ty_in(tcx, elements[1], visiting))
            {
                Ok(ir::Ty::OverflowPair(ity))
            } else {
                let mut fields = Vec::with_capacity(elements.len());
                for elem in elements {
                    let ft = ty_in(tcx, elem, visiting)?;
                    if !ft.is_sized() {
                        return Err(format!("unsized tuple element in {t:?} is unsupported"));
                    }
                    fields.push(ft);
                }
                tuple_ty(tcx, t, fields)
            }
        }
        ty::Tuple(elements) => {
            let mut fields = Vec::with_capacity(elements.len());
            for elem in elements {
                let ft = ty_in(tcx, elem, visiting)?;
                if !ft.is_sized() {
                    return Err(format!("unsized tuple element in {t:?} is unsupported"));
                }
                fields.push(ft);
            }
            tuple_ty(tcx, t, fields)
        }
        ty::Ref(_region, pointee, mutability) => {
            let mutability = match mutability {
                rustc_ast::Mutability::Not => ir::Mutability::Shared,
                rustc_ast::Mutability::Mut => ir::Mutability::Mut,
            };
            Ok(ir::Ty::Ref {
                mutability,
                pointee: Box::new(ty_in(tcx, pointee, visiting)?),
            })
        }
        ty::RawPtr(pointee, mutability) => {
            let mutability = match mutability {
                rustc_ast::Mutability::Not => ir::Mutability::Shared,
                rustc_ast::Mutability::Mut => ir::Mutability::Mut,
            };
            Ok(ir::Ty::RawPtr {
                mutability,
                pointee: Box::new(ty_in(tcx, pointee, visiting)?),
            })
        }
        ty::Slice(elem) => {
            let elem_ty = ty_in(tcx, elem, visiting)?;
            if !elem_ty.is_sized() {
                return Err(format!("unsized slice element in {t:?} is unsupported"));
            }
            Ok(ir::Ty::Slice {
                elem: Box::new(elem_ty),
            })
        }
        ty::Array(elem, len) => {
            let elem_ty = ty_in(tcx, elem, visiting)?;
            if !elem_ty.is_sized() {
                return Err(format!("unsized array element in {t:?} is unsupported"));
            }
            let len_u64 = len
                .try_to_target_usize(tcx)
                .ok_or_else(|| format!("unevaluated or non-usize array length in {t:?}"))?;
            let len_usize = usize::try_from(len_u64)
                .map_err(|_| format!("array length {len_u64} overflows usize in {t:?}"))?;
            Ok(ir::Ty::Array {
                elem: Box::new(elem_ty),
                len: len_usize,
            })
        }
        ty::Uint(_) | ty::Int(_) => Ok(ir::Ty::Int(int_ty(t)?)),
        // `core::cmp::Ordering` ("a lang item only so that `BinOp::Cmp` in MIR
        // can return it") maps to `Trusted.MirAst.MirTy.ordering` before the
        // crate-local fieldless enum arm (`capture.rs` refuses crate-local
        // language items except under `--stdlib-crate`, where
        // `check_local_ordering` validates a local `Ordering`'s shape; any
        // new language-item-keyed arm needs a matching check in
        // `check_stdlib_capability`).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L400-L415
        // `Box<T, A>` is the `owned_box` lang item, a pointer plus an allocator
        // (`library/alloc/src/boxed.rs:227-237`, `rust-lang/rust`
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
        //
        // > #[lang = "owned_box"]
        // > ...
        // > pub struct Box<
        // >     T: ?Sized,
        // >     #[unstable(...)] A: Allocator = Global,
        // > >(Unique<T>, A);
        //
        // (with the `#[unstable]` attribute's arguments elided here).
        // Only `A = Global` is modeled (`Trusted.MirSemantics.AllocContracts`).
        // The lang item alone does not pin the type: under `--stdlib-crate` a
        // crate-local `#[lang = "owned_box"]` item is possible, so the path
        // must also be the sysroot `alloc::boxed::Box`.
        ty::Adt(adt, args)
            if tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OwnedBox)
                && core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::boxed::Box")
                && matches!(args.len(), 1 | 2)
                && args.get(1).is_none_or(|a| {
                    a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty))
                }) =>
        {
            let Some(pointee_ty) = args[0].as_type() else {
                return Err(format!("unsupported Box type argument: {t:?}"));
            };
            Ok(ir::Ty::Box {
                pointee: Box::new(handle_pointee_ty(tcx, pointee_ty, visiting)?),
            })
        }
        // `alloc::vec::Vec<T, A>` (`library/alloc/src/vec/mod.rs:438-441`, at
        // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
        //
        // > pub struct Vec<T, #[unstable(...)] A: Allocator = Global> {
        // >     buf: RawVec<T, A>,
        // >     len: usize,
        // > }
        //
        // (with the `#[unstable]` attribute's arguments elided here).
        // Only `A = Global` and sized `T` are modeled. The field order is not a
        // layout guarantee ("The order of these fields is completely
        // unspecified", `:312-314`), which is why raw pointers to a `Vec` are
        // not admitted (`ir::Ty::is_supported_v2_local`).
        ty::Adt(adt, args)
            if core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::vec::Vec")
                && matches!(args.len(), 1 | 2)
                && args.get(1).is_none_or(|a| {
                    a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty))
                }) =>
        {
            let Some(elem_ty) = args[0].as_type() else {
                return Err(format!("unsupported Vec element type: {t:?}"));
            };
            let elem = handle_pointee_ty(tcx, elem_ty, visiting)?;
            if !elem.is_sized() {
                return Err(format!("unsized Vec element in {t:?} is unsupported"));
            }
            check_vec_layout(tcx, t)?;
            Ok(ir::Ty::Vec {
                elem: Box::new(elem),
            })
        }
        ty::Adt(adt, args)
            if args.is_empty()
                && tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OrderingEnum) =>
        {
            Ok(ir::Ty::Ordering)
        }
        // `core::ops::range::RangeTo<Idx>` (`#[lang = "RangeTo"]`, one field
        // `pub end: Idx`), `RangeFrom<Idx>` (`#[lang = "RangeFrom"]`, one
        // field `pub start: Idx`), and `Range<Idx>` (`#[lang = "Range"]`, two
        // fields `pub start: Idx, pub end: Idx`) keep
        // `MirTy.{rangeTo,rangeFrom,range}` for `Idx = usize` so existing
        // `SliceIndex` contracts stay unchanged. For every other owned-data
        // index type with a Profile v2 layout (`Idx != usize`, such as `u64`,
        // `u32`, `i64`, etc.), lower to a `tcx.layout_of`-verified synthetic
        // `MirTy.struct_` (`StructTy::try_new_synthetic`) so `#[repr(Rust)]`
        // field offsets come directly from `rustc` without extending Ring-0
        // Lean AST/semantics. Non-owned-data or layout-less index types (such
        // as `&u64`, `*const u64`, or `(u8, u16)`) fail closed. They are
        // identified by lang item within the authenticated sysroot `core`
        // crate ([`core_range`]), never by printed path, so a look-alike local
        // struct or enum cannot acquire these range types.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L77-L89
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L192-L201
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L276-L285
        ty::Adt(adt, args)
            if args.len() == 1 && adt.is_struct() && core_range(tcx, adt.did()).is_some() =>
        {
            let range = core_range(tcx, adt.did()).expect("checked above");
            let Some(arg_ty) = args[0].as_type() else {
                return Err(format!("unsupported core ADT argument: {t:?}"));
            };
            let elem = ty_in(tcx, arg_ty, visiting)?;
            if elem == ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: false }) {
                return match range {
                    CoreRange::To => Ok(ir::Ty::RangeTo { elem: Box::new(elem) }),
                    CoreRange::From => Ok(ir::Ty::RangeFrom { elem: Box::new(elem) }),
                    CoreRange::Range => Ok(ir::Ty::Range { elem: Box::new(elem) }),
                };
            }
            if !elem.is_owned_data() || elem.v2_layout().is_none() {
                return Err(format!("unsupported range index type in {t:?}"));
            }
            struct_ty_with_args(
                tcx,
                t,
                adt,
                args,
                StructIdentity::Synthetic(std_adt_key(t)),
                visiting,
            )
        }
        // `core::option::Option<T>` (`#[lang = "Option"]`, variants `None` = 0
        // and `Some(T)` = 1) maps to `MirTy.option` when `T` is sized, pinned
        // to the authenticated sysroot `core` crate ([`is_core_option`]).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L594-L606
        ty::Adt(adt, args)
            if args.len() == 1 && adt.is_enum() && is_core_option(tcx, adt.did()) =>
        {
            let Some(arg_ty) = args[0].as_type() else {
                return Err(format!("unsupported core ADT argument: {t:?}"));
            };
            let elem = ty_in(tcx, arg_ty, visiting)?;
            if !elem.is_sized() {
                return Err(format!("unsized Option payload in {t:?} is unsupported"));
            }
            if matches!(elem, ir::Ty::Box { .. } | ir::Ty::Vec { .. })
                || (elem.is_sized_no_ref() && elem.is_option_payload_supported_v2())
            {
                verify_addressable_option_layout(tcx, t, adt, &elem)?;
            }
            let owned = elem.is_owned_data();
            let option = ir::Ty::Option {
                elem: Box::new(elem),
            };
            // `Option<T>` is `MirTy.option` when the model gives that a
            // layout (`Trusted.MirSemantics.layoutOfTyV2`, mirrored by
            // `ir::Ty::v2_layout`) or `T` is not owned data (such as `&T`,
            // which the `.option` admission then refuses), and otherwise a
            // payload enum with `rustc`'s layout. The choice depends only on
            // `T`, so every occurrence of an `Option<T>` gets the same type.
            if option.v2_layout().is_some() || !owned {
                Ok(option)
            } else {
                adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting)
            }
        }
        // `core::result::Result<T, E>` (variants `Ok(T)` = 0 and `Err(E)` = 1),
        // pinned to the authenticated sysroot `core` crate ([`core_def_path`]),
        // is a payload enum with `rustc`'s layout.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L557-L567
        ty::Adt(adt, args)
            if args.len() == 2
                && adt.is_enum()
                && core_def_path(tcx, adt.did()).as_deref() == Some("core::result::Result") =>
        {
            adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting)
        }
        // `core::ops::ControlFlow<B, C>` (variants `Continue(C)` = 0 and
        // `Break(B)` = 1), the result of `Try::branch` that `?` matches on,
        // pinned to the sysroot `core` crate like `Result`.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/control_flow.rs#L89-L101
        ty::Adt(adt, args)
            if args.len() == 2
                && adt.is_enum()
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::ops::control_flow::ControlFlow") =>
        {
            adt_enum_ty(tcx, t, adt, args, std_adt_id(t), false, visiting)
        }
        // `core::convert::Infallible`, the empty enum in `?`'s residuals
        // `Result<Infallible, E>` and `Option<Infallible>`, has no values, as
        // `!` has none.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/convert/mod.rs#L930
        ty::Adt(adt, args)
            if args.is_empty()
                && adt.is_enum()
                && adt.variants().is_empty()
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::convert::Infallible") =>
        {
            Ok(ir::Ty::Never)
        }
        // `core::ptr::metadata::DynMetadata<dyn Trait>`
        // (`#[lang = "dyn_metadata"]`), modeled by symbolic vtable token
        // `MirTy.dynMetadata trait_id` with verified 8-byte / 8-aligned layout.
        ty::Adt(adt, args)
            if args.len() == 1
                && tcx.is_lang_item(adt.did(), rustc_hir::LangItem::DynMetadata)
                && core_def_path(tcx, adt.did()).as_deref()
                    == Some("core::ptr::metadata::DynMetadata") =>
        {
            let Some(dyn_ty) = args[0].as_type() else {
                return Err(format!("unsupported DynMetadata type argument: {t:?}"));
            };
            let ir::Ty::DynTrait { trait_id } = ty_in(tcx, dyn_ty, visiting)? else {
                return Err(format!(
                    "DynMetadata requires a `dyn Trait` type argument: {t:?}"
                ));
            };
            if !t.has_escaping_bound_vars() {
                let layout = tcx
                    .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
                    .map_err(|err| format!("failed to compute DynMetadata layout for {t:?}: {err}"))?;
                if layout.size.bytes() != 8 || layout.align.abi.bytes() != 8 {
                    return Err(format!("unexpected DynMetadata layout for {t:?}"));
                }
            }
            Ok(ir::Ty::DynMetadata { trait_id })
        }
        // `Trusted.MirAst.EnumTy` keys nominal enum identity by the `u32` that
        // `enum_id` derives from the enum's semantic path, so the key does not
        // move when unrelated items shift compiler indices. Admission requires
        // non-generic (`args.is_empty()`) enums "defined in the crate currently
        // being compiled" (`is_local()`). Their paths are crate-relative,
        // phantom generic instantiations cannot share one key, and `capture.rs`
        // refuses any emitted key shared by two local enum definitions.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/def_id.rs#L291-L295
        ty::Adt(adt, args) if adt.did().is_local() && adt.is_enum() && args.is_empty() => {
            if adt.variants().is_empty() {
                return Err(format!(
                    "uninhabited zero-variant enums are unsupported: {t:?}"
                ));
            }
            // A fieldless enum has no "Fields of this variant" in any variant.
            // Payload values have no tag-only scalar representation.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L1209-L1210
            if adt
                .variants()
                .iter()
                .any(|variant| !variant.fields.is_empty())
            {
                // A payload enum. Like a struct, it may reach itself only
                // through a direct `Box<Self>` or `Vec<Self>` field, which
                // [`handle_pointee_ty`] emits as the back edge, making the
                // enum the closed [`ir::Ty::RecAdt`]; any other re-entry
                // finds it in `visiting` here and is refused.
                if visiting.iter().any(|v| v.did == adt.did()) {
                    return Err(format!(
                        "recursive payload enums are unsupported except through a direct \
                         `Box<Self>` or `Vec<Self>` field: {t:?}"
                    ));
                }
                let id = enum_id(tcx, adt.did());
                visiting.push(RecVisit {
                    did: adt.did(),
                    back_edge: false,
                });
                let result = adt_enum_ty(tcx, t, adt, args, id, true, visiting);
                let back_edge = visiting.pop().is_some_and(|v| v.back_edge);
                let aty = result?;
                return Ok(if back_edge {
                    ir::Ty::RecAdt {
                        id,
                        defn: Box::new(aty),
                    }
                } else {
                    aty
                });
            }
            // `discriminant_ty` "Returns the type of the discriminant of this
            // type": the `repr` integer, or `isize` by default. That is the
            // "typeck type" of the discriminant; layout may store a smaller
            // tag, which `enum_tag_repr` records separately.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/sty.rs#L1682-L1685
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L198-L204
            let discr = int_ty(t.discriminant_ty(tcx))
                .map_err(|err| format!("unsupported enum discriminant type for {t:?}: {err}"))?;
            let tag_repr = enum_tag_repr(tcx, t, adt.variants().len())?;
            // `discriminants` computes explicit and implicit discriminants;
            // it is not safe to substitute the enumeration index here. Record
            // explicit discriminant `AnonConst`s as selected constant roots so
            // `--stdlib-crate=core` audits them strictly alongside global CTFE
            // interception.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/adt.rs#L660-L679
            for variant in adt.variants() {
                if let ty::VariantDiscr::Explicit(discr_did) = variant.discr {
                    ctfe::record_selected_const_root(discr_did, None);
                }
            }
            let discriminants = adt
                .discriminants(tcx)
                .map(|(_, entry)| {
                    if int_ty(entry.ty)? != discr {
                        return Err("enum discriminant type disagrees with discriminant_ty".into());
                    }
                    Ok(entry.val)
                })
                .collect::<Result<Vec<_>>>()?;
            let ety = ir::EnumTy::try_new(enum_id(tcx, adt.did()), discr, tag_repr, discriminants)
                .map_err(|reason| format!("{reason}: {t:?}"))?;
            Ok(ir::Ty::Enum(ety))
        }
        // Non-generic (`args.is_empty()`) structs "defined in the crate
        // currently being compiled" (`is_local()`) map to
        // `Trusted.MirAst.MirTy.struct_`, keyed by `struct_id` like enums.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/def_id.rs#L291-L295
        ty::Adt(adt, args) if adt.did().is_local() && adt.is_struct() && args.is_empty() => {
            if visiting.iter().any(|v| v.did == adt.did()) {
                return Err(format!(
                    "recursive struct types are unsupported except through a direct \
                     `Box<Self>` or `Vec<Self>` field: {t:?}"
                ));
            }
            visiting.push(RecVisit {
                did: adt.did(),
                back_edge: false,
            });
            let result = struct_ty(tcx, t, adt, visiting);
            let back_edge = visiting.pop().is_some_and(|v| v.back_edge);
            let sty = result?;
            if back_edge {
                Ok(ir::Ty::RecAdt {
                    id: struct_id(tcx, adt.did()),
                    defn: Box::new(sty),
                })
            } else {
                Ok(sty)
            }
        }
        _ => Err(format!("unsupported type: {t:?}")),
    }
}

/// Translate `Rvalue::Aggregate(AggregateKind::Adt(def, variant, ..), ops)`
/// constructing variant `variant` of the payload enum `enum_raw`. Its
/// operands are indexed by `FieldIdx`, in the variant's field order.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1550-L1556
fn adt_enum_aggregate<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    enum_raw: ty::Ty<'tcx>,
    variant: rustc_abi::VariantIdx,
    ops: &[mir::Operand<'tcx>],
) -> Result<ir::Rvalue> {
    let enum_ir = ty(tcx, enum_raw)?;
    if enum_ir.as_adt_enum().is_none() {
        return Err(format!("enum aggregate of a non-payload enum {enum_raw:?}"));
    }
    let mut fields = Vec::with_capacity(ops.len());
    for op in ops.iter() {
        fields.push(operand(tcx, typing_env, op)?);
    }
    Ok(ir::Rvalue::AggregateAdtEnum {
        ty: enum_ir,
        variant_idx: variant.as_usize(),
        fields,
    })
}

/// Translate the tuple `t`, whose fields translate to `fields`.
///
/// A Profile v2 `.tuple` has no memory layout: `rustc` lays tuples out like
/// `repr(Rust)` structs and may reorder their fields. So a tuple of owned
/// data with a non-primitive element (one that owns a heap buffer, or a
/// struct, enum, or array), which may need to be stored in memory as a heap
/// element, an array element, or a struct or variant field, is lowered to a
/// struct ([`ir::StructTy::try_new_tuple`]) with `rustc`'s field offsets.
/// `FieldsShape::Arbitrary` stores "Offsets for the first byte of each
/// field, ordered to match the source definition order", so the struct's
/// fields stay in source order: `.k` projects the `k`th element, and drop
/// glue drops the elements in order, as for the tuple. Each element's model
/// layout must agree with `rustc`'s. Every other tuple stays a `.tuple`: one
/// of primitives and scalar `Option`s only (such as `(bool, Option<u64>)`),
/// one holding a reference or raw pointer, and the `(int, bool)` overflow
/// pair.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1663-L1667
fn tuple_ty<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>, fields: Vec<ir::Ty>) -> Result<ir::Ty> {
    let non_primitive = |f: &ir::Ty| {
        f.has_heap_handle_v2()
            || matches!(
                f,
                ir::Ty::Struct(_)
                    | ir::Ty::AdtEnum(_)
                    | ir::Ty::RecAdt { .. }
                    | ir::Ty::Enum(_)
                    | ir::Ty::Array { .. }
            )
    };
    if !fields.iter().any(non_primitive) || !fields.iter().all(ir::Ty::is_owned_data) {
        return Ok(ir::Ty::Tuple { fields });
    }
    // A back edge inside the tuple would key the struct by open field types
    // that differ from the closed ones it has elsewhere.
    if !fields.iter().all(|f| f.rec_ty_wf(None)) {
        return Err(format!("a recursive occurrence inside the tuple {t:?} is unsupported"));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute tuple layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() {
        return Err(format!("uninhabited tuples are unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected tuple variant layout: {t:?}"));
    }
    let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
        return Err(format!("unexpected tuple field layout: {t:?}"));
    };
    let ty::Tuple(elements) = *t.kind() else {
        return Err(format!("expected a tuple type, got {t:?}"));
    };
    if offsets.len() != fields.len() || elements.len() != fields.len() {
        return Err(format!("tuple layout field count disagrees with {t:?}"));
    }
    let mut field_offsets = Vec::with_capacity(fields.len());
    for (index, (field_ty, elem_raw)) in fields.iter().zip(elements.iter()).enumerate() {
        let (field_size, field_align_log2) = field_ty
            .v2_layout()
            .ok_or_else(|| format!("tuple element {index} in {t:?} lacks layout"))?;
        let elem_layout = tcx
            .layout_of(typing_env.as_query_input(elem_raw))
            .map_err(|err| format!("failed to compute layout for {elem_raw:?}: {err}"))?;
        if elem_layout.size.bytes() != field_size as u64
            || elem_layout.align.abi.bytes().trailing_zeros() != field_align_log2
        {
            return Err(format!("tuple element {index} model layout disagrees with rustc in {t:?}"));
        }
        let offset = usize::try_from(offsets[rustc_abi::FieldIdx::from_usize(index)].bytes())
            .map_err(|_| format!("tuple element offset overflows usize in {t:?}"))?;
        field_offsets.push(offset);
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("tuple size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let sty = ir::StructTy::try_new_tuple(size, align_log2, field_offsets, fields)
        .map_err(|reason| format!("{reason}: {t:?}"))?;
    Ok(ir::Ty::Struct(sty))
}

/// Canonical pre-hash identity key for a monomorphic sysroot ADT instantiation
/// (`Result<T, E>`, an `Option<T>` without a `MirTy.option` layout,
/// `ControlFlow<B, C>`, or a non-`usize` `Range`/`RangeTo`/`RangeFrom<I>`
/// lowered to a synthetic struct), using defining paths
/// (`with_no_trimmed_paths` and `with_no_visible_paths`) so visible re-exports
/// (such as `std::ops::Range` vs `core::ops::range::Range`) cannot alter the
/// key.
fn std_adt_key(t: ty::Ty<'_>) -> String {
    let printed = rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(format!("{t:?}"))
    );
    format!("anneal:adt:v1:{printed}")
}

/// Key a sysroot payload enum instantiation (`Result<T, E>`, or an
/// `Option<T>` without a `MirTy.option` layout) for `AdtEnumLayout.id` by its
/// canonical monomorphic type ([`std_adt_key`]). Such a type is not a
/// crate-local definition, so no nominal collision check applies; `MirTy.beq`
/// compares its whole layout and variants.
fn std_adt_id(t: ty::Ty<'_>) -> u32 {
    ir::synthetic_struct_id(&std_adt_key(t))
}

/// Key the payload struct of variant `vidx` of the payload enum `id`. It is
/// not a nominal struct: [`ir::Ty::collect_struct_ids`] skips it.
fn variant_struct_id(id: u32, vidx: usize) -> u32 {
    let digest = Sha256::digest(format!("anneal:variant:v1:{id}:{vidx}"));
    u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]])
}

/// Translate the payload enum `t` (a crate-local non-generic enum with a
/// variant that has fields, `Result<T, E>`, or an `Option<T>` without a
/// `MirTy.option` layout) into [`ir::Ty::AdtEnum`], reading its tag and
/// every variant's field offsets from `rustc`'s layout (`Variants::Single`,
/// or `Variants::Multiple { tag, tag_encoding, tag_field, .. }`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1937-L2000
///
/// As for structs ([`struct_ty`]), admission refuses a `Drop` impl, unsafe
/// fields, interior mutability, `packed` representations, references and raw
/// pointers in fields, and fields outside the owned data fragment; it also
/// refuses uninhabited variants and `Variants::Empty`. Each field's model
/// layout must agree with `rustc`'s layout of its type, and
/// [`ir::AdtEnumTy::try_new`] checks the rest of
/// `Trusted.MirSemantics.adtEnumHeadWfV2` and `adtVariantsWfV2`.
fn adt_enum_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    id: u32,
    local: bool,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    if adt.has_dtor(tcx) {
        return Err(format!("enums with a Drop impl are unsupported: {t:?}"));
    }
    if t.has_unsafe_fields() || !t.is_freeze(tcx, typing_env) {
        return Err(format!("interior-mutable or unsafe-field enums are unsupported: {t:?}"));
    }
    if adt.repr().packed() {
        return Err(format!("packed enum representations are unsupported: {t:?}"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute enum layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() {
        return Err(format!("uninhabited enums are unsupported: {t:?}"));
    }
    let n = adt.variants().len();
    let int_tag = |prim: Primitive| -> Result<IntTy> {
        match prim {
            Primitive::Int(integer, signed) => Ok(IntTy {
                width: match integer {
                    Integer::I8 => IntWidth::I8,
                    Integer::I16 => IntWidth::I16,
                    Integer::I32 => IntWidth::I32,
                    Integer::I64 => IntWidth::I64,
                    Integer::I128 => IntWidth::I128,
                },
                signed,
            }),
            // A pointer niche is read at the pointer-sized unsigned integer
            // type (`tag_scalar_layout.primitive().to_int_ty()`).
            Primitive::Pointer(_) => Ok(IntTy {
                width: IntWidth::Isize,
                signed: false,
            }),
            other => Err(format!("non-integer enum tag primitive {other:?}: {t:?}")),
        }
    };
    // `Variants::Single { index }` holds one inhabited variant, recorded in
    // the tag range; its other variants must be uninhabited (checked below
    // and in [`ir::AdtEnumTy::try_new`]).
    let single = match &layout.variants {
        Variants::Single { index } => Some(index.as_usize()),
        _ => None,
    };
    let (encoding, tag_offset, tag, tag_valid_range) = match &layout.variants {
        Variants::Single { index } if index.as_usize() < n => (
            ir::AdtTagEncoding::Single,
            0,
            IntTy {
                width: IntWidth::I8,
                signed: false,
            },
            (index.as_u32() as u128, index.as_u32() as u128),
        ),
        Variants::Multiple {
            tag,
            tag_encoding,
            tag_field,
            ..
        } => {
            let tag_ty = int_tag(tag.primitive())?;
            let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
                return Err(format!("unexpected enum field layout: {t:?}"));
            };
            let tag_offset = offsets
                .get(*tag_field)
                .ok_or_else(|| format!("no layout for the tag field of {t:?}"))?;
            let tag_offset = usize::try_from(tag_offset.bytes())
                .map_err(|_| format!("enum tag offset overflows usize in {t:?}"))?;
            let range = tag.valid_range(&tcx);
            let encoding = match tag_encoding {
                TagEncoding::Direct => ir::AdtTagEncoding::Direct,
                TagEncoding::Niche {
                    untagged_variant,
                    niche_variants,
                    niche_start,
                } => ir::AdtTagEncoding::Niche {
                    untagged: untagged_variant.as_u32(),
                    first: niche_variants.start.as_u32(),
                    last: niche_variants.last.as_u32(),
                    start: *niche_start,
                },
            };
            (encoding, tag_offset, tag_ty, (range.start, range.end))
        }
        other => return Err(format!("unsupported enum variant layout {other:?}: {t:?}")),
    };
    let discr = int_ty(t.discriminant_ty(tcx))
        .map_err(|err| format!("unsupported enum discriminant type for {t:?}: {err}"))?;
    // Record explicit discriminant `AnonConst`s as selected constant roots so
    // `--stdlib-crate=core` audits them strictly alongside global CTFE
    // interception (mirroring fieldless enums above).
    for variant in adt.variants() {
        if let ty::VariantDiscr::Explicit(discr_did) = variant.discr {
            ctfe::record_selected_const_root(discr_did, None);
        }
    }
    let discriminants = adt
        .discriminants(tcx)
        .map(|(_, entry)| {
            if int_ty(entry.ty)? != discr {
                return Err("enum discriminant type disagrees with discriminant_ty".into());
            }
            Ok(entry.val)
        })
        .collect::<Result<Vec<_>>>()?;
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("enum size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let cx = rustc_middle::ty::layout::LayoutCx::new(tcx, typing_env);
    let mut variants = Vec::with_capacity(n);
    for (vidx, variant) in adt.variants().iter_enumerated() {
        let vlayout = layout.for_variant(&cx, vidx);
        // Only a variant that a `Variants::Single` layout does not hold may be
        // uninhabited, such as `Ok(Infallible)` of `Result<Infallible, E>`.
        if vlayout.is_uninhabited() && single.is_none_or(|i| i == vidx.as_usize()) {
            return Err(format!("uninhabited enum variants are unsupported: {t:?}"));
        }
        // An uninhabited variant of a `Variants::Single` enum has the
        // `uninhabited_variant` layout: its fields all at offset 0
        // (`FieldsShape::Union`), or none.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/layout/simple.rs#L128-L139
        let offsets: Vec<rustc_abi::Size> = match &vlayout.fields {
            FieldsShape::Arbitrary { offsets, .. } => offsets.iter().copied().collect(),
            FieldsShape::Union(count) if vlayout.is_uninhabited() => {
                vec![rustc_abi::Size::ZERO; count.get()]
            }
            _ => return Err(format!("unexpected enum variant field layout: {t:?}")),
        };
        if offsets.len() != variant.fields.len() {
            return Err(format!("enum variant layout field count disagrees with {t:?}"));
        }
        let mut fields = Vec::with_capacity(offsets.len());
        let mut field_offsets = Vec::with_capacity(offsets.len());
        for (index, field) in variant.fields.iter_enumerated() {
            let field_raw = tcx
                .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                .map_err(|_| format!("unnormalizable enum field {index:?} in {t:?}"))?;
            // As for struct fields ([`struct_ty`]): no reference or raw
            // pointer anywhere in the field's own type, except that the field
            // may itself be a shared reference to such a type, as in
            // `Result<&T, E>` ([`ir::Ty::is_ref_enum_field_v2`]).
            let no_ptr = |t: ty::Ty<'tcx>| {
                !t.walk().any(|arg| {
                    arg.as_type()
                        .is_some_and(|inner| matches!(inner.kind(), ty::Ref(..) | ty::RawPtr(..)))
                })
            };
            let shared_ref_field = matches!(
                field_raw.kind(),
                ty::Ref(_, pointee, Mutability::Not) if no_ptr(*pointee)
            );
            if !shared_ref_field && !no_ptr(field_raw) {
                return Err(format!(
                    "enum field {index:?} of type {field_raw:?} contains a reference or raw \
                     pointer, which is outside the Profile v2 data fragment: {t:?}"
                ));
            }
            let field_ty = ty_in(tcx, field_raw, visiting)?;
            let (field_size, field_align_log2) = field_ty
                .v2_layout()
                .ok_or_else(|| format!("enum field {index:?} in {t:?} lacks layout"))?;
            let field_layout = tcx
                .layout_of(typing_env.as_query_input(field_raw))
                .map_err(|err| format!("failed to compute layout for {field_raw:?}: {err}"))?;
            if field_layout.size.bytes() != field_size as u64
                || field_layout.align.abi.bytes().trailing_zeros() != field_align_log2
            {
                return Err(format!("enum field {index:?} model layout disagrees with rustc in {t:?}"));
            }
            let offset = usize::try_from(offsets[index.as_usize()].bytes())
                .map_err(|_| format!("enum field offset overflows usize in {t:?}"))?;
            fields.push(field_ty);
            field_offsets.push(offset);
        }
        let sty = ir::StructTy::try_new_variant(
            variant_struct_id(id, vidx.as_usize()),
            size,
            align_log2,
            field_offsets,
            fields,
        )
        .map_err(|reason| format!("enum variant {}: {reason}: {t:?}", vidx.as_usize()))?;
        variants.push(ir::Ty::Struct(sty));
    }
    let aty = ir::AdtEnumTy::try_new(
        id,
        local,
        size,
        align_log2,
        discr,
        discriminants,
        tag_offset,
        tag,
        tag_valid_range,
        encoding,
        variants,
    )
    .map_err(|reason| format!("{reason}: {t:?}"))?;
    Ok(ir::Ty::AdtEnum(Box::new(aty)))
}

/// The byte offset and size of the field reached from `t` by the struct field
/// names in `path`, read from `rustc`'s layouts: `FieldsShape::Arbitrary`
/// stores "Offsets for the first byte of each field".
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1663-L1667
fn struct_field_path_offset<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    path: &[&str],
) -> Result<(u64, u64)> {
    let typing_env = TypingEnv::fully_monomorphized();
    let mut cur = t;
    let mut offset = 0u64;
    for name in path {
        let ty::Adt(adt, args) = *cur.kind() else {
            return Err(format!("field `{name}` of non-ADT {cur:?} in {t:?}"));
        };
        if !adt.is_struct() {
            return Err(format!("field `{name}` of non-struct {cur:?} in {t:?}"));
        }
        let Some((index, field)) = adt
            .non_enum_variant()
            .fields
            .iter_enumerated()
            .find(|(_, f)| f.name.as_str() == *name)
        else {
            return Err(format!("no field `{name}` in {cur:?} in {t:?}"));
        };
        let layout = tcx
            .layout_of(typing_env.as_query_input(cur))
            .map_err(|err| format!("failed to compute layout for {cur:?}: {err}"))?;
        let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
            return Err(format!("unexpected field layout of {cur:?} in {t:?}"));
        };
        let field_offset = offsets
            .get(index)
            .ok_or_else(|| format!("no layout for field `{name}` of {cur:?} in {t:?}"))?;
        offset = offset
            .checked_add(field_offset.bytes())
            .ok_or_else(|| format!("field offset overflow in {t:?}"))?;
        cur = tcx
            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
            .map_err(|_| format!("unnormalizable field `{name}` in {t:?}"))?;
    }
    let size = tcx
        .layout_of(typing_env.as_query_input(cur))
        .map_err(|err| format!("failed to compute layout for {cur:?}: {err}"))?
        .size
        .bytes();
    Ok((offset, size))
}

/// Check `rustc`'s layout of the `Vec` type `t` against the model's handle
/// (`ir::check_vec_layout`): its size and alignment, and the offsets and
/// sizes of `buf.inner.cap`, `buf.inner.ptr`, and `len`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L438-L441
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/raw_vec/mod.rs#L73-L95
fn check_vec_layout<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> Result<()> {
    let layout = tcx
        .layout_of(TypingEnv::fully_monomorphized().as_query_input(t))
        .map_err(|err| format!("failed to compute Vec layout for {t:?}: {err}"))?;
    let (cap, cap_size) = struct_field_path_offset(tcx, t, &["buf", "inner", "cap"])?;
    let (ptr, ptr_size) = struct_field_path_offset(tcx, t, &["buf", "inner", "ptr"])?;
    let (len, len_size) = struct_field_path_offset(tcx, t, &["len"])?;
    ir::check_vec_layout(
        layout.size.bytes(),
        layout.align.abi.bytes().trailing_zeros(),
        cap,
        ptr,
        len,
        [cap_size, ptr_size, len_size],
    )
    .map_err(|reason| format!("{reason}: {t:?}"))
}

/// Translate the pointee of a `Box` or the element of a `Vec`. When it is the
/// innermost struct or payload enum being translated, emit the back edge
/// [`ir::Ty::RecSelf`] (`Trusted.MirAst.MirTy.recSelf`) and record it, so the
/// struct or enum becomes [`ir::Ty::RecAdt`]. When it is one being translated
/// further out, the types are mutually recursive
/// (`Trusted.MirSemantics.recTyWfV2` admits only self-recursion), so refuse.
/// Only crate-local structs and payload enums are pushed onto `visiting`.
fn handle_pointee_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    if let ty::Adt(adt, args) = *t.kind()
        && adt.did().is_local()
        && (adt.is_struct() || adt.is_enum())
        && args.is_empty()
        && let Some(pos) = visiting.iter().position(|v| v.did == adt.did())
    {
        if pos + 1 != visiting.len() {
            let kind = if adt.is_struct() { "struct" } else { "payload enum" };
            return Err(format!("mutually recursive {kind} types are unsupported: {t:?}"));
        }
        visiting[pos].back_edge = true;
        let id = if adt.is_struct() {
            struct_id(tcx, adt.did())
        } else {
            enum_id(tcx, adt.did())
        };
        return Ok(ir::Ty::RecSelf { id });
    }
    ty_in(tcx, t, visiting)
}

/// Identity source for a lowered [`ir::StructTy`]: either a crate-local
/// nominal struct keyed by [`struct_id`], or a synthetic non-local struct
/// keyed by its canonical pre-hash string
/// ([`ir::StructTy::try_new_synthetic`]).
enum StructIdentity {
    Local(u32),
    Synthetic(String),
}

/// Translate a crate-local non-generic struct type via [`struct_ty_with_args`].
fn struct_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    struct_ty_with_args(
        tcx,
        t,
        adt,
        ty::List::empty(),
        StructIdentity::Local(struct_id(tcx, adt.did())),
        visiting,
    )
}

/// Translate a monomorphic struct type (either a crate-local non-generic
/// struct or an admitted monomorphized sysroot struct such as non-`usize`
/// `core::ops::{Range, RangeTo, RangeFrom}<I>`), taking its size, alignment,
/// and per-field offsets from `rustc`'s layout rather than from declaration
/// order: `FieldsShape::Arbitrary` stores "Offsets for the first byte of each
/// field, ordered to match the source definition order. This vector does not
/// go in increasing order."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1663-L1667
///
/// Admission refuses structs whose values carry behavior or invariants the
/// model lacks: a `Drop` impl, unsafe fields, interior mutability (`!Freeze`),
/// `packed`, `simd`, or `scalable` representations, uninhabited layouts, open
/// recursive back edges inside synthetic structs, and any field outside the
/// reference- and pointer-free Profile v2 data fragment (checked by
/// [`ir::StructTy::try_new`]). Each field's model layout must agree with
/// `rustc`'s layout of the field type.
fn struct_ty_with_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    identity: StructIdentity,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    let typing_env = TypingEnv::fully_monomorphized();
    if adt.has_dtor(tcx) {
        return Err(format!("structs with a Drop impl are unsupported: {t:?}"));
    }
    if t.has_unsafe_fields() || !t.is_freeze(tcx, typing_env) {
        return Err(format!("interior-mutable or unsafe-field structs are unsupported: {t:?}"));
    }
    let repr = adt.repr();
    if repr.packed() || repr.simd() || repr.scalable() {
        return Err(format!(
            "packed, simd, or scalable struct representations are unsupported: {t:?}"
        ));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute struct layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() {
        return Err(format!("uninhabited structs are unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected struct variant layout: {t:?}"));
    }
    let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
        return Err(format!("unexpected struct field layout: {t:?}"));
    };
    let variant = adt.non_enum_variant();
    if offsets.len() != variant.fields.len() {
        return Err(format!("struct layout field count disagrees with {t:?}"));
    }
    let is_synthetic = matches!(identity, StructIdentity::Synthetic(_));
    let mut fields = Vec::with_capacity(offsets.len());
    let mut field_offsets = Vec::with_capacity(offsets.len());
    for (index, field) in variant.fields.iter_enumerated() {
        let field_raw = tcx
            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
            .map_err(|_| format!("unnormalizable field {index:?} in {t:?}"))?;
        // `walk` visits "`self` and any types reachable from `self`" but
        // "does not descend into the fields of structs", so this refuses a
        // reference or raw pointer anywhere in the field's own type (for
        // example `(*const Node, u8)`) before translating it. Nested structs
        // repeat the check, so no pointer cycle reaches `ty_in`.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/sty.rs#L2136-L2146
        if field_raw.walk().any(|arg| {
            arg.as_type()
                .is_some_and(|inner| matches!(inner.kind(), ty::Ref(..) | ty::RawPtr(..)))
        }) {
            return Err(format!(
                "struct field {index:?} of type {field_raw:?} contains a reference or raw \
                 pointer, which is outside the Profile v2 data fragment: {t:?}"
            ));
        }
        let field_ty = ty_in(tcx, field_raw, visiting)?;
        // A back edge inside a synthetic struct (just like inside a tuple
        // lowered to a struct) would produce open `RecSelf` fields inside the
        // recursive definition that disagree with its closed fields elsewhere.
        if is_synthetic && !field_ty.rec_ty_wf(None) {
            return Err(format!(
                "a recursive occurrence inside synthetic struct {t:?} is unsupported"
            ));
        }
        let (field_size, field_align_log2) = field_ty
            .v2_layout()
            .ok_or_else(|| format!("struct field {index:?} in {t:?} lacks layout"))?;
        let field_layout = tcx
            .layout_of(typing_env.as_query_input(field_raw))
            .map_err(|err| format!("failed to compute layout for {field_raw:?}: {err}"))?;
        if field_layout.size.bytes() != field_size as u64
            || field_layout.align.abi.bytes().trailing_zeros() != field_align_log2
        {
            return Err(format!(
                "struct field {index:?} model layout disagrees with rustc in {t:?}"
            ));
        }
        let offset = usize::try_from(offsets[index].bytes())
            .map_err(|_| format!("struct field offset overflows usize in {t:?}"))?;
        fields.push(field_ty);
        field_offsets.push(offset);
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("struct size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let sty = match identity {
        StructIdentity::Local(id) => {
            ir::StructTy::try_new(id, size, align_log2, field_offsets, fields)
        }
        StructIdentity::Synthetic(key) => {
            ir::StructTy::try_new_synthetic(key, size, align_log2, field_offsets, fields)
        }
    }
    .map_err(|reason| format!("{reason}: {t:?}"))?;
    Ok(ir::Ty::Struct(sty))
}

/// `Place` has a local plus projections. This adapter preserves the compiler
/// local index without renumbering and translates `Deref`, `Field`,
/// `ConstantIndex`, and `Index` projections 1:1, refusing every other
/// `ProjectionElem`. Which projection sequences are admitted where (at most
/// one leading `Deref`, `Field` only on tuples, structs, overflow pairs, and
/// ranges) is checked by `ir::Body::try_new`.
/// `Field(FieldIdx, T)` records "A field (e.g., `f` in `_1.f`)" with its
/// type `T`, which `ir::Body::try_new` checks against the projected type.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1182-L1201
fn place<'tcx>(tcx: TyCtxt<'tcx>, place: &mir::Place<'tcx>) -> Result<ir::Place> {
    let mut projection = Vec::with_capacity(place.projection.len());
    for elem in place.projection.iter() {
        match elem {
            mir::ProjectionElem::Deref => projection.push(ir::PlaceElem::Deref),
            mir::ProjectionElem::Field(idx, field_ty) => projection.push(ir::PlaceElem::Field {
                index: idx.as_usize(),
                ty: ty(tcx, field_ty)?,
            }),
            mir::ProjectionElem::ConstantIndex {
                offset,
                min_length,
                from_end,
            } => {
                let offset_usize = usize::try_from(offset).map_err(|_| {
                    format!("ConstantIndex offset {offset} overflows usize in `{place:?}`")
                })?;
                let min_len_usize = usize::try_from(min_length).map_err(|_| {
                    format!(
                        "ConstantIndex min_length {min_length} overflows usize in `{place:?}`"
                    )
                })?;
                projection.push(ir::PlaceElem::ConstantIndex {
                    offset: offset_usize,
                    min_length: min_len_usize,
                    from_end,
                });
            }
            mir::ProjectionElem::Downcast(_, variant) => {
                projection.push(ir::PlaceElem::Downcast {
                    variant_idx: variant.as_usize(),
                });
            }
            // `Index(V)` is an "Index into a slice/array"; for `x[i]` on a
            // reference, "The `x[i]` is turned into a `Deref` followed by an
            // `Index`". `ir::Body::try_new` checks that `V` is a `usize` local
            // and that the indexed place is an array or dereferenced slice.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1203-L1216
            mir::ProjectionElem::Index(local) => {
                projection.push(ir::PlaceElem::Index { local: local.as_u32() })
            }
            other => {
                return Err(format!(
                    "unsupported place projection `{other:?}` in `{place:?}`"
                ));
            }
        }
    }
    Ok(ir::Place {
        local: place.local.as_u32(),
        projection,
    })
}

fn local(place: &mir::Place<'_>) -> Result<u32> {
    if !place.projection.is_empty() {
        return Err(format!("place projections are unsupported: {place:?}"));
    }
    Ok(place.local.as_u32())
}

// RUSTC-WORKAROUND(#4369): `Const::eval` ICEs on non-value `Const::Ty`.
/// Evaluate an operand or `required_consts` constant under `typing_env`.
///
/// Upstream `Const::eval` resolves `Const::Unevaluated` via
/// `const_eval_resolve`, lowers `ConstKind::Value(cv)` via
/// `valtree_to_const_val`, triggers `bug!("Normalization of
/// \`ty::ConstKind::Expr\` is unimplemented")` on `ConstKind::Expr`, and calls
/// `delayed_bug("Unevaluated \`ty::Const\` in MIR body")` on any other
/// `Const::Ty`; guard `Const::Ty` before calling `eval`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L268-L341
fn eval_mir_const<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    constant: mir::Const<'tcx>,
    span: rustc_span::Span,
) -> Result<mir::ConstValue> {
    ctfe::eval_mir_const_audited(tcx, typing_env, constant, span)
}

/// Evaluate every `required_consts` entry on a body under `typing_env` so
/// dead-branch or generic post-monomorphization constant errors fail closed.
///
/// Upstream `Body::required_consts` documents: "We hold in this field all the
/// constants we are not able to evaluate yet. `None` indicates that the list
/// has not been computed yet. This is soundness-critical, we make a guarantee
/// that all consts syntactically mentioned in a function have successfully
/// evaluated if the function ever gets executed at runtime."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L266-L271
fn eval_required_consts<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
) -> Result<()> {
    let Some(required_consts) = body.required_consts.as_deref() else {
        return Err("required constants are unavailable in the scalar model".into());
    };
    for const_op in required_consts {
        eval_mir_const(tcx, typing_env, const_op.const_, const_op.span)?;
    }
    Ok(())
}

/// Decode a concrete scalar `ConstValue` (`Scalar::Int` or `Indirect` static
/// constant allocation without pointer provenance) to raw bits.
///
/// Upstream `Scalar` is "Information about one scalar component of a Rust
/// type", and `Allocation::read_scalar` with `read_provenance = false` states
/// "If we can just ignore provenance or there is none, that's easy" (checking
/// `Prov::OFFSET_IS_ADDR || self.provenance.range_empty(range, cx)`), so we
/// independently assert `alloc.provenance().range_empty(range, &tcx)` before
/// reading raw bits.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1539-L1544
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/allocation.rs#L712-L737
fn decode_scalar_bits<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    value: mir::ConstValue,
    raw_ty: ty::Ty<'tcx>,
    width: u32,
) -> Result<u128> {
    if let Some(scalar) = value.try_to_scalar_int() {
        if scalar.size().bits() != u64::from(width) {
            return Err("scalar constant width disagrees with its type".into());
        }
        return Ok(scalar.to_bits_unchecked());
    }
    let mir::ConstValue::Indirect { alloc_id, offset } = value else {
        return Err("only integer and indirect scalar constants are modeled".into());
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for indirect constant {raw_ty:?}: {err}"))?;
    if layout.is_unsized() || layout.size.bits() != u64::from(width) {
        return Err("indirect scalar constant size disagrees with its type".into());
    }
    if !matches!(
        layout.backend_repr,
        BackendRepr::Scalar(Scalar::Initialized { .. })
    ) {
        return Err(format!(
            "indirect constant lacks initialized scalar representation: {:?}",
            layout.backend_repr
        ));
    }
    match tcx.global_alloc(alloc_id) {
        GlobalAlloc::Memory(const_alloc) => {
            read_rodata_scalar_from_alloc(&tcx, const_alloc.inner(), offset, width)
        }
        GlobalAlloc::Static(_) => {
            Err("static global allocations are unsupported in constants".into())
        }
        GlobalAlloc::Function { .. } => {
            Err("function global allocations are unsupported in constants".into())
        }
        GlobalAlloc::VTable(..) => {
            Err("vtable global allocations are unsupported in constants".into())
        }
        GlobalAlloc::TypeId { .. } => {
            Err("type-id global allocations are unsupported in constants".into())
        }
    }
}

/// Copy and move are distinct constructors. The source says a move "may
/// additionally overwrite the place with `uninit` bytes"; the model owns that
/// operational choice rather than having the adapter erase the distinction.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1303-L1330
fn operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    op: &mir::Operand<'tcx>,
) -> Result<ir::Operand> {
    match op {
        mir::Operand::Copy(p) => {
            let p = place(tcx, p)?;
            if p.projection.is_empty() {
                Ok(ir::Operand::Copy { local: p.local })
            } else {
                Ok(ir::Operand::CopyPlace { place: p })
            }
        }
        mir::Operand::Move(p) => {
            let p = place(tcx, p)?;
            if p.projection.is_empty() {
                Ok(ir::Operand::Move { local: p.local })
            } else {
                Ok(ir::Operand::MovePlace { place: p })
            }
        }
        mir::Operand::Constant(constant) => {
            let raw_ty = constant.const_.ty();
            let t = ty(tcx, raw_ty)?;
            let const_val = eval_mir_const(tcx, typing_env, constant.const_, constant.span)?;
            let width = match &t {
                ir::Ty::Bool | ir::Ty::Ordering => 8,
                ir::Ty::Char => 32,
                ir::Ty::Unit => {
                    // `ZeroSized` is documented as "Only for ZSTs." The
                    // source type must independently be the empty tuple;
                    // other zero-sized types do not acquire unit semantics.
                    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L38-L39
                    if matches!(const_val, mir::ConstValue::ZeroSized) {
                        return Ok(ir::Operand::Constant {
                            ty: t,
                            lit: ConstLit::ZeroSized,
                        });
                    }
                    return Err("unit constant lacks the compiler ZeroSized representation".into());
                }
                ir::Ty::Never => {
                    return Err("the never type has no scalar constants".into());
                }
                ir::Ty::Array { .. } => {
                    let lit = decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                // As for `()`, a zero-sized struct constant must be the
                // compiler's `ZeroSized` value ("Only for ZSTs."); every other
                // struct constant becomes its provenance-free byte image.
                // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/consts.rs#L38-L39
                ir::Ty::Struct(sty) => {
                    let lit = if sty.layout().size() == 0 {
                        if !matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Err("zero-sized struct constant lacks the compiler ZeroSized \
                                 representation"
                                .into());
                        }
                        ConstLit::ZeroSized
                    } else {
                        decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?
                    };
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::AdtEnum(aty) => {
                    let lit = if aty.layout().size() == 0 {
                        if !matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Err("zero-sized payload enum constant lacks the compiler \
                                 ZeroSized representation"
                                .into());
                        }
                        ConstLit::ZeroSized
                    } else {
                        decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?
                    };
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::RecAdt { defn, .. } if matches!(&**defn, ir::Ty::AdtEnum(_)) => {
                    let lit = decode_rodata_bytes_lit(tcx, typing_env, const_val, raw_ty, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::Ref { mutability, .. } | ir::Ty::RawPtr { mutability, .. } => {
                    if *mutability != ir::Mutability::Shared {
                        return Err(format!(
                            "mutable constant references/pointers of type {t:?} are unsupported"
                        ));
                    }
                    let lit = decode_rodata_ref_lit(tcx, const_val, &t)?;
                    ir::validate_constant(&t, &lit)?;
                    return Ok(ir::Operand::Constant { ty: t, lit });
                }
                ir::Ty::OverflowPair(_)
                | ir::Ty::Tuple { .. }
                | ir::Ty::Slice { .. }
                | ir::Ty::Str
                | ir::Ty::Vec { .. }
                | ir::Ty::Box { .. }
                | ir::Ty::RangeTo { .. }
                | ir::Ty::RangeFrom { .. }
                | ir::Ty::Range { .. }
                | ir::Ty::Option { .. }
                | ir::Ty::RecAdt { .. }
                | ir::Ty::RecSelf { .. }
                | ir::Ty::DynTrait { .. }
                | ir::Ty::DynMetadata { .. } => {
                    return Err(format!("constants of compound/pointer type {t:?} are unsupported"));
                }
                ir::Ty::Int(ity) => ity.width.bits(),
                ir::Ty::Enum(ety) => match ety.tag_repr() {
                    ir::EnumTagRepr::ZeroSized => {
                        if matches!(const_val, mir::ConstValue::ZeroSized) {
                            return Ok(ir::Operand::Constant {
                                ty: t,
                                lit: ConstLit::ZeroSized,
                            });
                        }
                        return Err(
                            "zero-sized enum constant lacks the compiler ZeroSized representation"
                                .into(),
                        );
                    }
                    ir::EnumTagRepr::Scalar(tag) => tag.width.bits(),
                },
            };
            let bits = decode_scalar_bits(tcx, typing_env, const_val, raw_ty, width)?;
            let lit = ConstLit::Scalar { bits };
            ir::validate_constant(&t, &lit)?;
            Ok(ir::Operand::Constant { ty: t, lit })
        }
        other => Err(format!("unsupported operand: {other:?}")),
    }
}

/// Extract a slice of [`ir::RodataByte`] out of an immutable, provenance-free
/// `GlobalAlloc::Memory` allocation (`Mutability::Not`), preserving initialized
/// vs. uninitialized bytes via `InitMask`.
fn read_rodata_bytes_from_alloc<Prov: Provenance>(
    cx: &impl HasDataLayout,
    alloc: &Allocation<Prov>,
    offset: Size,
    len: usize,
) -> Result<(Vec<ir::RodataByte>, u32)> {
    if cx.data_layout().endian != Endian::Little {
        return Err("non-little-endian global allocation constants are unsupported".into());
    }
    if alloc.mutability != Mutability::Not {
        return Err("mutable global allocations are unsupported in constants".into());
    }
    let start = usize::try_from(offset.bytes())
        .map_err(|_| "rodata constant offset overflows usize")?;
    let end = start
        .checked_add(len)
        .ok_or("rodata constant range overflows usize")?;
    if end > alloc.len() {
        return Err(format!(
            "rodata constant range [{start}..{end}) exceeds allocation size {}",
            alloc.len()
        ));
    }
    let range = AllocRange {
        start: offset,
        size: Size::from_bytes(len),
    };
    if !alloc.provenance().range_empty(range, cx) {
        return Err("provenance-bearing global allocation constants are unsupported".into());
    }
    let raw = alloc.inspect_with_uninit_and_ptr_outside_interpreter(start..end);
    let init_mask = alloc.init_mask();
    let mut bytes = Vec::with_capacity(len);
    for (idx, &b) in raw.iter().enumerate() {
        let pos = Size::from_bytes(start + idx);
        if init_mask.get(pos) {
            bytes.push(ir::RodataByte::Init { byte: b });
        } else {
            bytes.push(ir::RodataByte::Uninit);
        }
    }
    let align_log2 = alloc.align.bytes().trailing_zeros();
    Ok((bytes, align_log2))
}

/// Decode a by-value array or non-zero-sized struct constant into its byte
/// image, cross-checking the model layout size against `rustc`'s layout and
/// refusing provenance (see [`read_rodata_bytes_from_alloc`]).
fn decode_rodata_bytes_lit<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    value: mir::ConstValue,
    raw_ty: ty::Ty<'tcx>,
    ty_ir: &ir::Ty,
) -> Result<ConstLit> {
    let Some((expected_size, _)) = ty_ir.v2_layout() else {
        return Err(format!("constant type {ty_ir:?} lacks layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for constant {raw_ty:?}: {err}"))?;
    if layout.is_unsized() || layout.size.bytes() as usize != expected_size {
        return Err("constant size disagrees with its layout".into());
    }
    match value {
        mir::ConstValue::ZeroSized if expected_size == 0 => Ok(ConstLit::RodataBytes {
            bytes: Vec::new(),
        }),
        mir::ConstValue::Scalar(mir::interpret::Scalar::Int(si)) => {
            if tcx.data_layout().endian != Endian::Little {
                return Err("non-little-endian array constants are unsupported".into());
            }
            if si.size().bytes() as usize != expected_size {
                return Err("scalar constant width disagrees with its type".into());
            }
            let le = si.to_bits_unchecked().to_le_bytes();
            let bytes = le[..expected_size]
                .iter()
                .map(|&byte| ir::RodataByte::Init { byte })
                .collect();
            Ok(ConstLit::RodataBytes { bytes })
        }
        mir::ConstValue::Indirect { alloc_id, offset } => {
            let GlobalAlloc::Memory(const_alloc) = tcx.global_alloc(alloc_id) else {
                return Err("non-memory global allocations are unsupported in by-value constants".into());
            };
            let (bytes, _) =
                read_rodata_bytes_from_alloc(&tcx, const_alloc.inner(), offset, expected_size)?;
            Ok(ConstLit::RodataBytes { bytes })
        }
        other => Err(format!("unsupported by-value constant representation: {other:?}")),
    }
}

fn decode_rodata_ref_lit<'tcx>(
    tcx: TyCtxt<'tcx>,
    value: mir::ConstValue,
    ty_ir: &ir::Ty,
) -> Result<ConstLit> {
    match value {
        mir::ConstValue::Slice { alloc_id, meta } => {
            let slice_len = usize::try_from(meta)
                .map_err(|_| format!("rodata slice length {meta} overflows usize"))?;
            let GlobalAlloc::Memory(const_alloc) = tcx.global_alloc(alloc_id) else {
                return Err("non-memory global allocations are unsupported in slice constants".into());
            };
            let inner = const_alloc.inner();
            let (bytes, align_log2) = read_rodata_bytes_from_alloc(&tcx, inner, Size::ZERO, inner.len())?;
            // `ConstValue::Slice::alloc_id` in
            // `compiler/rustc_middle/src/mir/consts.rs` (`rust-lang/rust`
            // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
            // > "The allocation storing the slice contents.
            // > This always points to the beginning of the allocation."
            Ok(ConstLit::RodataRef {
                bytes,
                align_log2,
                offset_bytes: 0,
                slice_len: Some(slice_len),
            })
        }
        mir::ConstValue::Scalar(mir::interpret::Scalar::Ptr(ptr, _)) => {
            let (prov, offset) = ptr.prov_and_relative_offset();
            let alloc_id = prov.alloc_id();
            let offset_bytes = usize::try_from(offset.bytes())
                .map_err(|_| "rodata pointer offset overflows usize")?;
            let GlobalAlloc::Memory(const_alloc) = tcx.global_alloc(alloc_id) else {
                return Err("non-memory global allocations are unsupported in ref constants".into());
            };
            let inner = const_alloc.inner();
            let (bytes, align_log2) = read_rodata_bytes_from_alloc(&tcx, inner, Size::ZERO, inner.len())?;
            Ok(ConstLit::RodataRef {
                bytes,
                align_log2,
                offset_bytes,
                slice_len: None,
            })
        }
        mir::ConstValue::Scalar(mir::interpret::Scalar::Int(si)) => {
            if si.size().bytes() != 8 {
                return Err(format!(
                    "unexpected scalar width {} for rodata ref constant {ty_ir:?}",
                    si.size().bytes()
                ));
            }
            let (pt_size, pt_align) = match ty_ir {
                ir::Ty::Ref { pointee, .. } | ir::Ty::RawPtr { pointee, .. } => match &**pointee {
                    ir::Ty::Slice { elem } => elem.v2_layout().map(|(_, a)| (0, a)),
                    ir::Ty::Str => Some((0, 0)),
                    pt => pt.v2_layout(),
                },
                _ => None,
            }
            .ok_or_else(|| format!("rodata ref type {ty_ir:?} lacks layout"))?;
            let addr = si.to_bits_unchecked();
            let align_bytes = 1u128.checked_shl(pt_align).unwrap_or(u128::MAX);
            if pt_size == 0 && addr != 0 && addr % align_bytes == 0 {
                let slice_len = match ty_ir {
                    ir::Ty::Ref { pointee, .. } | ir::Ty::RawPtr { pointee, .. }
                        if matches!(&**pointee, ir::Ty::Slice { .. } | ir::Ty::Str) =>
                    {
                        Some(0)
                    }
                    _ => None,
                };
                Ok(ConstLit::RodataRef {
                    bytes: Vec::new(),
                    align_log2: pt_align,
                    offset_bytes: 0,
                    slice_len,
                })
            } else {
                Err(format!(
                    "non-ZST or invalid dangling integer pointer in constant {ty_ir:?}"
                ))
            }
        }
        other => Err(format!("unsupported constant reference representation: {other:?}")),
    }
}

/// Read an initialized, provenance-free little-endian scalar out of an immutable
/// (`.rodata`, `Mutability::Not`) `GlobalAlloc::Memory` allocation.
///
/// Fails closed on mutable allocations, non-little-endian targets, out-of-bounds
/// or overflowing ranges, uninitialized bytes (`InitMask`), and overlapping
/// pointer provenance (`ProvenanceMap`), matching `Allocation::read_scalar`
/// (`read_provenance = false`):
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/allocation.rs#L698-L737
fn read_rodata_scalar_from_alloc<Prov: Provenance>(
    cx: &impl HasDataLayout,
    alloc: &Allocation<Prov>,
    offset: Size,
    width: u32,
) -> Result<u128> {
    if cx.data_layout().endian != Endian::Little {
        return Err("non-little-endian global allocation constants are unsupported".into());
    }
    if width == 0 || !width.is_multiple_of(8) || width > 128 {
        return Err(format!(
            "unsupported scalar width {width} for global allocation constant"
        ));
    }
    if alloc.mutability != Mutability::Not {
        return Err("mutable global allocations are unsupported in constants".into());
    }
    let byte_len = u64::from(width / 8);
    let end = offset
        .bytes()
        .checked_add(byte_len)
        .ok_or("global allocation constant offset overflows")?;
    if end > alloc.size().bytes() {
        return Err(format!(
            "global allocation constant range [{}..{end}) exceeds allocation size {}",
            offset.bytes(),
            alloc.size().bytes()
        ));
    }
    let range = AllocRange {
        start: offset,
        size: Size::from_bytes(byte_len),
    };
    if !alloc.provenance().range_empty(range, cx) {
        return Err("provenance-bearing global allocation constants are unsupported".into());
    }
    let scalar = alloc
        .read_scalar(cx, range, false)
        .map_err(|err| format!("unreadable global allocation constant: {err:?}"))?;
    let mir::interpret::Scalar::Int(scalar_int) = scalar else {
        return Err("provenance-bearing global allocation constants are unsupported".into());
    };
    if scalar_int.size().bits() != u64::from(width) {
        return Err("global allocation constant width disagrees with its type".into());
    }
    Ok(scalar_int.to_bits_unchecked())
}

/// Extract MIR unary operators (`Not`, `Neg`, and `PtrMetadata`, which "Gets
/// the metadata `M` from a `*const`/`*mut`/`&`/`&mut`"; Profile v2 executes it
/// on single-level references and raw pointers).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1603-L1617
fn un_op(op: mir::UnOp) -> Result<ir::UnOp> {
    Ok(match op {
        mir::UnOp::Not => ir::UnOp::Not,
        mir::UnOp::Neg => ir::UnOp::Neg,
        mir::UnOp::PtrMetadata => ir::UnOp::PtrMetadata,
    })
}

/// Extract MIR cast kinds: `IntToInt`, `PtrToPtr` (raw-to-raw pointer casts;
/// `ir::Body::try_new` refuses reference sources),
/// `PointerWithExposedProvenance` ("An address-to-pointer cast that picks up
/// an exposed provenance", rendered as `ir::CastKind::IntToPtr`), and
/// `PointerCoercion::Unsize` (rendered as `ir::CastKind::Unsize`;
/// `ir::Body::try_new` admits only array-to-slice pointer/reference unsizing).
/// Pointer-expose, float, transmute, and subtype casts stay refused
/// exhaustively.
///
/// Every other `PointerCoercion` is refused outright rather than normalized.
/// Upstream says `ArrayToPointer` and `MutToConstPointer` "are allowed in
/// [`AnalysisPhase::Initial`] as they're needed for borrowck, but after that
/// are forbidden (including in all phases of runtime MIR)", because
/// `CleanupPostBorrowck` rewrites both: "just make them ordinary pointer casts
/// instead" (`*cast_kind = CastKind::PtrToPtr;`). Neither can therefore reach
/// `Runtime(PostCleanup)`, and the remaining coercions (`ReifyFnPointer`,
/// `UnsafeFnPointer`, and `ClosureFnPointer`) are unmodeled. Upstream also
/// notes that "reference-to-raw-ptr casts are translated into
/// `&raw mut/const *r`, i.e., they are not actually casts."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1491-L1532
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs#L44-L60
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/adjustment.rs#L10-L40
fn cast_kind(kind: mir::CastKind) -> Result<ir::CastKind> {
    match kind {
        mir::CastKind::IntToInt => Ok(ir::CastKind::IntToInt),
        mir::CastKind::PtrToPtr => Ok(ir::CastKind::PtrToPtr),
        mir::CastKind::PointerWithExposedProvenance => Ok(ir::CastKind::IntToPtr),
        mir::CastKind::PointerCoercion(
            rustc_middle::ty::adjustment::PointerCoercion::Unsize,
            _,
        ) => Ok(ir::CastKind::Unsize),
        mir::CastKind::PointerExposeProvenance
        | mir::CastKind::PointerCoercion(..)
        | mir::CastKind::FloatToInt
        | mir::CastKind::FloatToFloat
        | mir::CastKind::IntToFloat
        | mir::CastKind::FnPtrToPtr
        | mir::CastKind::Transmute
        | mir::CastKind::Subtype => Err(format!("unsupported cast kind: {kind:?}")),
    }
}

/// Preserve the ordinary MIR operators. In particular, ordinary shifts use
/// "RHS.rem_euclid(LHS::BITS)"; the unchecked shift variants have a different
/// UB contract and remain rejected, while `AddUnchecked`/`SubUnchecked`/
/// `MulUnchecked` match Lean's `BinOp` UB guards directly. The model interprets
/// these operators, including signed comparisons, division/remainder UB,
/// three-way comparison (`Cmp`), unchecked arithmetic, and wrapping or
/// `(T, bool)` overflowing arithmetic, rather than the adapter.
/// `Offset` ("The `ptr.offset` operator") "has the same semantics as
/// [`offset`](pointer::offset), except that the second parameter may be a
/// `usize` as well"; `ir::Body::try_new` admits only a sized raw-pointer
/// left operand with an `isize` right operand and matching destination.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1621-L1708
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1410-L1411
fn bin_op(op: mir::BinOp) -> Result<ir::BinOp> {
    Ok(match op {
        mir::BinOp::BitAnd => ir::BinOp::BitAnd,
        mir::BinOp::BitOr => ir::BinOp::BitOr,
        mir::BinOp::BitXor => ir::BinOp::BitXor,
        mir::BinOp::Shl => ir::BinOp::Shl,
        mir::BinOp::Shr => ir::BinOp::Shr,
        mir::BinOp::Add => ir::BinOp::Add,
        mir::BinOp::Sub => ir::BinOp::Sub,
        mir::BinOp::Mul => ir::BinOp::Mul,
        mir::BinOp::AddUnchecked => ir::BinOp::AddUnchecked,
        mir::BinOp::SubUnchecked => ir::BinOp::SubUnchecked,
        mir::BinOp::MulUnchecked => ir::BinOp::MulUnchecked,
        mir::BinOp::Div => ir::BinOp::Div,
        mir::BinOp::Rem => ir::BinOp::Rem,
        mir::BinOp::AddWithOverflow => ir::BinOp::AddWithOverflow,
        mir::BinOp::SubWithOverflow => ir::BinOp::SubWithOverflow,
        mir::BinOp::MulWithOverflow => ir::BinOp::MulWithOverflow,
        mir::BinOp::Eq => ir::BinOp::Eq,
        mir::BinOp::Ne => ir::BinOp::Ne,
        mir::BinOp::Lt => ir::BinOp::Lt,
        mir::BinOp::Le => ir::BinOp::Le,
        mir::BinOp::Gt => ir::BinOp::Gt,
        mir::BinOp::Ge => ir::BinOp::Ge,
        mir::BinOp::Cmp => ir::BinOp::Cmp,
        mir::BinOp::Offset => ir::BinOp::Offset,
        other => return Err(format!("unsupported binary operator: {other:?}")),
    })
}

/// `Use` "yields the operand unchanged, except for a potential retag."
/// `rustc` lowers ordinary assignments to `Rvalue::Use(_, WithRetag::Yes)`,
/// which in Miri (`Miri/Interpreter/Rvalue.lean` + `ValidityVisitor.lean`)
/// invokes `retagSafePointer` only on safe-pointer types (`&T`, `&mut T`,
/// `Box<T>`). `ir::Body::try_new` admits `with_retag == true` only when
/// `dst_ty.is_retag_noop()`, so future pointer/reference extensions fail
/// closed until retagging is modeled. Binary operands may have different types
/// for shifts; no casts are inserted.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1365
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1403-L1443
fn rvalue<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    value: &mir::Rvalue<'tcx>,
) -> Result<ir::Rvalue> {
    Ok(match value {
        mir::Rvalue::Use(op, with_retag) => {
            let op_ty = ty(tcx, op.ty(local_decls, tcx))?;
            let operand_ir = operand(tcx, typing_env, op)?;
            if with_retag.yes() && !op_ty.is_retag_noop() {
                ir::Rvalue::UseRetag {
                    operand: operand_ir,
                }
            } else {
                ir::Rvalue::Use {
                    operand: operand_ir,
                    with_retag: with_retag.yes(),
                }
            }
        }
        mir::Rvalue::BinaryOp(op, values) => ir::Rvalue::Binary {
            op: bin_op(*op)?,
            left: operand(tcx, typing_env, &values.0)?,
            right: operand(tcx, typing_env, &values.1)?,
        },
        mir::Rvalue::UnaryOp(op, value) => ir::Rvalue::Unary {
            op: un_op(*op)?,
            operand: operand(tcx, typing_env, value)?,
        },
        mir::Rvalue::Cast(mir::CastKind::Transmute, value, target_ty) => {
            if let Some(opnd) = try_peel_box_raw_ptr_transmute(
                tcx,
                typing_env,
                local_decls,
                value,
                *target_ty,
            )? {
                ir::Rvalue::Cast {
                    cast_kind: ir::CastKind::BoxAsRawPtr,
                    operand: opnd,
                    ty: ty(tcx, *target_ty)?,
                }
            } else {
                ir::Rvalue::Cast {
                    cast_kind: cast_kind(mir::CastKind::Transmute)?,
                    operand: operand(tcx, typing_env, value)?,
                    ty: ty(tcx, *target_ty)?,
                }
            }
        }
        mir::Rvalue::Cast(kind, value, target_ty) => ir::Rvalue::Cast {
            cast_kind: cast_kind(*kind)?,
            operand: operand(tcx, typing_env, value)?,
            ty: ty(tcx, *target_ty)?,
        },
        mir::Rvalue::Discriminant(p) => ir::Rvalue::Discriminant {
            place: place(tcx, p)?,
        },
        // `Ref` "Creates a reference of the indicated kind to the place";
        // its semantics "are essentially entirely a part of the aliasing
        // model." Profile v2 has no aliasing model, so `ir::Body::try_new`
        // admits only unprojected or `(*ref)` reborrow places, and
        // `ir::validate_local_tys_with_exemptions` refuses every body that
        // mixes reference and non-fake raw-pointer locals. `BorrowKind::Shared`
        // ("Data must be immutable and is aliasable") and `Mut` ("Data is
        // mutable and not aliasable") map to `ir::Mutability`; `Fake` borrows,
        // which `CleanupPostBorrowck` turns into `Nop`s, stay refused.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1372-L1379
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L149-L176
        mir::Rvalue::Ref(_region, borrow_kind, p) => {
            let mutability = match borrow_kind {
                mir::BorrowKind::Shared => ir::Mutability::Shared,
                mir::BorrowKind::Mut { .. } => ir::Mutability::Mut,
                mir::BorrowKind::Fake(_) => {
                    return Err(format!("unsupported fake borrow: {borrow_kind:?}"));
                }
            };
            ir::Rvalue::Ref {
                mutability,
                place: place(tcx, p)?,
            }
        }
        // `RawPtr` "Creates a raw pointer with the indicated mutability to the
        // place" and "is generated by pointer casts like `&v as *const _` or
        // raw borrow expressions like `&raw const v`." `RawPtrKind::Const` and
        // `RawPtrKind::Mut` map to `ir::Mutability`. `FakeForPtrMetadata`
        // ("Creates a raw pointer to a place that will only be used to access
        // its metadata, not the data behind the pointer. Note that this
        // limitation is *not* enforced by the validator."; "In terms of the
        // operational semantics (i.e., Miri), this is equivalent to
        // `RawPtrKind::Mut`, but will never incur a retag.") lowers to
        // `ir::Rvalue::FakeAddressOf`, and `ir::Body::try_new` enforces the
        // single-purpose `PtrMetadata` discipline (`isFakePtrMetadataLocalV2`).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1394-L1401
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L180-L192
        mir::Rvalue::RawPtr(raw_kind, p) => match raw_kind {
            mir::RawPtrKind::Const => ir::Rvalue::AddressOf {
                mutability: ir::Mutability::Shared,
                place: place(tcx, p)?,
            },
            mir::RawPtrKind::Mut => ir::Rvalue::AddressOf {
                mutability: ir::Mutability::Mut,
                place: place(tcx, p)?,
            },
            mir::RawPtrKind::FakeForPtrMetadata => ir::Rvalue::FakeAddressOf {
                place: place(tcx, p)?,
            },
        },
        mir::Rvalue::Repeat(op, count) => {
            let op_ir = operand(tcx, typing_env, op)?;
            let elem_ty = ty(tcx, op.ty(local_decls, tcx))?;
            let count_u64 = count
                .try_to_target_usize(tcx)
                .ok_or_else(|| format!("unevaluated repeat count in {value:?}"))?;
            let count_usize = usize::try_from(count_u64)
                .map_err(|_| format!("repeat count {count_u64} overflows usize in {value:?}"))?;
            ir::Rvalue::Repeat {
                operand: op_ir,
                elem_ty,
                count: count_usize,
            }
        }
        // `Aggregate` "Creates an aggregate value, like a tuple or struct."
        // Arrays lower to `ir::Rvalue::AggregateArray`, and tuples (including
        // the empty unit tuple `()`) lower to `ir::Rvalue::AggregateTuple`,
        // except a tuple [`tuple_ty`] lowers to a struct, which lowers to
        // `ir::Rvalue::AggregateStruct` of that struct. For
        // `AggregateKind::Adt(def, variant, ..)`, "The second field is the
        // variant index. It's equal to 0 for struct and union expressions."
        // Among non-local structs, only sysroot
        // `core::ops::range::{RangeTo, RangeFrom, Range}` lang-item structs are
        // admitted (see [`core_range`]), requiring `VariantIdx::ZERO` and the
        // matching field count (`1` for `RangeTo`/`RangeFrom`, `2` for
        // `Range`): `usize` ranges lower to `ir::Rvalue::AggregateRange*` while
        // non-`usize` owned-data ranges lower to `ir::Rvalue::AggregateStruct`;
        // the active-field slot is for unions and must be `None`.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1445-L1453
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1546-L1556
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L77-L89
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L192-L201
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/range.rs#L276-L285
        mir::Rvalue::Aggregate(agg_kind, ops) => match &**agg_kind {
            mir::AggregateKind::Array(elem_ty) => {
                let elem_ir = ty(tcx, *elem_ty)?;
                let mut elems = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    elems.push(operand(tcx, typing_env, op)?);
                }
                ir::Rvalue::AggregateArray {
                    elem_ty: elem_ir,
                    elems,
                }
            }
            mir::AggregateKind::Tuple => {
                let mut fields = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    fields.push(operand(tcx, typing_env, op)?);
                }
                // A tuple lowered to a struct ([`tuple_ty`]) is built as that
                // struct, from the same operands in the same order.
                let tuple_raw =
                    ty::Ty::new_tup_from_iter(tcx, ops.iter().map(|op| op.ty(local_decls, tcx)));
                match ty(tcx, tuple_raw)? {
                    ty_ir @ ir::Ty::Struct(_) => ir::Rvalue::AggregateStruct { ty: ty_ir, fields },
                    _ => ir::Rvalue::AggregateTuple { fields },
                }
            }
            // For `AggregateKind::Adt`, "The second field is the variant
            // index. It's equal to 0 for struct and union expressions. The
            // last field is the active field number and is present only for
            // union expressions". A crate-local struct aggregate therefore has
            // variant `0` and no active field, and its operands are indexed
            // by `FieldIdx`. The user type annotation index is a borrowck-only
            // annotation: `CleanupPostBorrowck` runs
            // `body.user_type_annotations.raw.clear();`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1550-L1556
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/cleanup_post_borrowck.rs#L81
            // A variant of a payload enum: a crate-local enum with a variant
            // that has fields, or `core::result::Result`. (`Option` is below.)
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if tcx.adt_def(*adt_did).is_enum()
                    && ((adt_did.is_local()
                        && tcx.adt_def(*adt_did).variants().iter().any(|v| !v.fields.is_empty()))
                        || core_def_path(tcx, *adt_did).as_deref()
                            == Some("core::result::Result")) =>
            {
                let enum_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                adt_enum_aggregate(tcx, typing_env, enum_raw, *variant, &ops.raw)?
            }
            // A variant of a crate-local fieldless enum (`ty` admits it as
            // `ir::Ty::Enum` only when no variant has fields, see above). Its
            // aggregate has no operands, and its value is the variant itself
            // (`Trusted.MirSemantics.evalFieldlessEnumAggregateV2`), whose
            // discriminant becomes the tag only when the value is stored.
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if adt_did.is_local() && tcx.adt_def(*adt_did).is_enum() && substs.is_empty() =>
            {
                let enum_ir = ty(tcx, ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs))?;
                if !matches!(enum_ir, ir::Ty::Enum(_)) || !ops.is_empty() {
                    return Err(format!("unsupported fieldless enum aggregate: {value:?}"));
                }
                ir::Rvalue::AggregateAdtEnum {
                    ty: enum_ir,
                    variant_idx: variant.as_usize(),
                    fields: Vec::new(),
                }
            }
            mir::AggregateKind::Adt(adt_did, variant, substs, _user_ty, active_field)
                if adt_did.is_local() && tcx.adt_def(*adt_did).is_struct() =>
            {
                if variant.as_usize() != 0 || active_field.is_some() {
                    return Err(format!("unsupported struct aggregate: {value:?}"));
                }
                let struct_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                let struct_ir = ty(tcx, struct_raw)?;
                let mut fields = Vec::with_capacity(ops.len());
                for op in ops.iter() {
                    fields.push(operand(tcx, typing_env, op)?);
                }
                ir::Rvalue::AggregateStruct { ty: struct_ir, fields }
            }
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None) if substs.len() == 1 => {
                let Some(arg_ty) = substs[0].as_type() else {
                    return Err(format!("unsupported ADT aggregate: {value:?}"));
                };
                if let Some(range) = core_range(tcx, *adt_did) {
                    if *variant != rustc_abi::VariantIdx::ZERO || !tcx.adt_def(*adt_did).is_struct()
                    {
                        return Err(format!("unsupported ADT aggregate: {value:?}"));
                    }
                    let range_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                    match (ty(tcx, range_raw)?, range, ops.len()) {
                        (ir::Ty::RangeTo { elem }, CoreRange::To, 1) => {
                            let op =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(0)])?;
                            ir::Rvalue::AggregateRangeTo { elem_ty: *elem, end: op }
                        }
                        (ir::Ty::RangeFrom { elem }, CoreRange::From, 1) => {
                            let op =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(0)])?;
                            ir::Rvalue::AggregateRangeFrom { elem_ty: *elem, start: op }
                        }
                        (ir::Ty::Range { elem }, CoreRange::Range, 2) => {
                            let start =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(0)])?;
                            let end =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(1)])?;
                            ir::Rvalue::AggregateRange { elem_ty: *elem, start, end }
                        }
                        (struct_ir @ ir::Ty::Struct(_), CoreRange::To | CoreRange::From, 1)
                        | (struct_ir @ ir::Ty::Struct(_), CoreRange::Range, 2) => {
                            let mut fields = Vec::with_capacity(ops.len());
                            for op in ops.iter() {
                                fields.push(operand(tcx, typing_env, op)?);
                            }
                            ir::Rvalue::AggregateStruct { ty: struct_ir, fields }
                        }
                        _ => return Err(format!("unsupported ADT aggregate: {value:?}")),
                    }
                } else if is_core_option(tcx, *adt_did)
                    && matches!(
                        ty(tcx, ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs))?,
                        ir::Ty::AdtEnum(_)
                    )
                {
                    // An `Option<T>` without a `MirTy.option` layout is a
                    // payload enum (`ty_in`).
                    let enum_raw = ty::Ty::new_adt(tcx, tcx.adt_def(*adt_did), substs);
                    adt_enum_aggregate(tcx, typing_env, enum_raw, *variant, &ops.raw)?
                } else if is_core_option(tcx, *adt_did) {
                    let elem_ty = ty(tcx, arg_ty)?;
                    match (variant.as_usize(), ops.len()) {
                        (0, 0) => ir::Rvalue::AggregateOption {
                            variant_idx: 0,
                            inner_ty: elem_ty,
                            payload: None,
                        },
                        (1, 1) => {
                            let op =
                                operand(tcx, typing_env, &ops[rustc_abi::FieldIdx::from_u32(0)])?;
                            ir::Rvalue::AggregateOption {
                                variant_idx: 1,
                                inner_ty: elem_ty,
                                payload: Some(Box::new(op)),
                            }
                        }
                        _ => return Err(format!("unsupported ADT aggregate: {value:?}")),
                    }
                } else {
                    return Err(format!("unsupported non-core ADT aggregate: {value:?}"));
                }
            }
            // `core::cmp::Ordering` (`#[lang = "Ordering"]`, `#[repr(i8)]` with
            // `Less = -1`, `Equal = 0`, `Greater = 1`;
            // `library/core/src/cmp.rs:400-415`, `rust-lang/rust`
            // `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) lowers its zero-field
            // variant aggregates to `ir::Rvalue::AggregateOrdering` keyed by
            // `adt.discriminant_for_variant` rather than variant index order.
            mir::AggregateKind::Adt(adt_did, variant, substs, _, None)
                if substs.is_empty()
                    && ops.is_empty()
                    && tcx.is_lang_item(*adt_did, rustc_hir::LangItem::OrderingEnum) =>
            {
                let adt = tcx.adt_def(*adt_did);
                if !adt.is_enum() {
                    return Err(format!("unsupported non-enum Ordering aggregate: {value:?}"));
                }
                let discr = adt.discriminant_for_variant(tcx, *variant);
                let discr_ty = int_ty(discr.ty)?;
                if discr_ty
                    != (IntTy {
                        width: IntWidth::I8,
                        signed: true,
                    })
                {
                    return Err(format!(
                        "Ordering aggregate discriminant type disagrees with i8: {discr_ty:?}"
                    ));
                }
                let tag_bits = u8::try_from(discr.val).map_err(|_| {
                    format!("Ordering aggregate discriminant {:#x} exceeds i8", discr.val)
                })?;
                if !matches!(tag_bits, 0 | 1 | 0xff) {
                    return Err(format!(
                        "invalid Ordering aggregate discriminant {tag_bits:#x}"
                    ));
                }
                ir::Rvalue::AggregateOrdering { tag_bits }
            }
            _ => return Err(format!("unsupported rvalue aggregate: {value:?}")),
        },
        other => return Err(format!("unsupported rvalue: {other:?}")),
    })
}

/// Storage markers survive capture (`"Using a local in any way (not only
/// reading/writing from it) while it is unallocated is UB."`).
/// `PlaceMention` survives capture because `-Zmir-preserve-ub` disables
/// `RemovePlaceMention`. Unprojected `Sized` locals are recorded as
/// [`ir::Statement::PlaceMention`], validated as `Sized` in
/// [`ir::Body::try_new`], and lowered to `StatementKind.nop` matching Miri
/// (`eval_place` + `local_to_place` check only local bounds without `.access()`
/// or loading memory; see `Trusted/MirSemantics.lean` and
/// `Trusted/MirAst/Statements.lean`). A mention with projections (`"When
/// executed at runtime, this computes the given place, but then discards it
/// without doing a load."`) can dereference pointers or project fields, so it
/// is recorded as [`ir::Statement::PlaceMentionPlace`] and lowered to
/// `StatementKind.placeMention`, which Profile v2 evaluates as a non-moving
/// read. `Nop` alone has no effect.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L364-L393
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L442-L443
fn statement<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    stmt: &mir::StatementKind<'tcx>,
) -> Result<ir::Statement> {
    Ok(match stmt {
        mir::StatementKind::Assign(value) => {
            let p = place(tcx, &value.0)?;
            let rv = rvalue(tcx, typing_env, local_decls, &value.1)?;
            if p.projection.is_empty() {
                ir::Statement::Assign {
                    local: p.local,
                    value: rv,
                }
            } else {
                ir::Statement::AssignPlace { place: p, value: rv }
            }
        }
        mir::StatementKind::StorageLive(local) => ir::Statement::StorageLive {
            local: local.as_u32(),
        },
        mir::StatementKind::StorageDead(local) => ir::Statement::StorageDead {
            local: local.as_u32(),
        },
        mir::StatementKind::PlaceMention(mention) => {
            if mention.projection.is_empty() {
                ir::Statement::PlaceMention {
                    local: mention.local.as_u32(),
                }
            } else {
                ir::Statement::PlaceMentionPlace {
                    place: place(tcx, mention)?,
                }
            }
        }
        mir::StatementKind::Nop => ir::Statement::Nop,
        other => return Err(format!("unsupported statement: {other:?}")),
    })
}

// RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls after capture.
/// Fail closed on `TerminatorKind::Call` with `CallSource::Use` before any
/// future `Call` lowering can run.
///
/// Under `#![feature(ergonomic_clones)]`, `rustc_codegen_ssa` runs
/// `optimize_use_clone` after `Runtime(PostCleanup)` capture (`"Replace
/// `clone` calls that come from `use` statements with direct copies if
/// possible."`), which can rewrite `CallSource::Use` calls on `&T` (`T: Copy`)
/// to bitwise copies even when `<T as Clone>::clone` is non-trivial, diverging
/// from captured MIR and Miri.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L217-L224
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L350-L407
fn check_call_source(call_source: mir::CallSource) -> Result<()> {
    match call_source {
        mir::CallSource::Use => Err(
            "CallSource::Use call terminators are unsupported: post-capture \
             optimize_use_clone may rewrite Clone::clone to a bitwise copy \
             for Copy types, diverging from captured MIR"
                .into(),
        ),
        mir::CallSource::Normal
        | mir::CallSource::OverloadedOperator
        | mir::CallSource::MatchCmp
        | mir::CallSource::Misc => Ok(()),
    }
}

/// The crate that defines the `Sized` lang item, when that crate is the
/// sysroot `core`.
///
/// `Sized` is a `core` lang item (`LangItem::Sized`, `sym::sized`, a
/// `Target::Trait`) that every crate linking `core` resolves. The crate
/// defining it must be external (`!is_local()`) and named `core`:
/// `capture.rs` refuses crate-local lang items before extraction (`"Defined
/// lang items can come from the current crate or its dependencies"`), and
/// `verify_sysroot_only_crates` admits only external crates whose artifacts
/// match the authenticated target sysroot by `(st_dev, st_ino)`, with no
/// `--extern` flags or search paths. The returned crate is therefore the
/// authenticated sysroot `core`, and a `#![no_core]` crate (which must define
/// `Sized` itself) yields `None`.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L155
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L20-L29
pub(crate) fn sysroot_core_crate(tcx: TyCtxt<'_>) -> Option<rustc_span::def_id::CrateNum> {
    let sized = tcx.lang_items().get(rustc_hir::LangItem::Sized)?;
    if sized.is_local() || tcx.crate_name(sized.krate) != rustc_span::sym::core {
        return None;
    }
    Some(sized.krate)
}

/// The semantic path of `def` if, and only if, `def` belongs to the
/// authenticated sysroot `core` crate.
///
/// Capture identifies the closed [`ir::CoreCallOp`] table by printed path,
/// so the path is trusted only after `def` is pinned to sysroot `core`.
/// Matching on `tcx.crate_name(def.krate) == "core"` alone is unsound: a
/// target crate compiled with `--crate-name=core` is itself named `core`,
/// and `def_path_str` prints crate-local paths without a crate prefix (see
/// [`item_identity`]), so a local `mod core { mod ops { .. } }` would print
/// as `core::ops::..`. This function therefore requires:
///
/// - `!def.is_local()`: `is_local` "Returns whether the item is defined in
///   the crate currently being compiled", which is exactly the spoofing case;
/// - `def.krate == sysroot_core_crate(tcx)`: the crate defining the `Sized`
///   lang item, which [`sysroot_core_crate`] pins to an external,
///   sysroot-authenticated crate named `core`.
///
/// The printed path uses the same trimming- and reexport-free printer as
/// [`item_identity`], so a public reexport cannot stand in for the defining
/// path.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/def_id.rs#L291-L295
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2191-L2210
pub(crate) fn core_def_path(tcx: TyCtxt<'_>, def: DefId) -> Option<String> {
    if def.is_local() || Some(def.krate) != sysroot_core_crate(tcx) {
        return None;
    }
    Some(canonical_def_path(tcx, def))
}

/// The semantic path of `def` if, and only if, `def` belongs to the sysroot
/// `alloc` crate or, via [`core_def_path`], to the authenticated sysroot
/// `core` crate.
///
/// Modeled library items (`Vec`, `Box`, `Global`, and the `Vec`/`Box`
/// methods in `core_call_op`) are matched by these paths. A local item is
/// never accepted, even when the local crate is itself named `core` or
/// `alloc`, because `def_path_str` prints crate-local paths without a crate
/// prefix (see [`core_def_path`]). `verify_sysroot_only_crates` admits only
/// external crates whose artifacts match the authenticated target sysroot,
/// so the external crate named `alloc` is the sysroot `alloc`.
fn core_or_alloc_def_path(tcx: TyCtxt<'_>, def: DefId) -> Option<String> {
    if def.is_local() {
        return None;
    }
    if tcx.crate_name(def.krate).as_str() != "alloc" {
        return core_def_path(tcx, def);
    }
    Some(canonical_def_path(tcx, def))
}

fn is_global_allocator(tcx: TyCtxt<'_>, alloc_ty: ty::Ty<'_>) -> bool {
    match *alloc_ty.kind() {
        ty::Adt(adt, args) if args.is_empty() => {
            core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::alloc::Global")
        }
        _ => false,
    }
}

// RUSTC-WORKAROUND(#4367): match the private `Box`/`Unique`/`NonNull` fields
// that the rustc 1.98 `ElaborateBoxDerefs` transmute reaches through.
fn is_unique_ptr_ty(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Adt(adt, _) => matches!(
            core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("core::ptr::Unique" | "core::ptr::unique::Unique")
        ),
        _ => false,
    }
}

fn is_nonnull_ptr_ty(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Adt(adt, _) => matches!(
            core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("core::ptr::NonNull" | "core::ptr::non_null::NonNull")
        ),
        _ => false,
    }
}

/// Recognize the pointer temporary that `rustc`'s `ElaborateBoxDerefs` pass
/// introduces for each `*b` dereference of a `Box<P>` and lower it to
/// `CastKind::BoxAsRawPtr` of the box itself. The pass builds a `*const P`
/// temporary from a transmute of the box's `Unique<P>`/`NonNull<P>` pointer
/// field (`compiler/rustc_mir_transform/src/elaborate_box_derefs.rs`, lines
/// 23, 29-34, and 68-83, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// > let ptr_ty = Ty::new_imm_ptr(tcx, pointee);
///
/// > [PlaceElem::Field(FieldIdx::ZERO, unique_ty),
/// > PlaceElem::Field(FieldIdx::ZERO, nonnull_ty)]
///
/// (one line upstream)
///
/// > Rvalue::Cast(
/// >     CastKind::Transmute,
/// >     Operand::Copy(
/// >         Place::from(place.local)
/// >             .project_deeper(&build_projection(unique_ty, nonnull_ty),
/// > tcx),
/// >     ),
/// >     ptr_ty,
/// > ),
///
/// (the `project_deeper` line is wrapped here), so this matches exactly a
/// transmute of `<place>.0.0` (with `Unique` and
/// `NonNull` field types) of a `Box<P, Global>` place to a raw pointer to `P`.
/// `promote_box_as_ref` turns admitted uses into `CastKind::BoxAsRef`, and
/// `ir::check_cast_types` refuses the rest. Any other transmute is left to the
/// caller, which refuses it.
// RUSTC-WORKAROUND(#4367): peel rustc 1.98's `ElaborateBoxDerefs` transmute
// of `<box>.0.0`; rustc 1.99 lowers `*b` with `BoxDerefTransmute` instead.
fn try_peel_box_raw_ptr_transmute<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    local_decls: &mir::LocalDecls<'tcx>,
    value: &mir::Operand<'tcx>,
    target_ty: ty::Ty<'tcx>,
) -> Result<Option<ir::Operand>> {
    let ty::RawPtr(target_pointee, _) = *target_ty.kind() else {
        return Ok(None);
    };
    let (is_move, src_place) = match value {
        mir::Operand::Copy(p) => (false, p),
        mir::Operand::Move(p) => (true, p),
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => return Ok(None),
    };
    let proj = src_place.projection;
    if proj.len() < 2 {
        return Ok(None);
    }
    let prefix = &proj[..proj.len() - 2];
    let mir::ProjectionElem::Field(f0, uniq_ty) = proj[proj.len() - 2] else {
        return Ok(None);
    };
    let mir::ProjectionElem::Field(f1, nn_ty) = proj[proj.len() - 1] else {
        return Ok(None);
    };
    if f0.as_usize() != 0
        || f1.as_usize() != 0
        || !is_unique_ptr_ty(tcx, uniq_ty)
        || !is_nonnull_ptr_ty(tcx, nn_ty)
    {
        return Ok(None);
    }
    let mut place_ty = mir::PlaceTy::from_ty(local_decls[src_place.local].ty);
    for elem in prefix {
        place_ty = place_ty.projection_ty(tcx, *elem);
    }
    let ty::Adt(adt, args) = *place_ty.ty.kind() else {
        return Ok(None);
    };
    if !tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OwnedBox)
        || core_or_alloc_def_path(tcx, adt.did()).as_deref() != Some("alloc::boxed::Box")
        || !matches!(args.len(), 1 | 2)
        || !args.get(1).is_none_or(|a| {
            a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty))
        })
    {
        return Ok(None);
    }
    if args[0].as_type() != Some(target_pointee) {
        return Ok(None);
    }
    let _ = typing_env;
    let mut peeled_proj = Vec::with_capacity(prefix.len());
    for elem in prefix {
        match *elem {
            mir::ProjectionElem::Deref => peeled_proj.push(ir::PlaceElem::Deref),
            mir::ProjectionElem::Field(idx, field_ty) => peeled_proj.push(ir::PlaceElem::Field {
                index: idx.as_usize(),
                ty: ty(tcx, field_ty)?,
            }),
            other => {
                return Err(format!(
                    "unsupported Box projection `{other:?}` in `{src_place:?}`"
                ));
            }
        }
    }
    let peeled_ir = ir::Place {
        local: src_place.local.as_u32(),
        projection: peeled_proj,
    };
    Ok(Some(match (is_move, peeled_ir.projection.is_empty()) {
        (false, true) => ir::Operand::Copy {
            local: peeled_ir.local,
        },
        (false, false) => ir::Operand::CopyPlace { place: peeled_ir },
        (true, true) => ir::Operand::Move {
            local: peeled_ir.local,
        },
        (true, false) => ir::Operand::MovePlace { place: peeled_ir },
    }))
}

/// Which locals of `body` a statement, terminator, or debuginfo entry
/// mentions. `Visitor::visit_local` sees every mention, including storage
/// markers (`NonUseContext::StorageLive`/`StorageDead`), `PlaceMention`,
/// `Drop` places, `Index` projection operands, and debuginfo places
/// (`NonUseContext::VarDebugInfo`); local declarations themselves are not
/// mentions.
///
/// Panic-formatting exemption (`erasure`): blocks in `erasure.erased_blocks`
/// lower to empty `Terminator::Unsupported` blocks and locals in
/// `erasure.erased_locals` have no non-storage use outside them, so this skips
/// erased-local storage markers, erased-local `VarDebugInfo`, and erased-block
/// bodies except storage markers of non-erased locals (preserving fail-closed
/// refusal for unrelated dead locals whose scopes touch an erased block).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/visit.rs#L439-L459
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/visit.rs#L930-L939
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/visit.rs#L1072-L1091
fn mentioned_locals(body: &mir::Body<'_>, erasure: &PanicFormatErasure) -> Vec<bool> {
    use mir::visit::Visitor;
    struct Mentions<'a> {
        mentioned: Vec<bool>,
        erased_locals: &'a [bool],
    }
    impl<'tcx> Visitor<'tcx> for Mentions<'_> {
        fn visit_local(
            &mut self,
            local: mir::Local,
            context: mir::visit::PlaceContext,
            _location: mir::Location,
        ) {
            if matches!(
                context,
                mir::visit::PlaceContext::NonUse(mir::visit::NonUseContext::VarDebugInfo)
            ) && self.erased_locals[local.as_usize()]
            {
                return;
            }
            self.mentioned[local.as_usize()] = true;
        }
    }
    let mut mentions = Mentions {
        mentioned: vec![false; body.local_decls.len()],
        erased_locals: &erasure.erased_locals,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if erasure.erased_blocks[block.as_usize()] {
            for stmt in &data.statements {
                if let mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l) =
                    stmt.kind
                    && !erasure.erased_locals[l.as_usize()]
                {
                    mentions.mentioned[l.as_usize()] = true;
                }
            }
            continue;
        }
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            if erasure.is_erased_storage_stmt(&stmt.kind) {
                continue;
            }
            mentions.visit_statement(stmt, mir::Location { block, statement_index });
        }
        if let Some(term) = &data.terminator {
            mentions.visit_terminator(
                term,
                mir::Location {
                    block,
                    statement_index: data.statements.len(),
                },
            );
        }
    }
    for dbg in &body.var_debug_info {
        mentions.visit_var_debug_info(dbg);
    }
    mentions.mentioned
}

/// Refuse every use of a `&mut T` copied out from behind a shared reference
/// other than reading through it.
///
/// A match guard on `&mut self` sees a by-reference binding `b: &mut T`
/// through a shared reference `g = &b` (`& &mut T`). To read through it,
/// the `Derefer` pass copies the `&mut T` out into a temporary,
/// `_k = copy (*g)` ("`deref_copy`"), and the guard then reborrows that copy:
/// `&(*_k)`. `Trusted.MirSemantics.readPlaceV2` admits that copy, but the
/// model has no aliasing semantics, so two `&mut T` values to the same place
/// would be indistinguishable from unique ones. This check keeps the copy
/// read-only: besides its single definition and storage or debuginfo
/// markers, `_k` may appear only as `&(*_k)` or `&((*_k).f...)` (a shared
/// reborrow), as `copy ((*_k).f...)` (a field read), or, when `T` is a `bool`,
/// `char`, or integer, as `copy (*_k)` (a read of `T`). Every other use is
/// refused: a mutable or raw borrow, a write through `*_k`, a move or copy of
/// `_k` itself (into a call, an aggregate, the return place, or another
/// local), and a drop. `rustc`'s borrow checker already forbids writes through
/// `& &mut T` (E0594, E0596); this makes the model depend on that explicitly.
/// A copy of `*g` anywhere other than into a fresh non-argument local, and a
/// move of or write to `*g`, are refused too. Blocks in `erased_blocks` are
/// skipped because they lower to empty `Terminator::Unsupported` blocks and
/// never execute any deref copy in the lowered IR.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/deref_separator.rs#L1-L60
fn check_nested_mut_ref_copies(body: &mir::Body<'_>, erased_blocks: &[bool]) -> Result<()> {
    use mir::visit::{
        MutatingUseContext, NonMutatingUseContext, NonUseContext, PlaceContext, Visitor,
    };
    let is_shared_ref_to_mut_ref = |local: mir::Local| {
        matches!(
            body.local_decls[local].ty.kind(),
            ty::Ref(_, inner, Mutability::Not)
                if matches!(inner.kind(), ty::Ref(_, _, Mutability::Mut))
        )
    };
    let mut copies: BTreeMap<mir::Local, mir::Location> = BTreeMap::new();
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if erased_blocks[block.as_usize()] {
            continue;
        }
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            let mir::StatementKind::Assign(assign) = &stmt.kind else {
                continue;
            };
            let (dst, rv) = &**assign;
            let mir::Rvalue::Use(mir::Operand::Copy(src), _) = rv else {
                continue;
            };
            if src.projection.as_slice() != [mir::ProjectionElem::Deref]
                || !is_shared_ref_to_mut_ref(src.local)
            {
                continue;
            }
            let location = mir::Location { block, statement_index };
            if !dst.projection.is_empty()
                || dst.local.as_usize() <= body.arg_count
                || copies.insert(dst.local, location).is_some()
            {
                return Err(format!(
                    "{block:?} statement {statement_index}: a `&mut T` copied out of a \
                     `& &mut T` must be copied into a fresh local exactly once"
                ));
            }
        }
    }
    let nested: Vec<bool> = body.local_decls.indices().map(is_shared_ref_to_mut_ref).collect();
    if !nested.iter().any(|n| *n) {
        return Ok(());
    }
    let copy_sites: BTreeSet<mir::Location> = copies.values().copied().collect();
    // A copy `_k: &mut T` of a primitive `T` may also be read whole,
    // `copy (*_k)`, which yields a value that holds no reference.
    let scalar_copies: BTreeSet<mir::Local> = copies
        .keys()
        .copied()
        .filter(|k| {
            matches!(
                body.local_decls[*k].ty.kind(),
                ty::Ref(_, inner, Mutability::Mut)
                    if matches!(inner.kind(), ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_))
            )
        })
        .collect();
    struct Fence<'a> {
        copies: &'a BTreeMap<mir::Local, mir::Location>,
        copy_sites: &'a BTreeSet<mir::Location>,
        scalar_copies: &'a BTreeSet<mir::Local>,
        nested: &'a [bool],
        error: Option<String>,
    }
    impl<'tcx> Visitor<'tcx> for Fence<'_> {
        fn visit_place(
            &mut self,
            place: &mir::Place<'tcx>,
            context: PlaceContext,
            location: mir::Location,
        ) {
            // The `&mut T` slot `*g` itself may be copied out only by one of
            // the `copy_sites` collected above, and never moved or written.
            if self.nested[place.local.as_usize()]
                && !place.projection.is_empty()
                && self.error.is_none()
            {
                let allowed = match context {
                    PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy) => {
                        self.copy_sites.contains(&location)
                    }
                    PlaceContext::NonMutatingUse(NonMutatingUseContext::Move)
                    | PlaceContext::MutatingUse(_) => false,
                    _ => true,
                };
                if !allowed {
                    self.error = Some(format!(
                        "{location:?}: the `&mut T` behind a `& &mut T` may only be copied \
                         into a fresh local, not used as {context:?} of `{place:?}`"
                    ));
                }
            }
            let Some(def) = self.copies.get(&place.local) else {
                self.super_place(place, context, location);
                return;
            };
            let read_through = matches!(place.projection.first(), Some(mir::ProjectionElem::Deref))
                && place.projection[1..]
                    .iter()
                    .all(|elem| matches!(elem, mir::ProjectionElem::Field(..)));
            let allowed = match context {
                PlaceContext::MutatingUse(MutatingUseContext::Store) => {
                    place.projection.is_empty() && location == *def
                }
                PlaceContext::NonUse(
                    NonUseContext::StorageLive
                    | NonUseContext::StorageDead
                    | NonUseContext::VarDebugInfo,
                ) => place.projection.is_empty(),
                PlaceContext::NonMutatingUse(NonMutatingUseContext::SharedBorrow) => {
                    read_through
                }
                PlaceContext::NonMutatingUse(NonMutatingUseContext::Copy) => {
                    read_through
                        && (place.projection.len() >= 2
                            || self.scalar_copies.contains(&place.local))
                }
                _ => false,
            };
            if !allowed && self.error.is_none() {
                self.error = Some(format!(
                    "{:?}: a `&mut T` copied out of a `& &mut T` may only be reborrowed \
                     shared or read, not used as {context:?} of `{place:?}`",
                    location
                ));
            }
        }
    }
    let mut fence = Fence {
        copies: &copies,
        copy_sites: &copy_sites,
        scalar_copies: &scalar_copies,
        nested: &nested,
        error: None,
    };
    for (block, data) in body.basic_blocks.iter_enumerated() {
        if erased_blocks[block.as_usize()] {
            continue;
        }
        fence.visit_basic_block_data(block, data);
    }
    match fence.error {
        Some(err) => Err(err),
        None => Ok(()),
    }
}

/// Promote non-argument locals `_raw : *const P` (never `_0`, arguments, or
/// `*mut P`) whose only assignments are `try_peel_box_raw_ptr_transmute`
/// (`CastKind::BoxAsRawPtr` with matching pointee `P`) and whose only uses are
/// shared `Deref` projection reads, `UnOp::PtrMetadata`, or storage/mention
/// markers (`StorageLive`, `StorageDead`, `PlaceMention`) to `&P`
/// (`MirTy::Ref { Mutability::Shared, .. }`) via `CastKind::BoxAsRef`.
///
/// Locals escaped to calls, returned, stored in aggregates, cast/offset,
/// copied/retagged by value, or `&mut`/`&raw`-borrowed remain `.rawPtr` with
/// `CastKind::BoxAsRawPtr`. Such a body mixes the `Box` (which counts as a
/// reference, `ir::Ty::has_ref_v2`) with a raw-pointer local, so capture
/// refuses it.
///
/// The promoted temporary is the one `ElaborateBoxDerefs` substitutes for the
/// box in a `*b` place (`elaborate_box_derefs.rs:83`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`: `place.local = ptr_local;`),
/// so it denotes the same shared access to the boxed value as `&*b` in the
/// source program. `Trusted.MirSemantics.evalCastKindV2` checks the reference
/// validity of the boxed value when it evaluates the `BoxAsRef` cast.
// RUSTC-WORKAROUND(#4367): recover `&*b` from the raw-pointer temporary that
// rustc 1.98's `ElaborateBoxDerefs` introduces.
fn promote_box_as_ref(
    arg_count: usize,
    local_tys: &mut [ir::Ty],
    blocks: &mut [(Vec<ir::Statement>, RawTerminator)],
) {
    fn operand_mentions_local(op: &ir::Operand, lid: u32) -> bool {
        match op {
            ir::Operand::Copy { local } | ir::Operand::Move { local } => *local == lid,
            ir::Operand::CopyPlace { place } | ir::Operand::MovePlace { place } => {
                place.local == lid
            }
            ir::Operand::Constant { .. } => false,
        }
    }

    fn operand_only_shared_deref_reads(op: &ir::Operand, lid: u32) -> bool {
        match op {
            ir::Operand::Copy { local } | ir::Operand::Move { local } => *local != lid,
            ir::Operand::CopyPlace { place } => {
                place.local != lid || matches!(place.projection.as_slice(), [ir::PlaceElem::Deref])
            }
            ir::Operand::MovePlace { place } => place.local != lid,
            ir::Operand::Constant { .. } => true,
        }
    }

    fn rvalue_uses_safe_for_ref_promo(rv: &ir::Rvalue, lid: u32) -> bool {
        match rv {
            ir::Rvalue::Unary {
                op: ir::UnOp::PtrMetadata,
                operand,
            } => {
                matches!(
                    operand,
                    ir::Operand::Copy { local } | ir::Operand::Move { local } if *local == lid
                ) || operand_only_shared_deref_reads(operand, lid)
            }
            ir::Rvalue::Ref { mutability, place } => {
                place.local != lid
                    || (*mutability == ir::Mutability::Shared
                        && matches!(place.projection.as_slice(), [ir::PlaceElem::Deref]))
            }
            ir::Rvalue::AddressOf { place, .. } | ir::Rvalue::FakeAddressOf { place } => {
                place.local != lid
            }
            ir::Rvalue::Discriminant { place } => place.local != lid,
            ir::Rvalue::Use { operand, .. }
            | ir::Rvalue::UseRetag { operand }
            | ir::Rvalue::Unary { operand, .. }
            | ir::Rvalue::Cast { operand, .. }
            | ir::Rvalue::AggregateRangeTo { end: operand, .. }
            | ir::Rvalue::AggregateRangeFrom { start: operand, .. } => {
                operand_only_shared_deref_reads(operand, lid)
            }
            ir::Rvalue::Binary { left, right, .. } => {
                operand_only_shared_deref_reads(left, lid)
                    && operand_only_shared_deref_reads(right, lid)
            }
            ir::Rvalue::AggregateTuple { fields }
            | ir::Rvalue::AggregateArray { elems: fields, .. }
            | ir::Rvalue::AggregateStruct { fields, .. }
            | ir::Rvalue::AggregateAdtEnum { fields, .. } => {
                fields.iter().all(|f| operand_only_shared_deref_reads(f, lid))
            }
            ir::Rvalue::Repeat { operand, .. } => operand_only_shared_deref_reads(operand, lid),
            ir::Rvalue::AggregateRange { start, end, .. } => {
                operand_only_shared_deref_reads(start, lid)
                    && operand_only_shared_deref_reads(end, lid)
            }
            ir::Rvalue::AggregateOption { payload, .. } => {
                payload.as_deref().is_none_or(|p| operand_only_shared_deref_reads(p, lid))
            }
            ir::Rvalue::AggregateOrdering { .. } => true,
        }
    }

    if arg_count >= local_tys.len() {
        return;
    }
    for (lid_usize, local_ty) in local_tys.iter_mut().enumerate().skip(arg_count + 1) {
        let raw_ty = local_ty.clone();
        let ir::Ty::RawPtr {
            mutability: ir::Mutability::Shared,
            pointee,
        } = local_ty
        else {
            continue;
        };
        let lid = lid_usize as u32;
        let mut saw_box_cast = false;
        let mut eligible = true;

        'scan: for (statements, terminator) in blocks.iter() {
            for stmt in statements {
                match stmt {
                    ir::Statement::Assign { local, value } if *local == lid => match value {
                        ir::Rvalue::Cast {
                            cast_kind: ir::CastKind::BoxAsRawPtr,
                            operand,
                            ty,
                        } if *ty == raw_ty && !operand_mentions_local(operand, lid) => {
                            saw_box_cast = true;
                        }
                        _ => {
                            eligible = false;
                            break 'scan;
                        }
                    },
                    ir::Statement::Assign { value, .. } => {
                        if !rvalue_uses_safe_for_ref_promo(value, lid) {
                            eligible = false;
                            break 'scan;
                        }
                    }
                    ir::Statement::AssignPlace { place, value } => {
                        if place.local == lid || !rvalue_uses_safe_for_ref_promo(value, lid) {
                            eligible = false;
                            break 'scan;
                        }
                    }
                    // A mention reads its place, so it is admitted on the same
                    // terms as a copy operand.
                    ir::Statement::PlaceMentionPlace { place } => {
                        if place.local == lid
                            && !matches!(place.projection.as_slice(), [ir::PlaceElem::Deref])
                        {
                            eligible = false;
                            break 'scan;
                        }
                    }
                    ir::Statement::StorageLive { .. }
                    | ir::Statement::StorageDead { .. }
                    | ir::Statement::PlaceMention { .. }
                    | ir::Statement::Nop => {}
                }
            }
            let term_ok = match terminator {
                RawTerminator::LocalCall { args, dst, .. }
                | RawTerminator::InstanceCall { args, dst, .. }
                | RawTerminator::LocalCallNe { args, dst, .. }
                | RawTerminator::LocalCallVia { args, dst, .. } => {
                    *dst != lid && args.iter().all(|a| operand_only_shared_deref_reads(a, lid))
                }
                RawTerminator::Resolved(terminator) => match terminator {
                    ir::Terminator::SwitchInt { operand, .. } => {
                        operand_only_shared_deref_reads(operand, lid)
                    }
                    ir::Terminator::Assert { cond, .. } => {
                        operand_only_shared_deref_reads(cond, lid)
                    }
                    ir::Terminator::CoreCall { args, dst, .. } => {
                        dst.local != lid
                            && args.iter().all(|a| operand_only_shared_deref_reads(a, lid))
                    }
                    ir::Terminator::Call { args, dst, .. }
                    | ir::Terminator::CallNe { args, dst, .. }
                    | ir::Terminator::CallVia { args, dst, .. }
                    | ir::Terminator::SysrootCall { args, dst, .. }
                    | ir::Terminator::VtableCall { args, dst, .. } => {
                        *dst != lid && args.iter().all(|a| operand_only_shared_deref_reads(a, lid))
                    }
                    ir::Terminator::Drop { place, .. } => place.local != lid,
                    ir::Terminator::Goto { .. }
                    | ir::Terminator::Ret
                    | ir::Terminator::Unreachable
                    | ir::Terminator::Unsupported => true,
                },
            };
            if !term_ok {
                eligible = false;
                break 'scan;
            }
        }

        if saw_box_cast && eligible {
            let ref_ty = ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee: pointee.clone(),
            };
            *local_ty = ref_ty.clone();
            for (statements, _) in blocks.iter_mut() {
                for stmt in statements {
                    if let ir::Statement::Assign { local, value } = stmt
                        && *local == lid
                        && let ir::Rvalue::Cast { cast_kind, ty, .. } = value
                    {
                        *cast_kind = ir::CastKind::BoxAsRef;
                        *ty = ref_ty.clone();
                    }
                }
            }
        }
    }
}

/// The admitted `core::ops::range` structs.
#[derive(Clone, Copy)]
enum CoreRange {
    To,
    From,
    Range,
}

/// Classify `def` as sysroot `core::ops::range::{RangeTo, RangeFrom, Range}`
/// by lang item (`LangItem::{RangeTo, RangeFrom, Range}`, each a
/// `Target::Struct`), after pinning `def` to the authenticated sysroot `core`
/// as in [`core_def_path`]. The newer `core::range::{RangeFrom, Range}`
/// (`RangeFromCopy`, `RangeCopy`) are distinct lang items and stay refused.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L406-L421
fn core_range(tcx: TyCtxt<'_>, def: DefId) -> Option<CoreRange> {
    if def.is_local() || Some(def.krate) != sysroot_core_crate(tcx) {
        return None;
    }
    if tcx.is_lang_item(def, rustc_hir::LangItem::RangeTo) {
        Some(CoreRange::To)
    } else if tcx.is_lang_item(def, rustc_hir::LangItem::RangeFrom) {
        Some(CoreRange::From)
    } else if tcx.is_lang_item(def, rustc_hir::LangItem::Range) {
        Some(CoreRange::Range)
    } else {
        None
    }
}

/// Return `true` when `def` is sysroot
/// `core::ops::range::{RangeTo, RangeFrom, Range}`
/// (`LangItem::{RangeTo, RangeFrom, Range}`), pinned to the authenticated
/// sysroot `core` crate ([`core_range`]).
pub(crate) fn is_core_range(tcx: TyCtxt<'_>, def: DefId) -> bool {
    core_range(tcx, def).is_some()
}

/// Return `true` when `def` is sysroot `core::option::Option`
/// (`LangItem::Option`, `Target::Enum`), pinned to the authenticated sysroot
/// `core` crate as in [`core_def_path`].
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L390-L392
fn is_core_option(tcx: TyCtxt<'_>, def: DefId) -> bool {
    !def.is_local()
        && Some(def.krate) == sysroot_core_crate(tcx)
        && tcx.is_lang_item(def, rustc_hir::LangItem::Option)
}

fn parse_core_num_impl_method(path: &str) -> Option<(IntTy, &str)> {
    let rest = path.strip_prefix("core::num::<impl ")?;
    let (ty_name, method) = rest.split_once(">::")?;
    let ity = match ty_name {
        "u8" => IntTy {
            width: IntWidth::I8,
            signed: false,
        },
        "u16" => IntTy {
            width: IntWidth::I16,
            signed: false,
        },
        "u32" => IntTy {
            width: IntWidth::I32,
            signed: false,
        },
        "u64" => IntTy {
            width: IntWidth::I64,
            signed: false,
        },
        "u128" => IntTy {
            width: IntWidth::I128,
            signed: false,
        },
        "usize" => IntTy {
            width: IntWidth::Isize,
            signed: false,
        },
        "i8" => IntTy {
            width: IntWidth::I8,
            signed: true,
        },
        "i16" => IntTy {
            width: IntWidth::I16,
            signed: true,
        },
        "i32" => IntTy {
            width: IntWidth::I32,
            signed: true,
        },
        "i64" => IntTy {
            width: IntWidth::I64,
            signed: true,
        },
        "i128" => IntTy {
            width: IntWidth::I128,
            signed: true,
        },
        "isize" => IntTy {
            width: IntWidth::Isize,
            signed: true,
        },
        _ => return None,
    };
    Some((ity, method))
}

/// Map a returning call to a sysroot `core` or `alloc` function onto the
/// closed [`ir::CoreCallOp`] table, refusing every other callee.
///
/// The callee is identified by [`core_or_alloc_def_path`] (pinned to the
/// sysroot `alloc` or the authenticated sysroot `core`), after resolving a
/// `core`/`alloc` trait method to its impl, and the generic arguments select
/// the operand types. Each entry corresponds to one pinned `library/core`
/// definition; `ir::Body::try_new` checks argument and destination types,
/// and `Trusted.MirSemantics` states the operational semantics:
///
/// - `<[T]>::{len, is_empty, split_at, split_at_mut}` and
///   `core::ops::index::{Index::index, IndexMut::index_mut}` on `[T]` and
///   `[T; N]` for `Range<usize>` and `RangeFrom<usize>`;
/// - `<[T]>::get_unchecked::<I>`
///   (`get_unchecked<I>(&self, index: I) -> &I::Output`), admitted for
///   `I = Range<usize>`, `RangeTo<usize>`, `RangeFrom<usize>` (over integer
///   slices `[Int]`), or `usize` (over sized ref-free elements,
///   `SliceIndex<[T]>` in `library/core/src/slice/index.rs`);
///   `get_unchecked_mut` is not captured;
/// - `<*const T>::add` and `<*mut T>::add`: `pub const unsafe fn add(self,
///   count: usize) -> Self where T: Sized`;
/// - `core::num` inherent integer methods `unchecked_sub` (`usize` only),
///   `is_multiple_of` / `next_multiple_of` / `div_ceil` / `next_power_of_two`
///   (unsigned), `checked_{add, mul, sub, shl}`, `saturating_add`,
///   `wrapping_{shl, shr}`, `leading_zeros`, `count_ones`, `trailing_zeros`,
///   `overflowing_{add, sub, mul}`, `to_le_bytes`, and `from_le_bytes`;
/// - `core::cmp::{min, max}` on integers, `core::mem::replace`,
///   `core::mem::size_of` (types with a modeled Profile v2 layout),
///   `core::option::Option::<T>::{is_some, is_none, take, unwrap}`, and
///   structural `<[T; N] as core::cmp::PartialEq>::eq`.
///
/// It also maps the `Vec<T, Global>` and `Box<T, Global>` methods matched
/// below, whose contracts are stated in `Trusted.MirSemantics.AllocContracts`.
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L101-L138
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L639-L660
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L1953-L1992
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/index.rs#L237-L616
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/mod.rs#L383-L405
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/index.rs#L73-L179
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L811-L832
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L909-L930
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/uint_macros.rs#L84-L4085
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/int_macros.rs#L76-L3887
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L1034-L1078
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/mod.rs#L373-L932
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L632-L1903
///
/// Disjointness invariant for `--exclude-trait`: every admitted `core_call_op`
/// must remain free of trait dispatch into crate-local excluded impls; adding
/// any new `core`/`alloc` op whose bounds or body can invoke a trait method
/// must be checked against `ExclusionIndex::check_fn_ty` (which also rejects
/// non-local `FnDef`s whose elaborated `predicates_of` mention an excluded
/// trait or supertrait).
fn core_call_op<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<ir::CoreCallOp> {
    if let Some(op) = try_verify_sysroot_default_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    if let Some(op) = try_verify_sysroot_partial_eq_call(tcx, typing_env, def_id, fn_args)? {
        return Ok(op);
    }
    // `Index`/`IndexMut` on slices, `PartialEq::eq` on arrays, and every
    // `PartialEq::ne` are classified below by their trait method and generic
    // arguments. Resolving them would yield `core` impl paths that the closed
    // table does not list.
    let trait_level = core_or_alloc_def_path(tcx, def_id).as_deref()
        == Some("core::cmp::PartialEq::ne")
        || matches!(
            core_or_alloc_def_path(tcx, def_id).as_deref(),
            Some(
                "core::ops::index::Index::index"
                    | "core::ops::index::IndexMut::index_mut"
                    | "core::cmp::PartialEq::eq"
            )
        ) && fn_args
            .first()
            .and_then(|a| a.as_type())
            .is_some_and(|t| matches!(t.kind(), ty::Slice(_) | ty::Array(..)));
    let (def_id, fn_args) = if !trait_level
        && tcx.trait_of_assoc(def_id).is_some()
        && core_or_alloc_def_path(tcx, def_id).is_some()
    {
        if let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
            (inst.def_id(), inst.args)
        } else {
            (def_id, fn_args)
        }
    } else {
        (def_id, fn_args)
    };
    let Some(path) = core_or_alloc_def_path(tcx, def_id) else {
        return Err(format!(
            "external call to non-core/non-alloc def `{}` is unsupported",
            tcx.def_path_str(def_id)
        ));
    };
    let usize_int = IntTy {
        width: IntWidth::Isize,
        signed: false,
    };
    let usize_ty = ir::Ty::Int(usize_int);
    if let Some((ity, method)) = parse_core_num_impl_method(path.as_str()) {
        return match method {
            "is_multiple_of" if !ity.signed => Ok(ir::CoreCallOp::NumIsMultipleOf(ity)),
            "next_multiple_of" if !ity.signed => Ok(ir::CoreCallOp::NumNextMultipleOf(ity)),
            "div_ceil" if !ity.signed => Ok(ir::CoreCallOp::NumDivCeil(ity)),
            "checked_add" => Ok(ir::CoreCallOp::NumCheckedAdd(ity)),
            "checked_mul" => Ok(ir::CoreCallOp::NumCheckedMul(ity)),
            "checked_sub" => Ok(ir::CoreCallOp::NumCheckedSub(ity)),
            "checked_shl" => Ok(ir::CoreCallOp::NumCheckedShl(ity)),
            "saturating_add" => Ok(ir::CoreCallOp::NumSaturatingAdd(ity)),
            "wrapping_shl" => Ok(ir::CoreCallOp::NumWrappingShl(ity)),
            "wrapping_shr" => Ok(ir::CoreCallOp::NumWrappingShr(ity)),
            "leading_zeros" => Ok(ir::CoreCallOp::NumLeadingZeros(ity)),
            "count_ones" => Ok(ir::CoreCallOp::NumCountOnes(ity)),
            "trailing_zeros" => Ok(ir::CoreCallOp::NumTrailingZeros(ity)),
            "next_power_of_two" if !ity.signed => Ok(ir::CoreCallOp::NumNextPowerOfTwo(ity)),
            "overflowing_add" => Ok(ir::CoreCallOp::NumOverflowingAdd(ity)),
            "overflowing_sub" => Ok(ir::CoreCallOp::NumOverflowingSub(ity)),
            "overflowing_mul" => Ok(ir::CoreCallOp::NumOverflowingMul(ity)),
            "unchecked_sub" if ity == usize_int => Ok(ir::CoreCallOp::UsizeUncheckedSub),
            "to_le_bytes" => Ok(ir::CoreCallOp::IntToLeBytes { int_ty: ity }),
            "from_le_bytes" => Ok(ir::CoreCallOp::IntFromLeBytes { int_ty: ity }),
            _ => Err(format!("unsupported core call `{path}`")),
        };
    }
    match path.as_str() {
        "core::slice::<impl [T]>::len" => Ok(ir::CoreCallOp::SliceLen),
        "core::slice::<impl [T]>::get_unchecked" => {
            let idx_ty = fn_args
                .get(1)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing index type argument in {path}"))?;
            match ty(tcx, idx_ty)? {
                ir::Ty::RangeTo { elem: e } if *e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedRangeTo)
                }
                ir::Ty::RangeFrom { elem: e } if *e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedRangeFrom)
                }
                ir::Ty::Range { elem: e } if *e == usize_ty => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedRange)
                }
                ir::Ty::Int(ity) if ity == usize_int => {
                    Ok(ir::CoreCallOp::SliceGetUncheckedIndex)
                }
                other => Err(format!(
                    "unsupported get_unchecked index type {other:?}"
                )),
            }
        }
        "core::slice::<impl [T]>::is_empty" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            Ok(ir::CoreCallOp::SliceIsEmpty {
                elem: ty(tcx, elem_ty)?,
            })
        }
        "core::slice::<impl [T]>::split_at" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            Ok(ir::CoreCallOp::SliceSplitAt {
                mutability: ir::Mutability::Shared,
                elem: ty(tcx, elem_ty)?,
            })
        }
        "core::slice::<impl [T]>::split_at_mut" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing slice element type in {path}"))?;
            Ok(ir::CoreCallOp::SliceSplitAt {
                mutability: ir::Mutability::Mut,
                elem: ty(tcx, elem_ty)?,
            })
        }
        "core::ops::index::Index::index" | "core::ops::index::IndexMut::index_mut" => {
            let mutability = if path == "core::ops::index::IndexMut::index_mut" {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let self_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let idx_ty = fn_args
                .get(1)
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Idx type argument in {path}"))?;
            match (ty(tcx, self_ty)?, ty(tcx, idx_ty)?) {
                (ir::Ty::Slice { elem } | ir::Ty::Array { elem, .. }, ir::Ty::Range { elem: idx_e })
                    if *idx_e == usize_ty =>
                {
                    Ok(ir::CoreCallOp::SliceIndexRange {
                        mutability,
                        elem: *elem,
                    })
                }
                (
                    ir::Ty::Slice { elem } | ir::Ty::Array { elem, .. },
                    ir::Ty::RangeFrom { elem: idx_e },
                ) if *idx_e == usize_ty => Ok(ir::CoreCallOp::SliceIndexRangeFrom {
                    mutability,
                    elem: *elem,
                }),
                (s_ty, i_ty) => Err(format!(
                    "unsupported {path} receiver/index types ({s_ty:?}, {i_ty:?})"
                )),
            }
        }
        "core::cmp::min" | "core::cmp::max" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            match ty(tcx, arg_ty)? {
                ir::Ty::Int(ity) => Ok(if path == "core::cmp::min" {
                    ir::CoreCallOp::CmpMin(ity)
                } else {
                    ir::CoreCallOp::CmpMax(ity)
                }),
                other => Err(format!("unsupported {path} integer type {other:?}")),
            }
        }
        "core::mem::replace" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            Ok(ir::CoreCallOp::MemReplace {
                ty: ty(tcx, arg_ty)?,
            })
        }
        "core::mem::size_of" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            let ty_ir = ty(tcx, arg_ty)?;
            if !ty_ir.is_sized() || !ty_ir.is_supported_v2_local() {
                return Err(format!("unsupported {path} type {ty_ir:?}"));
            }
            let Some((expected_size, _)) = ty_ir.v2_layout() else {
                return Err(format!(
                    "unsupported {path} type {ty_ir:?} lacks v2 layout"
                ));
            };
            let layout = tcx
                .layout_of(typing_env.as_query_input(arg_ty))
                .map_err(|err| format!("failed to compute layout for {arg_ty:?}: {err}"))?;
            if layout.is_unsized() || layout.size.bytes() as usize != expected_size {
                return Err(format!(
                    "{path} layout (unsized={}, size={}) disagrees with \
                     modeled size {expected_size} for {ty_ir:?}",
                    layout.is_unsized(),
                    layout.size.bytes(),
                ));
            }
            Ok(ir::CoreCallOp::MemSizeOf { ty: ty_ir })
        }
        "core::mem::size_of_val" | "core::mem::align_of_val" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            let ty_ir = ty(tcx, arg_ty)?;
            match &ty_ir {
                ir::Ty::DynTrait { .. } | ir::Ty::Str => {}
                ir::Ty::Slice { elem } => {
                    if !(elem.is_sized_no_ref() || elem.is_owned_data()) {
                        return Err(format!(
                            "unsupported {path} slice element type {elem:?}"
                        ));
                    }
                    let ty::Slice(elem_raw) = *arg_ty.kind() else {
                        return Err(format!("expected slice type for {ty_ir:?} in {path}"));
                    };
                    let Some((expected_size, expected_align_log2)) = elem.v2_layout() else {
                        return Err(format!(
                            "unsupported {path} slice element type {elem:?} lacks v2 layout"
                        ));
                    };
                    let elem_layout = tcx
                        .layout_of(typing_env.as_query_input(elem_raw))
                        .map_err(|err| format!("failed to compute layout for {elem_raw:?}: {err}"))?;
                    if elem_layout.is_unsized()
                        || elem_layout.size.bytes() as usize != expected_size
                        || elem_layout.align.abi.bytes().trailing_zeros() != expected_align_log2
                    {
                        return Err(format!(
                            "{path} slice element layout disagrees with modeled layout for {elem:?}"
                        ));
                    }
                }
                sized => {
                    if !sized.is_sized() || !sized.is_supported_v2_local() {
                        return Err(format!("unsupported {path} type {sized:?}"));
                    }
                    let Some((expected_size, expected_align_log2)) = sized.v2_layout() else {
                        return Err(format!(
                            "unsupported {path} type {sized:?} lacks v2 layout"
                        ));
                    };
                    let layout = tcx
                        .layout_of(typing_env.as_query_input(arg_ty))
                        .map_err(|err| format!("failed to compute layout for {arg_ty:?}: {err}"))?;
                    if layout.is_unsized()
                        || layout.size.bytes() as usize != expected_size
                        || layout.align.abi.bytes().trailing_zeros() != expected_align_log2
                    {
                        return Err(format!(
                            "{path} layout disagrees with modeled layout for {sized:?}"
                        ));
                    }
                }
            }
            if path == "core::mem::size_of_val" {
                Ok(ir::CoreCallOp::MemSizeOfVal { ty: ty_ir })
            } else {
                Ok(ir::CoreCallOp::MemAlignOfVal { ty: ty_ir })
            }
        }
        "core::option::Option::<T>::is_some" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionIsSome {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::option::Option::<T>::is_none" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionIsNone {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::option::Option::<T>::take" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionTake {
                inner: ty(tcx, inner_ty)?,
            })
        }
        // `?`: `Try::branch` and `FromResidual::from_residual` on `Result` and
        // `Option`, resolved to their `core` impls, whose generic arguments
        // are the impls' (`[T, E]` for `impl<T, E> Try for Result<T, E>`;
        // `[T, E, F]` with `F: From<E>` for the impl of
        // `FromResidual<Result<Infallible, E>>` on `Result<T, F>`; and `[T]`
        // for the `Option<T>` impls).
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/result.rs#L2167-L2198
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L2769-L2798
        "<core::result::Result<T, E> as core::ops::try_trait::Try>::branch" => {
            let arg = |i: usize| {
                fn_args
                    .get(i)
                    .and_then(|a| a.as_type())
                    .ok_or_else(|| format!("missing type argument {i} in {path}"))
            };
            Ok(ir::CoreCallOp::TryBranchResult {
                ok: ty(tcx, arg(0)?)?,
                err: ty(tcx, arg(1)?)?,
            })
        }
        "<core::option::Option<T> as core::ops::try_trait::Try>::branch" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::TryBranchOption {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "<core::result::Result<T, F> as core::ops::try_trait::FromResidual<core::result::Result<core::convert::Infallible, E>>>::from_residual" => {
            let arg = |i: usize| {
                fn_args
                    .get(i)
                    .and_then(|a| a.as_type())
                    .ok_or_else(|| format!("missing type argument {i} in {path}"))
            };
            let (ok_raw, err_raw, out_err_raw) = (arg(0)?, arg(1)?, arg(2)?);
            // `Err(From::from(e))` is modeled only for the identity `From`
            // (`impl<T> From<T> for T`), when both error types are the same.
            if err_raw != out_err_raw {
                return Err(format!(
                    "`?` converting `{err_raw:?}` into `{out_err_raw:?}` with `From` is unsupported"
                ));
            }
            Ok(ir::CoreCallOp::FromResidualResult {
                ok: ty(tcx, ok_raw)?,
                err: ty(tcx, err_raw)?,
            })
        }
        "<core::option::Option<T> as core::ops::try_trait::FromResidual<core::option::Option<core::convert::Infallible>>>::from_residual" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::FromResidualOption {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::option::Option::<T>::unwrap" => {
            let inner_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Option inner type in {path}"))?;
            Ok(ir::CoreCallOp::OptionUnwrap {
                inner: ty(tcx, inner_ty)?,
            })
        }
        "core::ptr::const_ptr::<impl *const T>::add" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrAdd {
                mutability: ir::Mutability::Shared,
                pointee: ty(tcx, pt)?,
            })
        }
        "core::ptr::mut_ptr::<impl *mut T>::add" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrAdd {
                mutability: ir::Mutability::Mut,
                pointee: ty(tcx, pt)?,
            })
        }
        "core::cmp::PartialEq::eq" => {
            if fn_args.len() != 2 {
                return Err(format!(
                    "unexpected type argument count {} in {path}",
                    fn_args.len()
                ));
            }
            let self_raw = fn_args[0]
                .as_type()
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let rhs_raw = fn_args[1]
                .as_type()
                .ok_or_else(|| format!("missing Rhs type argument in {path}"))?;
            let self_ty = ty(tcx, self_raw)?;
            let rhs_ty = ty(tcx, rhs_raw)?;
            match (self_ty, rhs_ty) {
                (
                    ir::Ty::Array { elem: e1, len: n1 },
                    ir::Ty::Array { elem: e2, len: n2 },
                ) if e1 == e2 && n1 == n2 && e1.is_array_eq_elem_supported() => {
                    Ok(ir::CoreCallOp::ArrayEq {
                        elem: *e1,
                        len: n1,
                    })
                }
                (s, r) => Err(format!(
                    "unsupported PartialEq::eq types ({s:?}, {r:?})"
                )),
            }
        }
        "alloc::vec::Vec::<T>::new" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Vec element type in {path}"))?;
            Ok(ir::CoreCallOp::VecNew {
                elem: ty(tcx, elem_ty)?,
            })
        }
        "alloc::vec::Vec::<T>::with_capacity" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Vec element type in {path}"))?;
            Ok(ir::CoreCallOp::VecWithCapacity {
                elem: ty(tcx, elem_ty)?,
            })
        }
        "alloc::vec::Vec::<T, A>::len" | "alloc::vec::Vec::<T>::len" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecLen)
        }
        "alloc::vec::Vec::<T, A>::push" | "alloc::vec::Vec::<T>::push" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecPush)
        }
        "alloc::vec::Vec::<T, A>::resize" | "alloc::vec::Vec::<T>::resize" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            check_trivial_clone_arg(tcx, fn_args, &path)?;
            Ok(ir::CoreCallOp::VecResize)
        }
        "alloc::vec::Vec::<T, A>::extend_from_slice"
        | "alloc::vec::Vec::<T>::extend_from_slice" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            check_trivial_clone_arg(tcx, fn_args, &path)?;
            Ok(ir::CoreCallOp::VecExtendFromSlice)
        }
        "alloc::vec::Vec::<T, A>::reserve" | "alloc::vec::Vec::<T>::reserve" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecReserve)
        }
        "<alloc::vec::Vec<T, A> as core::ops::index::Index<I>>::index"
        | "<alloc::vec::Vec<T, A> as core::ops::Index<I>>::index" => {
            check_vec_index_usize_arg(fn_args, &path)?;
            check_alloc_global_arg(tcx, fn_args, 2, &path)?;
            Ok(ir::CoreCallOp::VecIndex)
        }
        "<alloc::vec::Vec<T, A> as core::ops::index::IndexMut<I>>::index_mut"
        | "<alloc::vec::Vec<T, A> as core::ops::IndexMut<I>>::index_mut" => {
            check_vec_index_usize_arg(fn_args, &path)?;
            check_alloc_global_arg(tcx, fn_args, 2, &path)?;
            Ok(ir::CoreCallOp::VecIndexMut)
        }
        "<alloc::vec::Vec<T, A> as core::ops::deref::Deref>::deref"
        | "<alloc::vec::Vec<T, A> as core::ops::Deref>::deref" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecDeref)
        }
        "<alloc::vec::Vec<T, A> as core::ops::deref::DerefMut>::deref_mut"
        | "<alloc::vec::Vec<T, A> as core::ops::DerefMut>::deref_mut" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::VecDerefMut)
        }
        "<alloc::boxed::Box<[T], A> as core::convert::From<alloc::vec::Vec<T, A>>>::from"
        | concat!(
            "alloc::vec::<impl core::convert::From<alloc::vec::Vec<T, A>> ",
            "for alloc::boxed::Box<[T], A>>::from"
        ) => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::BoxFromVec)
        }
        "<alloc::boxed::Box<T, A> as core::ops::deref::Deref>::deref"
        | "<alloc::boxed::Box<T, A> as core::ops::Deref>::deref" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::BoxDeref)
        }
        "<alloc::boxed::Box<T, A> as core::ops::deref::DerefMut>::deref_mut"
        | "<alloc::boxed::Box<T, A> as core::ops::DerefMut>::deref_mut" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            Ok(ir::CoreCallOp::BoxDerefMut)
        }
        "<alloc::boxed::Box<T, A> as core::clone::Clone>::clone"
        | "<alloc::boxed::Box<[T], A> as core::clone::Clone>::clone" => {
            check_alloc_global_arg(tcx, fn_args, 1, &path)?;
            check_trivial_clone_arg(tcx, fn_args, &path)?;
            Ok(ir::CoreCallOp::BoxClone)
        }
        "alloc::boxed::Box::<T>::new" => {
            let pt_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Box pointee type in {path}"))?;
            Ok(ir::CoreCallOp::BoxNew {
                pointee: ty(tcx, pt_ty)?,
            })
        }
        // `ne` with `Self == Rhs` on the structural primitive/array
        // fragment executes core's `!self.eq(other)` over that fragment.
        "core::cmp::PartialEq::ne" => {
            let self_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let rhs_raw = fn_args.get(1).and_then(|a| a.as_type()).unwrap_or(self_raw);
            let self_ty = ty(tcx, self_raw)?;
            let rhs_ty = ty(tcx, rhs_raw)?;
            if self_ty == rhs_ty && self_ty.is_array_eq_elem_supported() {
                Ok(ir::CoreCallOp::PartialEqNe { ty: self_ty })
            } else {
                Err(format!("unsupported PartialEq::ne types ({self_ty:?}, {rhs_ty:?})"))
            }
        }
        "core::clone::impls::<impl core::clone::Clone for bool>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone { ty: ir::Ty::Bool })
        }
        "core::clone::impls::<impl core::clone::Clone for char>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone { ty: ir::Ty::Char })
        }
        "core::clone::impls::<impl core::clone::Clone for i8>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I8, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i16>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I16, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i32>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I32, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i64>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I64, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for i128>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I128, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for isize>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: true }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u8>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I8, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u16>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I16, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u32>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I32, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u64>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I64, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for u128>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::I128, signed: false }),
            })
        }
        "core::clone::impls::<impl core::clone::Clone for usize>::clone" => {
            Ok(ir::CoreCallOp::ScalarClone {
                ty: ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: false }),
            })
        }
        "core::clone::Clone::clone" => {
            let self_raw = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing Self type argument in {path}"))?;
            let self_ty = ty(tcx, self_raw)?;
            if matches!(self_ty, ir::Ty::Bool | ir::Ty::Char | ir::Ty::Int(_)) {
                Ok(ir::CoreCallOp::ScalarClone { ty: self_ty })
            } else {
                Err(format!("unsupported core::clone::Clone::clone type {self_ty:?}"))
            }
        }
        _ => Err(format!("unsupported core/alloc call `{path}`")),
    }
}

/// Translate a non-cleanup `UnwindAction` 1:1 into [`ir::UnwindAction`].
///
/// Upstream: `Continue` is "No action is to be taken. Continue unwinding.",
/// `Unreachable` "Triggers undefined behavior if unwind happens.",
/// `Terminate(UnwindTerminateReason)` "Terminates the execution if unwind
/// happens.", and `Cleanup(BasicBlock)` names "Cleanups to be done."
/// `-Cpanic=abort` bodies carry `Unreachable`, and bodies that cannot unwind
/// through their ABI carry `Terminate(Abi)`. Each is preserved rather than
/// normalized to `Continue`, and `UnwindTerminateReason` (`Abi` vs
/// `InCleanup`) is preserved in the capture IR/JSON while
/// `Trusted.MirAst.UnwindAction.terminate` has no reason field. `Cleanup`
/// stays refused: cleanup blocks are refused separately and have no Profile v2
/// interpretation.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1027-L1055
fn unwind_action(unwind: mir::UnwindAction, what: &str) -> Result<ir::UnwindAction> {
    match unwind {
        mir::UnwindAction::Continue => Ok(ir::UnwindAction::Continue),
        mir::UnwindAction::Unreachable => Ok(ir::UnwindAction::Unreachable),
        mir::UnwindAction::Terminate(reason) => {
            let reason = match reason {
                mir::UnwindTerminateReason::Abi => ir::UnwindTerminateReason::Abi,
                mir::UnwindTerminateReason::InCleanup => ir::UnwindTerminateReason::InCleanup,
            };
            Ok(ir::UnwindAction::Terminate { reason })
        }
        mir::UnwindAction::Cleanup(_) => Err(format!("cleanup unwinds on {what} are unsupported")),
    }
}

fn mir_place_mentions_local(place: &mir::Place<'_>, lid: usize) -> bool {
    place.local.as_usize() == lid
        || place.projection.iter().any(|elem| match elem {
            mir::ProjectionElem::Index(v) => v.as_usize() == lid,
            _ => false,
        })
}

fn mir_operand_mentions_local(op: &mir::Operand<'_>, lid: usize) -> bool {
    match op {
        mir::Operand::Copy(p) | mir::Operand::Move(p) => mir_place_mentions_local(p, lid),
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => false,
    }
}

fn mir_rvalue_mentions_local(rv: &mir::Rvalue<'_>, lid: usize) -> bool {
    match rv {
        mir::Rvalue::Use(op, _)
        | mir::Rvalue::Repeat(op, _)
        | mir::Rvalue::Cast(_, op, _)
        | mir::Rvalue::UnaryOp(_, op)
        | mir::Rvalue::WrapUnsafeBinder(op, _) => mir_operand_mentions_local(op, lid),
        mir::Rvalue::BinaryOp(_, ops) => {
            mir_operand_mentions_local(&ops.0, lid) || mir_operand_mentions_local(&ops.1, lid)
        }
        mir::Rvalue::Ref(_, _, p)
        | mir::Rvalue::RawPtr(_, p)
        | mir::Rvalue::Discriminant(p)
        | mir::Rvalue::CopyForDeref(p)
        | mir::Rvalue::Reborrow(_, _, p) => mir_place_mentions_local(p, lid),
        mir::Rvalue::Aggregate(_, ops) => ops.iter().any(|op| mir_operand_mentions_local(op, lid)),
        mir::Rvalue::ThreadLocalRef(_) => false,
    }
}

fn mir_terminator_mentions_local(term: &mir::TerminatorKind<'_>, lid: usize) -> bool {
    match term {
        mir::TerminatorKind::Goto { .. }
        | mir::TerminatorKind::Return
        | mir::TerminatorKind::Unreachable
        | mir::TerminatorKind::UnwindResume
        | mir::TerminatorKind::UnwindTerminate(_)
        | mir::TerminatorKind::CoroutineDrop => false,
        mir::TerminatorKind::SwitchInt { discr, .. } => mir_operand_mentions_local(discr, lid),
        mir::TerminatorKind::Assert { cond, .. } => mir_operand_mentions_local(cond, lid),
        mir::TerminatorKind::Drop { place, .. } => mir_place_mentions_local(place, lid),
        mir::TerminatorKind::Call {
            func,
            args,
            destination,
            ..
        } => {
            mir_operand_mentions_local(func, lid)
                || args.iter().any(|a| mir_operand_mentions_local(&a.node, lid))
                || mir_place_mentions_local(destination, lid)
        }
        mir::TerminatorKind::TailCall { func, args, .. } => {
            mir_operand_mentions_local(func, lid)
                || args.iter().any(|a| mir_operand_mentions_local(&a.node, lid))
        }
        mir::TerminatorKind::Yield {
            value, resume_arg, ..
        } => mir_operand_mentions_local(value, lid) || mir_place_mentions_local(resume_arg, lid),
        mir::TerminatorKind::InlineAsm { operands, .. } => operands.iter().any(|op| match op {
            mir::InlineAsmOperand::In { value, .. } => mir_operand_mentions_local(value, lid),
            mir::InlineAsmOperand::Out { place, .. } => {
                place.as_ref().is_some_and(|p| mir_place_mentions_local(p, lid))
            }
            mir::InlineAsmOperand::InOut {
                in_value,
                out_place,
                ..
            } => {
                mir_operand_mentions_local(in_value, lid)
                    || out_place
                        .as_ref()
                        .is_some_and(|p| mir_place_mentions_local(p, lid))
            }
            mir::InlineAsmOperand::Const { .. }
            | mir::InlineAsmOperand::SymFn { .. }
            | mir::InlineAsmOperand::SymStatic { .. }
            | mir::InlineAsmOperand::Label { .. } => false,
        }),
        mir::TerminatorKind::FalseEdge { .. } | mir::TerminatorKind::FalseUnwind { .. } => true,
    }
}

/// Pre-lowering scan of `mir::Body` identifying `*const` temporaries written
/// exclusively by `Rvalue::RawPtr(RawPtrKind::FakeForPtrMetadata, (*base))`
/// and read exclusively by `UnOp::PtrMetadata`, mirroring
/// `Trusted.MirSemantics.isFakePtrMetadataLocalV2`. Blocks in `erased_blocks`
/// are skipped because they lower to empty `Terminator::Unsupported` blocks
/// and never reach the lowered IR; `ir::Body::try_new` independently re-checks
/// the lowered `ir::Block`s.
fn collect_mir_fake_ptr_metadata_locals(
    body: &mir::Body<'_>,
    local_tys: &[ir::Ty],
    erased_blocks: &[bool],
) -> BTreeSet<usize> {
    let mut out = BTreeSet::new();
    for (lid, lty) in local_tys.iter().enumerate() {
        if lid <= body.arg_count
            || !matches!(
                lty,
                ir::Ty::RawPtr {
                    mutability: ir::Mutability::Shared,
                    ..
                }
            )
        {
            continue;
        }
        let mut saw_fake_assign = false;
        let mut valid = true;
        'blocks: for (bb, block) in body.basic_blocks.iter_enumerated() {
            if erased_blocks[bb.as_usize()] {
                continue;
            }
            for stmt in &block.statements {
                match &stmt.kind {
                    mir::StatementKind::Assign(assign) => {
                        let (dst, rv) = &**assign;
                        if mir_place_mentions_local(dst, lid) {
                            let ok = dst.local.as_usize() == lid
                                && dst.projection.is_empty()
                                && match rv {
                                    mir::Rvalue::RawPtr(
                                        mir::RawPtrKind::FakeForPtrMetadata,
                                        src,
                                    ) => {
                                        let base_idx = src.local.as_usize();
                                        base_idx != lid
                                            && src.projection.as_ref()
                                                == [mir::ProjectionElem::Deref]
                                            && match local_tys.get(base_idx) {
                                                Some(
                                                    ir::Ty::Ref { pointee: pt, .. }
                                                    | ir::Ty::RawPtr { pointee: pt, .. },
                                                ) => {
                                                    !matches!(&**pt, ir::Ty::OverflowPair(_))
                                                        && *lty
                                                            == ir::Ty::RawPtr {
                                                                mutability: ir::Mutability::Shared,
                                                                pointee: pt.clone(),
                                                            }
                                                }
                                                _ => false,
                                            }
                                    }
                                    _ => false,
                                };
                            if !ok {
                                valid = false;
                                break 'blocks;
                            }
                            saw_fake_assign = true;
                        } else if mir_rvalue_mentions_local(rv, lid) {
                            let ok = match rv {
                                mir::Rvalue::UnaryOp(
                                    mir::UnOp::PtrMetadata,
                                    mir::Operand::Copy(p) | mir::Operand::Move(p),
                                ) => p.local.as_usize() == lid && p.projection.is_empty(),
                                _ => false,
                            };
                            if !ok {
                                valid = false;
                                break 'blocks;
                            }
                        }
                    }
                    mir::StatementKind::StorageLive(_)
                    | mir::StatementKind::StorageDead(_)
                    | mir::StatementKind::Nop
                    | mir::StatementKind::ConstEvalCounter
                    | mir::StatementKind::Coverage(_) => {}
                    mir::StatementKind::PlaceMention(p) => {
                        if mir_place_mentions_local(p, lid) {
                            valid = false;
                            break 'blocks;
                        }
                    }
                    _ => {
                        valid = false;
                        break 'blocks;
                    }
                }
            }
            if let Some(term) = &block.terminator
                && mir_terminator_mentions_local(&term.kind, lid)
            {
                valid = false;
                break 'blocks;
            }
        }
        if saw_fake_assign && valid {
            out.insert(lid);
        }
    }
    out
}

#[derive(Clone, Debug)]
pub(crate) struct DynTraitInfo<'tcx> {
    pub(crate) trait_id: u32,
    pub(crate) canonical_key: String,
    pub(crate) poly_principal: ty::PolyExistentialTraitRef<'tcx>,
    pub(crate) auto_traits: Vec<DefId>,
}

#[derive(Clone, Debug, Default)]
pub(crate) struct BodyDynInfo<'tcx> {
    pub(crate) dyn_traits: Vec<DynTraitInfo<'tcx>>,
    pub(crate) unsize_pairs: Vec<(u32, ty::Ty<'tcx>)>,
}

/// Check the `TraitDef` safety/modifier flags required for safe trait objects
/// and whole-crate trait admission.
pub(crate) fn check_trait_def_flags(
    tcx: TyCtxt<'_>,
    def: DefId,
    context: &str,
) -> Result<()> {
    let ty::TraitDef {
        def_id: _,
        impl_restriction,
        safety,
        constness,
        paren_sugar,
        has_auto_impl,
        is_marker,
        is_coinductive,
        is_fundamental,
        skip_array_during_method_dispatch,
        skip_boxed_slice_during_method_dispatch,
        specialization_kind,
        must_implement_one_of,
        force_dyn_incompatible,
        deny_explicit_impl,
    } = tcx.trait_def(def);
    if *safety != hir::Safety::Safe {
        return Err(format!("{context} (unsafe trait)"));
    }
    if *constness != hir::Constness::NotConst {
        return Err(format!("{context} (const trait)"));
    }
    if *has_auto_impl {
        return Err(format!("{context} (auto trait)"));
    }
    if *is_marker
        || *is_coinductive
        || *is_fundamental
        || *paren_sugar
        || *skip_array_during_method_dispatch
        || *skip_boxed_slice_during_method_dispatch
        || *deny_explicit_impl
        || must_implement_one_of.is_some()
        || force_dyn_incompatible.is_some()
        || !matches!(impl_restriction, ImplRestrictionKind::Unrestricted)
        || !matches!(specialization_kind, TraitSpecializationKind::None)
    {
        return Err(format!("{context} (unmodeled trait modifier)"));
    }
    Ok(())
}

fn dyn_trait_info<'tcx>(
    tcx: TyCtxt<'tcx>,
    preds: &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>,
    visiting: &mut Vec<RecVisit>,
) -> Result<DynTraitInfo<'tcx>> {
    if preds.projection_bounds().next().is_some() {
        return Err("trait objects with associated-type projections are unsupported".into());
    }
    let Some(principal) = preds.principal() else {
        return Err("marker-only trait objects without a principal trait are unsupported".into());
    };
    if !principal.bound_vars().is_empty() {
        return Err("higher-ranked trait object principals are unsupported".into());
    }
    let trait_ref = tcx.instantiate_bound_regions_with_erased(principal);
    let trait_did = trait_ref.def_id;
    let trait_path = canonical_def_path(tcx, trait_did);
    if !trait_did.is_local() {
        return Err(format!("non-local dyn trait `{trait_path}` is unsupported"));
    }
    check_trait_def_flags(
        tcx,
        trait_did,
        &format!("unsupported dyn trait `{trait_path}`"),
    )?;
    for super_ref in rustc_trait_selection::traits::supertraits(
        tcx,
        ty::Binder::dummy(ty::TraitRef::identity(tcx, trait_did)),
    ) {
        let super_did = super_ref.def_id();
        if super_did == trait_did {
            continue;
        }
        if let Some(core_path) = core_def_path(tcx, super_did)
            && matches!(
                core_path.as_str(),
                "core::marker::MetaSized" | "core::marker::PointeeSized"
            )
        {
            continue;
        }
        return Err(format!(
            "dyn trait `{trait_path}` with supertrait `{}` is unsupported",
            canonical_def_path(tcx, super_did)
        ));
    }
    if trait_ref.args.has_non_region_param()
        || trait_ref.args.has_non_region_infer()
        || trait_ref.args.references_error()
    {
        return Err(format!("uninstantiated generic dyn trait `{trait_path}` is unsupported"));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    let mut arg_keys = Vec::new();
    for arg in trait_ref.args.iter() {
        match arg.kind() {
            ty::GenericArgKind::Lifetime(_) => {}
            ty::GenericArgKind::Type(arg_ty) => {
                let norm_ty = tcx
                    .try_normalize_erasing_regions(
                        typing_env,
                        ty::EarlyBinder::bind(arg_ty).instantiate_identity(),
                    )
                    .unwrap_or_else(|_| tcx.erase_and_anonymize_regions(arg_ty));
                let erased_ty = tcx.erase_and_anonymize_regions(norm_ty);
                let _ = ty_in(tcx, erased_ty, visiting)?;
                let printed = rustc_middle::ty::print::with_no_trimmed_paths!(
                    rustc_middle::ty::print::with_no_visible_paths!(format!("{erased_ty:?}"))
                );
                arg_keys.push(printed);
            }
            ty::GenericArgKind::Const(_) => {
                return Err(format!(
                    "const-generic dyn trait `{trait_path}` is unsupported"
                ));
            }
        }
    }
    let mut auto_entries: Vec<(String, DefId)> = Vec::new();
    for auto_did in preds.auto_traits() {
        let Some(p) = core_def_path(tcx, auto_did) else {
            return Err(format!(
                "unsupported non-core auto trait `{}` on dyn trait `{trait_path}`",
                canonical_def_path(tcx, auto_did)
            ));
        };
        if !matches!(
            p.as_str(),
            "core::marker::Send" | "core::marker::Sync" | "core::marker::Unpin"
        ) {
            return Err(format!(
                "unsupported auto trait `{p}` on dyn trait `{trait_path}`"
            ));
        }
        auto_entries.push((p, auto_did));
    }
    auto_entries.sort_by(|a, b| a.0.cmp(&b.0));
    auto_entries.dedup_by(|a, b| a.0 == b.0);
    let auto_paths: Vec<String> = auto_entries.iter().map(|(p, _)| p.clone()).collect();
    let auto_traits: Vec<DefId> = auto_entries.iter().map(|(_, did)| *did).collect();
    let canonical_key = format!(
        "anneal:dyn:v1:{trait_path}|{}|{}",
        arg_keys.join(","),
        auto_paths.join(",")
    );
    let digest = Sha256::digest(canonical_key.as_bytes());
    let trait_id = u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]]);
    Ok(DynTraitInfo {
        trait_id,
        canonical_key,
        poly_principal: principal,
        auto_traits,
    })
}

fn collect_dyn_in_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    raw_t: ty::Ty<'tcx>,
    out: &mut Vec<DynTraitInfo<'tcx>>,
) {
    for arg in raw_t.walk() {
        if let Some(nested) = arg.as_type()
            && let ty::Dynamic(preds, ..) = *nested.kind()
            && let Ok(info) = dyn_trait_info(tcx, preds, &mut Vec::new())
        {
            out.push(info);
        }
    }
}

fn collect_dyn_uses_from_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    mentioned: &[bool],
    erased_blocks: &[bool],
) -> BodyDynInfo<'tcx> {
    let mut out = BodyDynInfo::default();
    for (local, decl) in body.local_decls.iter_enumerated() {
        let idx = local.as_usize();
        if idx <= body.arg_count || mentioned[idx] {
            collect_dyn_in_ty(tcx, decl.ty, &mut out.dyn_traits);
        }
    }
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        if erased_blocks[bb.as_usize()] {
            continue;
        }
        for stmt in &block.statements {
            if let mir::StatementKind::Assign(assign) = &stmt.kind
                && let mir::Rvalue::Cast(
                    mir::CastKind::PointerCoercion(
                        rustc_middle::ty::adjustment::PointerCoercion::Unsize,
                        _,
                    ),
                    src_op,
                    target_ty,
                ) = &assign.1
            {
                let src_ty = src_op.ty(&body.local_decls, tcx);
                collect_dyn_in_ty(tcx, src_ty, &mut out.dyn_traits);
                collect_dyn_in_ty(tcx, *target_ty, &mut out.dyn_traits);
                if !src_ty.has_non_region_param()
                    && !target_ty.has_non_region_param()
                    && !src_ty.has_non_region_infer()
                    && !target_ty.has_non_region_infer()
                    && !src_ty.references_error()
                    && !target_ty.references_error()
                {
                    let (src_tail, dst_tail) = match (src_ty.kind(), target_ty.kind()) {
                        (
                            &ty::Ref(_, spt, _),
                            &ty::Ref(_, dpt, _) | &ty::RawPtr(dpt, _),
                        )
                        | (&ty::RawPtr(spt, _), &ty::RawPtr(dpt, _)) => {
                            tcx.struct_lockstep_tails_for_codegen(spt, dpt, typing_env)
                        }
                        _ => (src_ty, *target_ty),
                    };
                    if let ty::Dynamic(preds, ..) = *dst_tail.kind()
                        && !src_tail.is_trait()
                        && let Ok(info) = dyn_trait_info(tcx, preds, &mut Vec::new())
                    {
                        let trait_id = info.trait_id;
                        out.dyn_traits.push(info);
                        out.unsize_pairs.push((trait_id, src_tail));
                    }
                }
            }
        }
        if let Some(term) = &block.terminator
            && let mir::TerminatorKind::Call { func, .. } = &term.kind
        {
            collect_dyn_in_ty(tcx, func.ty(body, tcx), &mut out.dyn_traits);
        }
    }
    out
}

#[derive(Clone, Debug)]
pub(crate) enum RawTerminator {
    Resolved(ir::Terminator),
    LocalCall {
        callee: LocalDefId,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// A call of a monomorphic instance of a generic crate-local function,
    /// the body's `slot`-th entry of [`ExtractedBody::instances`], which
    /// capture extracts as its own body (transitive instantiation).
    InstanceCall {
        slot: usize,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// The provided `PartialEq::ne`, executed as a call to the crate-local
    /// `eq` item `eq_callee` ([`default_partial_eq_ne`]).
    LocalCallNe {
        eq_callee: LocalDefId,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
    /// A sysroot call executed as its call of the crate-local `callee`
    /// ([`ir::Terminator::CallVia`]).
    LocalCallVia {
        via: ir::CallVia,
        callee: LocalDefId,
        args: Vec<ir::Operand>,
        dst: u32,
        target: Option<u32>,
        unwind: ir::UnwindAction,
    },
}

#[derive(Clone, Debug)]
pub(crate) struct ExtractedBody<'tcx> {
    arg_count: usize,
    is_unsafe: bool,
    local_tys: Vec<ir::Ty>,
    blocks: Vec<(Vec<ir::Statement>, RawTerminator)>,
    identity: String,
    is_external: bool,
    abi: ir::AbiKind,
    local_callees: Vec<LocalDefId>,
    /// The distinct generic-function instances this body calls, indexed by
    /// [`RawTerminator::InstanceCall::slot`].
    instances: Vec<ty::Instance<'tcx>>,
    callees: BTreeSet<String>,
    ffi_export: Option<crate::ffi_exports::ExtractedFfiExport>,
}

impl<'tcx> ExtractedBody<'tcx> {
    pub(crate) fn is_external(&self) -> bool {
        self.is_external
    }

    pub(crate) fn local_callees(&self) -> &[LocalDefId] {
        &self.local_callees
    }

    pub(crate) fn instances(&self) -> &[ty::Instance<'tcx>] {
        &self.instances
    }

    /// Resolve calls to body indices: a [`RawTerminator::LocalCall`] (and its
    /// `Ne`/`Via` forms) through `body_indices`, keyed by definition, and a
    /// [`RawTerminator::InstanceCall`] through `instance_indices`, the body
    /// index of each entry of [`Self::instances`].
    pub(crate) fn resolve(
        self,
        body_indices: &BTreeMap<u32, usize>,
        instance_indices: &[usize],
    ) -> Result<(ir::Body, Option<crate::ffi_exports::ExtractedFfiExport>)> {
        self.resolve_with_vtables(body_indices, instance_indices, Vec::new())
    }

    pub(crate) fn resolve_with_vtables(
        self,
        body_indices: &BTreeMap<u32, usize>,
        instance_indices: &[usize],
        vtables: Vec<ir::VTableDesc>,
    ) -> Result<(ir::Body, Option<crate::ffi_exports::ExtractedFfiExport>)> {
        if self.is_external {
            if !self.blocks.is_empty() {
                return Err("external stub body must not contain basic blocks".into());
            }
            return ir::Body::try_new_external_stub_with_vtables(
                self.arg_count,
                self.is_unsafe,
                self.local_tys,
                self.identity,
                vtables,
            )
            .map(|body| (body, None));
        }
        let blocks = self
            .blocks
            .into_iter()
            .map(|(statements, terminator)| {
                let terminator = match terminator {
                    RawTerminator::Resolved(term) => term,
                    RawTerminator::LocalCall {
                        callee,
                        args,
                        dst,
                        target,
                        unwind,
                    } => {
                        let key = callee.local_def_index.as_u32();
                        let body_index = *body_indices.get(&key).ok_or_else(|| {
                            format!("resolved body index missing for local callee {callee:?}")
                        })?;
                        ir::Terminator::Call {
                            callee: body_index,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                    RawTerminator::InstanceCall {
                        slot,
                        args,
                        dst,
                        target,
                        unwind,
                    } => {
                        let body_index = *instance_indices.get(slot).ok_or_else(|| {
                            format!("resolved body index missing for instance callee {slot}")
                        })?;
                        ir::Terminator::Call {
                            callee: body_index,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                    RawTerminator::LocalCallNe {
                        eq_callee,
                        args,
                        dst,
                        target,
                        unwind,
                    } => {
                        let key = eq_callee.local_def_index.as_u32();
                        let body_index = *body_indices.get(&key).ok_or_else(|| {
                            format!("resolved body index missing for local callee {eq_callee:?}")
                        })?;
                        ir::Terminator::CallNe {
                            eq_callee: body_index,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                    RawTerminator::LocalCallVia {
                        via,
                        callee,
                        args,
                        dst,
                        target,
                        unwind,
                    } => {
                        let key = callee.local_def_index.as_u32();
                        let body_index = *body_indices.get(&key).ok_or_else(|| {
                            format!("resolved body index missing for local callee {callee:?}")
                        })?;
                        ir::Terminator::CallVia {
                            via,
                            callee: body_index,
                            args,
                            dst,
                            target,
                            unwind,
                        }
                    }
                };
                Ok(ir::Block {
                    statements,
                    terminator,
                })
            })
            .collect::<Result<Vec<_>>>()?;
        let body = ir::Body::try_new_with_callees_abi_and_vtables(
            self.arg_count,
            self.is_unsafe,
            self.local_tys,
            blocks,
            self.identity,
            self.callees,
            self.abi,
            vtables,
        )?;
        Ok((body, self.ffi_export))
    }
}

/// Map a printed `core::num` method path to its operand type and
/// [`ir::SysrootNumKind`]. The kind alone selects the Lean semantics, so
/// [`verify_sysroot_num_call`] checks the callee's MIR against the operator
/// that [`sysroot_kind_mir_op`] derives from this kind, not against a second
/// entry in this table.
fn parse_sysroot_num_path(path: &str) -> Option<(IntTy, ir::SysrootNumKind)> {
    let rest = path.strip_prefix("core::num::<impl ")?;
    let (ty_name, method) = rest.split_once(">::")?;
    let ity = match ty_name {
        "i8" => IntTy { width: IntWidth::I8, signed: true },
        "i16" => IntTy { width: IntWidth::I16, signed: true },
        "i32" => IntTy { width: IntWidth::I32, signed: true },
        "i64" => IntTy { width: IntWidth::I64, signed: true },
        "i128" => IntTy { width: IntWidth::I128, signed: true },
        "isize" => IntTy { width: IntWidth::Isize, signed: true },
        "u8" => IntTy { width: IntWidth::I8, signed: false },
        "u16" => IntTy { width: IntWidth::I16, signed: false },
        "u32" => IntTy { width: IntWidth::I32, signed: false },
        "u64" => IntTy { width: IntWidth::I64, signed: false },
        "u128" => IntTy { width: IntWidth::I128, signed: false },
        "usize" => IntTy { width: IntWidth::Isize, signed: false },
        _ => return None,
    };
    let kind = match method {
        "unchecked_add" => ir::SysrootNumKind::UncheckedAdd,
        "unchecked_sub" => ir::SysrootNumKind::UncheckedSub,
        "unchecked_mul" => ir::SysrootNumKind::UncheckedMul,
        "wrapping_add" => ir::SysrootNumKind::WrappingAdd,
        "wrapping_sub" => ir::SysrootNumKind::WrappingSub,
        "wrapping_mul" => ir::SysrootNumKind::WrappingMul,
        _ => return None,
    };
    Some((ity, kind))
}

/// The MIR operator that the pinned `core` body of `kind` applies to its two
/// arguments, mirroring `Trusted.MirSemantics.sysrootNumBinOp`. Deriving the
/// expected operator from the emitted kind means a wrong method-to-kind entry
/// in [`parse_sysroot_num_path`] fails the callee shape check instead of
/// silently selecting another operation's semantics.
fn sysroot_kind_mir_op(kind: ir::SysrootNumKind) -> mir::BinOp {
    match kind {
        ir::SysrootNumKind::UncheckedAdd => mir::BinOp::AddUnchecked,
        ir::SysrootNumKind::UncheckedSub => mir::BinOp::SubUnchecked,
        ir::SysrootNumKind::UncheckedMul => mir::BinOp::MulUnchecked,
        ir::SysrootNumKind::WrappingAdd => mir::BinOp::Add,
        ir::SysrootNumKind::WrappingSub => mir::BinOp::Sub,
        ir::SysrootNumKind::WrappingMul => mir::BinOp::Mul,
    }
}

fn is_sysroot_pure_noop_stmt(stmt: &mir::StatementKind<'_>) -> bool {
    match stmt {
        mir::StatementKind::Nop => true,
        mir::StatementKind::StorageLive(local) | mir::StatementKind::StorageDead(local) => {
            local.as_u32() > 2
        }
        _ => false,
    }
}

fn is_arg_local_operand(op: &mir::Operand<'_>, expected_local: u32) -> bool {
    match op {
        mir::Operand::Copy(place) | mir::Operand::Move(place) => {
            place.projection.is_empty() && place.local.as_u32() == expected_local
        }
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => false,
    }
}

fn is_binop_assign_on_args(stmt: &mir::StatementKind<'_>, expected_op: mir::BinOp) -> bool {
    let mir::StatementKind::Assign(assign) = stmt else {
        return false;
    };
    let (place, rvalue) = &**assign;
    if !place.projection.is_empty() || place.local.as_u32() != 0 {
        return false;
    }
    let mir::Rvalue::BinaryOp(op, operands) = rvalue else {
        return false;
    };
    *op == expected_op
        && is_arg_local_operand(&operands.0, 1)
        && is_arg_local_operand(&operands.1, 2)
}

fn verify_sysroot_arith_block<'tcx>(
    block: &mir::BasicBlockData<'tcx>,
    expected_op: mir::BinOp,
    context: &str,
) -> Result<()> {
    if block.is_cleanup {
        return Err(format!("{context}: unexpected cleanup block in sysroot MIR"));
    }
    let mut saw_assign = false;
    for stmt in &block.statements {
        if is_binop_assign_on_args(&stmt.kind, expected_op) {
            if saw_assign {
                return Err(format!("{context}: multiple binary assignments in sysroot MIR"));
            }
            saw_assign = true;
        } else if !is_sysroot_pure_noop_stmt(&stmt.kind) {
            return Err(format!(
                "{context}: unexpected statement {:?} in sysroot MIR",
                stmt.kind
            ));
        }
    }
    if !saw_assign {
        return Err(format!(
            "{context}: missing expected binary assignment {expected_op:?} in sysroot MIR"
        ));
    }
    let Some(term) = block.terminator.as_ref() else {
        return Err(format!("{context}: missing terminator in sysroot MIR"));
    };
    if !matches!(term.kind, mir::TerminatorKind::Return) {
        return Err(format!(
            "{context}: expected Return terminator in sysroot MIR, got {:?}",
            term.kind
        ));
    }
    Ok(())
}

/// Admits a call to one of the six pinned `core::num` methods
/// (`unchecked_{add,sub,mul}`, `wrapping_{add,sub,mul}`) only if the callee's
/// `instance_mir` has exactly the shape that `Trusted.MirSemantics`
/// `sysrootNumBody` models: `_0 = op(copy _1, copy _2); return`.
///
/// `wrapping_*` must be a single block. Its source, in
/// `library/core/src/num/uint_macros.rs` (`rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), is:
///
/// > pub const fn wrapping_add(self, rhs: Self) -> Self {
/// >     intrinsics::wrapping_add(self, rhs)
/// > }
///
/// `unchecked_*` opens with `assert_unsafe_precondition!(check_language_ub,
/// ...)`. In `library/core/src/ub_checks.rs`, that macro expands to:
///
/// > if ::core::ub_checks::$kind() {
/// >     precondition_check($($arg,)*);
/// > }
///
/// and `check_language_ub` ends in `&& intrinsics::ub_checks()`, which lowers
/// to `Operand::RuntimeChecks(RuntimeChecks::UbChecks)`. Per
/// `compiler/rustc_middle/src/mir/syntax.rs`:
///
/// > /// Returns whether we should perform some UB-checking at runtime.
/// > /// See the `ub_checks` intrinsic docs for details.
/// > UbChecks,
///
/// and `RuntimeChecks::value` evaluates it as `sess.ub_checks()`. So the
/// entry block must be `SwitchInt(UbChecks)` with a `0` edge to the
/// arithmetic block and an `otherwise` edge to the `precondition_check` call,
/// and capture requires `ub_checks`, `overflow_checks` and `debug_assertions`
/// to be off. The checked block is then dead in the compiled program, and the
/// model reduces the body to the unchecked binary operation.
fn verify_sysroot_num_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee_did: DefId,
    path: &str,
) -> Result<ir::SysrootNumOp> {
    let Some((ity, kind)) = parse_sysroot_num_path(path) else {
        return Err(format!("calls to external function `{path}` are unsupported"));
    };
    let mir_op = sysroot_kind_mir_op(kind);
    if tcx.intrinsic(callee_did).is_some() {
        return Err(format!(
            "sysroot numeric function `{path}` unexpectedly marked intrinsic"
        ));
    }
    if tcx.generics_of(callee_did).count() != 0 {
        return Err(format!(
            "sysroot numeric function `{path}` unexpectedly generic"
        ));
    }
    let is_unchecked = matches!(
        kind,
        ir::SysrootNumKind::UncheckedAdd
            | ir::SysrootNumKind::UncheckedSub
            | ir::SysrootNumKind::UncheckedMul
    );
    if is_unchecked
        && (tcx.sess.ub_checks()
            || tcx.sess.overflow_checks()
            || tcx.sess.opts.debug_assertions)
    {
        return Err(format!(
            "unchecked sysroot call `{path}` requires -Cdebug-assertions=no -Coverflow-checks=no"
        ));
    }
    codegen_attrs_for_def(tcx, callee_did, is_unchecked)?;
    let sig = tcx.fn_sig(callee_did).instantiate_identity().skip_binder();
    if sig.abi() != ExternAbi::Rust
        || sig.c_variadic()
        || sig.inputs().len() != 2
        || int_ty(sig.inputs()[0]) != Ok(ity)
        || int_ty(sig.inputs()[1]) != Ok(ity)
        || int_ty(sig.output()) != Ok(ity)
    {
        return Err(format!(
            "sysroot numeric function `{path}` signature disagrees with ({ity:?}, {ity:?}) -> {ity:?}"
        ));
    }
    let body = tcx.instance_mir(ty::InstanceKind::Item(callee_did));
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.local_decls.len() < 3
    {
        return Err(format!(
            "sysroot numeric function `{path}` MIR shape does not match binary scalar operation"
        ));
    }
    for local_idx in 0..=2 {
        let local_ty = body.local_decls[mir::Local::from_usize(local_idx)].ty;
        if int_ty(local_ty) != Ok(ity) {
            return Err(format!(
                "sysroot numeric function `{path}` local _{local_idx} type disagrees with {ity:?}"
            ));
        }
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!(
            "sysroot numeric function `{path}` entry block is unexpectedly cleanup"
        ));
    }
    if is_unchecked {
        if !entry_bb
            .statements
            .iter()
            .all(|stmt| is_sysroot_pure_noop_stmt(&stmt.kind))
        {
            return Err(format!(
                "sysroot numeric function `{path}` entry block contains unexpected statements: {:?}",
                entry_bb.statements
            ));
        }
        let Some(entry_term) = entry_bb.terminator.as_ref() else {
            return Err(format!("sysroot numeric function `{path}` missing entry terminator"));
        };
        let mir::TerminatorKind::SwitchInt {
            discr: mir::Operand::RuntimeChecks(mir::RuntimeChecks::UbChecks),
            targets,
        } = &entry_term.kind
        else {
            return Err(format!(
                "sysroot numeric function `{path}` expected SwitchInt(UbChecks), got {:?}",
                entry_term.kind
            ));
        };
        let target_pairs: Vec<(u128, mir::BasicBlock)> = targets.iter().collect();
        let arith_bb = match target_pairs.as_slice() {
            [(0, arith_bb)] => *arith_bb,
            _ => {
                return Err(format!(
                    "sysroot numeric function `{path}` unexpected UbChecks switch targets: {target_pairs:?}"
                ));
            }
        };
        let check_bb = targets.otherwise();
        if arith_bb == mir::START_BLOCK || check_bb == mir::START_BLOCK || arith_bb == check_bb {
            return Err(format!(
                "sysroot numeric function `{path}` unexpected UbChecks block topology"
            ));
        }
        verify_sysroot_arith_block(
            &body.basic_blocks[arith_bb],
            mir_op,
            path,
        )?;
        // Also ensure the untaken precondition_check block cannot corrupt state
        // if inspected.
        if body.basic_blocks.len() > 3 {
            return Err(format!(
                "sysroot numeric function `{path}` has unexpected extra blocks ({})",
                body.basic_blocks.len()
            ));
        }
    } else {
        if body.basic_blocks.len() != 1 {
            return Err(format!(
                "sysroot wrapping function `{path}` expected single-block MIR, got {} blocks",
                body.basic_blocks.len()
            ));
        }
        verify_sysroot_arith_block(entry_bb, mir_op, path)?;
    }
    Ok(ir::SysrootNumOp { kind, ty: ity })
}

/// Whether capture should lower admitted diverging `core::panicking::*` calls
/// (`panic` and `panic_nounwind` with a shared `&str` operand) into Profile v2
/// [`ir::CoreCallOp::PanicAbort`] terminators. Enabled only under
/// `-Cpanic=abort` without a crate-local `#[panic_handler]`; otherwise
/// `evalCorePanicAbort` would always fault `.unsupported`, so keeping
/// `Terminator::Unsupported` avoids forcing Profile v2 on Profile v1 programs
/// (including those with intra-crate calls).
fn admit_core_panicking_abort(tcx: TyCtxt<'_>) -> bool {
    tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort
        && !tcx.lang_items().iter().any(|(lang_item, def)| {
            def.is_local() && matches!(lang_item, rustc_hir::LangItem::PanicImpl)
        })
}

/// Extract a direct zero-sized sysroot `core` `FnDef` callee and its generic
/// args from a MIR `Call` `func` operand.
fn direct_core_call_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    func: &mir::Operand<'tcx>,
) -> Option<(DefId, ty::GenericArgsRef<'tcx>, String)> {
    let mir::Operand::Constant(const_op) = func else {
        return None;
    };
    if !matches!(
        const_op.const_,
        mir::Const::Val(mir::ConstValue::ZeroSized, _)
    ) {
        return None;
    }
    let ty::FnDef(callee_did, generic_args) = *const_op.const_.ty().kind() else {
        return None;
    };
    let path = core_def_path(tcx, callee_did)?;
    Some((callee_did, generic_args, path))
}

struct PanicFormatErasure {
    erased_blocks: Vec<bool>,
    erased_locals: Vec<bool>,
}

impl PanicFormatErasure {
    fn is_erased_storage_stmt(&self, kind: &mir::StatementKind<'_>) -> bool {
        matches!(
            kind,
            mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                if self.erased_locals[l.as_usize()]
        )
    }
}

/// Diverging sysroot `core::panicking::*` sinks whose `format_args!` setup tail
/// (`core::fmt::Arguments` / `core::fmt::rt::Argument` / `AssertKind`) can be
/// erased to [`ir::Terminator::Unsupported`].
///
/// Under `std`, `std::rt::panic_fmt` and `std::rt::panic_display` are
/// re-exports of `core::panicking::{panic_fmt, panic_display}`
/// (`library/std/src/rt.rs:21`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so [`direct_core_call_callee`]
/// resolves them to sysroot `core` as well. Plain `core::panicking::panic` and
/// `core::panicking::panic_nounwind` are omitted so `-Cpanic=abort` continues
/// lowering them to [`ir::CoreCallOp::PanicAbort`].
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/panicking.rs#L60-L410
fn is_panic_format_sink<'tcx>(tcx: TyCtxt<'tcx>, func: &mir::Operand<'tcx>) -> bool {
    let Some((_, _, path)) = direct_core_call_callee(tcx, func) else {
        return false;
    };
    matches!(
        path.as_str(),
        "core::panicking::panic_fmt"
            | "core::panicking::panic_nounwind_fmt"
            | "core::panicking::panic_display"
            | "core::panicking::unreachable_display"
            | "core::panicking::const_panic_fmt"
            | "core::panicking::assert_failed"
            | "core::panicking::assert_matches_failed"
    )
}

/// Pure formatting constructors in sysroot `core::fmt` (`Arguments::*` and
/// `rt::Argument::*`) that build arguments solely for a diverging panic sink.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/rt.rs#L89-L135
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L729-L825
fn is_panic_format_helper_call<'tcx>(tcx: TyCtxt<'tcx>, func: &mir::Operand<'tcx>) -> bool {
    let Some((callee_did, _, path)) = direct_core_call_callee(tcx, func) else {
        return false;
    };
    if !path.starts_with("core::fmt::") {
        return false;
    }
    let out_ty = tcx.fn_sig(callee_did).instantiate_identity().skip_binder().output();
    let ty::Adt(adt, _) = *out_ty.kind() else {
        return false;
    };
    matches!(
        core_def_path(tcx, adt.did()).as_deref(),
        Some("core::fmt::Arguments" | "core::fmt::rt::Argument")
    )
}

fn is_erased_panic_format_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    op: &mir::Operand<'tcx>,
) -> bool {
    match op {
        mir::Operand::Copy(_) | mir::Operand::Move(_) => true,
        mir::Operand::Constant(_) => {
            ctfe::check_diverging_call_no_location(tcx, typing_env, body, op, &[]).is_ok()
        }
        mir::Operand::RuntimeChecks(_) => false,
    }
}

fn is_erased_panic_format_stmt<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    stmt: &mir::Statement<'tcx>,
) -> bool {
    match &stmt.kind {
        mir::StatementKind::StorageLive(_)
        | mir::StatementKind::StorageDead(_)
        | mir::StatementKind::PlaceMention(_)
        | mir::StatementKind::Nop => true,
        mir::StatementKind::Assign(assign) => {
            let (dst, rv) = &**assign;
            if !dst.projection.is_empty() || dst.local.as_usize() <= body.arg_count {
                return false;
            }
            match rv {
                mir::Rvalue::Use(op, _) | mir::Rvalue::Repeat(op, _) => {
                    is_erased_panic_format_operand(tcx, typing_env, body, op)
                }
                mir::Rvalue::Ref(_, mir::BorrowKind::Shared, _) => true,
                mir::Rvalue::Cast(
                    mir::CastKind::PointerCoercion(
                        rustc_middle::ty::adjustment::PointerCoercion::Unsize,
                        _,
                    )
                    | mir::CastKind::PtrToPtr,
                    op,
                    _,
                ) => is_erased_panic_format_operand(tcx, typing_env, body, op),
                mir::Rvalue::Aggregate(agg_kind, ops) => {
                    let agg_ok = match &**agg_kind {
                        mir::AggregateKind::Tuple | mir::AggregateKind::Array(_) => true,
                        mir::AggregateKind::Adt(adt_did, _, _, _, None) => {
                            is_core_option(tcx, *adt_did)
                                || core_def_path(tcx, *adt_did).is_some_and(|p| {
                                    p == "core::panicking::AssertKind"
                                        || p.starts_with("core::fmt::")
                                })
                        }
                        _ => false,
                    };
                    agg_ok
                        && ops
                            .iter()
                            .all(|op| is_erased_panic_format_operand(tcx, typing_env, body, op))
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// Identify unconditionally diverging panic-formatting subgraphs
/// (`format_args!` and `assert_eq!`/`assert_matches!` formatting tails leading
/// solely to a diverging `core::panicking::*` sink) so their blocks lower to
/// [`ir::Terminator::Unsupported`] and their purely dead formatting temporaries
/// lower to `()` in [`body_inner`] (bypassing [`ir::dead_local_ty`], which
/// keeps supported dead locals such as `&[u8]` that would otherwise violate
/// Profile v2 ref/raw-pointer mixing checks).
///
/// Soundness: every erased block has only pure formatting/setup statements and
/// unconditionally reaches a diverging panic sink (`Terminator::Unsupported`),
/// which faults `.unsupported` in `Trusted.MirSemantics` if reachable.
/// `eval_required_consts`, `check_call_source`, and
/// `ctfe::check_diverging_call_no_location` still enforce compile-time constant
/// validity, `CallSource::Use` rejection, and `Location` hygiene.
fn compute_panic_format_erasure<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
) -> Result<PanicFormatErasure> {
    use mir::visit::Visitor;
    let block_count = body.basic_blocks.len();
    let mut erased_blocks = vec![false; block_count];

    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let Some(term) = &data.terminator else {
            continue;
        };
        let mir::TerminatorKind::Call {
            func,
            args,
            destination,
            target: None,
            unwind,
            call_source,
            ..
        } = &term.kind
        else {
            continue;
        };
        if !is_panic_format_sink(tcx, func) {
            continue;
        }
        check_call_source(*call_source)?;
        if unwind_action(*unwind, "call").is_err() || !destination.projection.is_empty() {
            continue;
        }
        ctfe::check_diverging_call_no_location(tcx, typing_env, body, func, args)?;
        if data
            .statements
            .iter()
            .all(|stmt| is_erased_panic_format_stmt(tcx, typing_env, body, stmt))
        {
            erased_blocks[bb.as_usize()] = true;
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if erased_blocks[bb.as_usize()] {
                continue;
            }
            let Some(term) = &data.terminator else {
                continue;
            };
            let reaches_erased = match &term.kind {
                mir::TerminatorKind::Goto { target } => erased_blocks[target.as_usize()],
                mir::TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(target),
                    unwind,
                    call_source,
                    ..
                } if erased_blocks[target.as_usize()] && is_panic_format_helper_call(tcx, func) => {
                    check_call_source(*call_source)?;
                    unwind_action(*unwind, "call").is_ok()
                        && destination.projection.is_empty()
                        && destination.local.as_usize() > body.arg_count
                        && ctfe::check_diverging_call_no_location(tcx, typing_env, body, func, args)
                            .is_ok()
                }
                _ => false,
            };
            if reaches_erased
                && data
                    .statements
                    .iter()
                    .all(|stmt| is_erased_panic_format_stmt(tcx, typing_env, body, stmt))
            {
                erased_blocks[bb.as_usize()] = true;
                changed = true;
            }
        }
    }

    struct LocalRecorder(Vec<bool>);
    impl<'tcx> Visitor<'tcx> for LocalRecorder {
        fn visit_local(
            &mut self,
            local: mir::Local,
            _context: mir::visit::PlaceContext,
            _location: mir::Location,
        ) {
            self.0[local.as_usize()] = true;
        }
    }
    let local_count = body.local_decls.len();
    let mut in_erased = LocalRecorder(vec![false; local_count]);
    let mut in_non_erased_use = LocalRecorder(vec![false; local_count]);
    for (block, data) in body.basic_blocks.iter_enumerated() {
        let target = if erased_blocks[block.as_usize()] {
            &mut in_erased
        } else {
            &mut in_non_erased_use
        };
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            if !matches!(
                stmt.kind,
                mir::StatementKind::StorageLive(_) | mir::StatementKind::StorageDead(_)
            ) {
                target.visit_statement(stmt, mir::Location { block, statement_index });
            }
        }
        if let Some(term) = &data.terminator {
            target.visit_terminator(
                term,
                mir::Location {
                    block,
                    statement_index: data.statements.len(),
                },
            );
        }
    }
    let erased_locals = (0..local_count)
        .map(|idx| idx > body.arg_count && in_erased.0[idx] && !in_non_erased_use.0[idx])
        .collect();
    Ok(PanicFormatErasure {
        erased_blocks,
        erased_locals,
    })
}

/// Check that a sysroot `core` method's `instance_mir` is a single non-cleanup
/// block returning the constant scalar `expected_bits` of `expected_ret_ty`
/// with `expected_arg_count` arguments and no side effects.
///
/// Used to verify primitive `<T as Default>::default`
/// (`library/core/src/default.rs:150-181`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) and `<() as PartialEq>::{eq,ne}`
/// (`library/core/src/cmp.rs:1887-1896`, same pin).
fn verify_sysroot_const_return_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    method_did: DefId,
    expected_arg_count: usize,
    expected_ret_ty: &ir::Ty,
    expected_bits: u128,
    context: &str,
) -> Result<()> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(method_did));
    if body.arg_count != expected_arg_count
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 1
        || body.local_decls.len() <= expected_arg_count
    {
        return Err(format!("{context}: unexpected sysroot MIR body shape"));
    }
    if ty(tcx, body.local_decls[mir::RETURN_PLACE].ty)? != *expected_ret_ty {
        return Err(format!(
            "{context}: sysroot MIR return local type disagrees with {expected_ret_ty:?}"
        ));
    }
    let width = match expected_ret_ty {
        ir::Ty::Bool => 8,
        ir::Ty::Int(ity) => ity.width.bits(),
        _ => return Err(format!("{context}: unexpected constant return type {expected_ret_ty:?}")),
    };
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: entry block is unexpectedly cleanup"));
    }
    let mut saw_assign = false;
    for stmt in &entry_bb.statements {
        match &stmt.kind {
            mir::StatementKind::Nop => {}
            mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                if (l.as_usize()) > expected_arg_count => {}
            mir::StatementKind::Assign(assign) => {
                let (dst, rv) = &**assign;
                if !dst.projection.is_empty() || dst.local != mir::RETURN_PLACE {
                    return Err(format!("{context}: unexpected assignment target {dst:?}"));
                }
                if saw_assign {
                    return Err(format!("{context}: multiple assignments to _0 in sysroot MIR"));
                }
                let mir::Rvalue::Use(mir::Operand::Constant(const_op), _) = rv else {
                    return Err(format!(
                        "{context}: expected constant Use assignment to _0, got {rv:?}"
                    ));
                };
                let raw_ty = const_op.const_.ty();
                if ty(tcx, raw_ty)? != *expected_ret_ty {
                    return Err(format!(
                        "{context}: constant type {raw_ty:?} disagrees with {expected_ret_ty:?}"
                    ));
                }
                let cv = eval_mir_const(tcx, typing_env, const_op.const_, const_op.span)?;
                let bits = decode_scalar_bits(tcx, typing_env, cv, raw_ty, width)?;
                if bits != expected_bits {
                    return Err(format!(
                        "{context}: constant return bits {bits:#x} disagree with expected {expected_bits:#x}"
                    ));
                }
                saw_assign = true;
            }
            other => {
                return Err(format!("{context}: unexpected statement {other:?} in sysroot MIR"));
            }
        }
    }
    if !saw_assign {
        return Err(format!("{context}: missing assignment to _0 in sysroot MIR"));
    }
    let Some(term) = entry_bb.terminator.as_ref() else {
        return Err(format!("{context}: missing terminator in sysroot MIR"));
    };
    if !matches!(term.kind, mir::TerminatorKind::Return) {
        return Err(format!(
            "{context}: expected Return terminator in sysroot MIR, got {:?}",
            term.kind
        ));
    }
    Ok(())
}

/// Resolve a `mir::Operand` to arg index `1` or `2` if it reads `(*_arg)`
/// directly or reads a tracked temporary previously loaded from `(*_arg)`.
fn deref_arg_source(op: &mir::Operand<'_>, temps: &BTreeMap<u32, u32>) -> Option<u32> {
    let place = match op {
        mir::Operand::Copy(p) | mir::Operand::Move(p) => p,
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => return None,
    };
    match place.projection.as_slice() {
        [mir::ProjectionElem::Deref] => {
            let idx = place.local.as_u32();
            matches!(idx, 1 | 2).then_some(idx)
        }
        [] => temps.get(&place.local.as_u32()).copied(),
        _ => None,
    }
}

/// Verify that sysroot `core`'s `<int as PartialEq>::{eq, ne}` `instance_mir`
/// (`library/core/src/cmp.rs:1872-1900`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`) computes `*self == *other` or
/// `*self != *other` in a single non-cleanup block.
fn verify_sysroot_int_partial_eq_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    method_did: DefId,
    ity: IntTy,
    is_ne: bool,
    context: &str,
) -> Result<()> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(method_did));
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 1
        || body.local_decls.len() < 3
    {
        return Err(format!("{context}: unexpected primitive PartialEq MIR shape"));
    }
    let expected_arg = ir::Ty::Ref {
        mutability: ir::Mutability::Shared,
        pointee: Box::new(ir::Ty::Int(ity)),
    };
    if ty(tcx, body.local_decls[mir::RETURN_PLACE].ty)? != ir::Ty::Bool
        || ty(tcx, body.local_decls[mir::Local::from_usize(1)].ty)? != expected_arg
        || ty(tcx, body.local_decls[mir::Local::from_usize(2)].ty)? != expected_arg
    {
        return Err(format!("{context}: primitive PartialEq local types disagree"));
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: primitive PartialEq entry block is cleanup"));
    }
    let expected_op = if is_ne { mir::BinOp::Ne } else { mir::BinOp::Eq };
    let mut temps: BTreeMap<u32, u32> = BTreeMap::new();
    let mut saw_cmp = false;
    for stmt in &entry_bb.statements {
        match &stmt.kind {
            mir::StatementKind::Nop => {}
            mir::StatementKind::StorageLive(l) if l.as_u32() > 2 => {
                temps.remove(&l.as_u32());
            }
            mir::StatementKind::StorageDead(l) if l.as_u32() > 2 => {
                temps.remove(&l.as_u32());
            }
            mir::StatementKind::Assign(assign) => {
                let (dst, rv) = &**assign;
                if !dst.projection.is_empty() {
                    return Err(format!("{context}: unexpected projected assignment {dst:?}"));
                }
                let dst_id = dst.local.as_u32();
                if dst_id == 0 {
                    if saw_cmp {
                        return Err(format!("{context}: multiple assignments to _0"));
                    }
                    let mir::Rvalue::BinaryOp(op, ops) = rv else {
                        return Err(format!(
                            "{context}: expected binary comparison into _0, got {rv:?}"
                        ));
                    };
                    if *op != expected_op
                        || deref_arg_source(&ops.0, &temps) != Some(1)
                        || deref_arg_source(&ops.1, &temps) != Some(2)
                    {
                        return Err(format!(
                            "{context}: unexpected comparison operands in primitive PartialEq MIR"
                        ));
                    }
                    saw_cmp = true;
                } else if dst_id > 2 {
                    let mir::Rvalue::Use(opnd, _) = rv else {
                        return Err(format!("{context}: unexpected temp rvalue {rv:?}"));
                    };
                    let Some(src_arg) = deref_arg_source(opnd, &temps) else {
                        return Err(format!("{context}: unexpected temp source {opnd:?}"));
                    };
                    temps.insert(dst_id, src_arg);
                } else {
                    return Err(format!("{context}: unexpected assignment to argument _{dst_id}"));
                }
            }
            other => {
                return Err(format!("{context}: unexpected statement {other:?}"));
            }
        }
    }
    if !saw_cmp {
        return Err(format!("{context}: missing comparison assignment to _0"));
    }
    let Some(term) = entry_bb.terminator.as_ref() else {
        return Err(format!("{context}: missing terminator"));
    };
    if !matches!(term.kind, mir::TerminatorKind::Return) {
        return Err(format!("{context}: expected Return terminator, got {:?}", term.kind));
    }
    Ok(())
}

/// Recognize and verify `<T as core::default::Default>::default` for primitive
/// integers and `bool` strictly by diagnostic item `DefId` (`sym::Default` /
/// `sym::default_fn`), sysroot `core` provenance, resolved impl, and
/// `tcx.instance_mir`. User `impl Default` and non-primitive types fail closed.
///
/// `library/core/src/default.rs:104-181`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > #[rustc_diagnostic_item = "Default"]
/// > pub const trait Default: Sized {
/// >     #[rustc_diagnostic_item = "default_fn"]
/// >     fn default() -> Self;
/// > }
/// > default_impl! { bool, false, "Returns the default value of `false`" }
/// > default_impl! { usize, 0, "Returns the default value of `0`" }
fn try_verify_sysroot_default_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(default_trait) = tcx.get_diagnostic_item(rustc_span::sym::Default) else {
        return Ok(None);
    };
    let Some(default_fn) = tcx.get_diagnostic_item(rustc_span::sym::default_fn) else {
        return Ok(None);
    };
    if default_trait.is_local()
        || default_trait.krate != core_crate
        || default_fn.is_local()
        || default_fn.krate != core_crate
    {
        return Ok(None);
    }
    let is_default_method = def_id == default_fn
        || tcx
            .opt_associated_item(def_id)
            .and_then(|item| item.trait_item_def_id())
            == Some(default_fn);
    if !is_default_method {
        return Ok(None);
    }
    let context = "core::default::Default::default";
    let inst = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args)
        .map_err(|err| format!("{context}: failed to resolve Default impl: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable Default impl"))?;
    let ty::InstanceKind::Item(impl_method_did) = inst.def else {
        return Err(format!("{context}: unexpected non-item Default instance {:?}", inst.def));
    };
    if impl_method_did.is_local() || impl_method_did.krate != core_crate {
        return Err(format!(
            "{context}: non-core Default impl `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    let impl_did = tcx
        .impl_of_assoc(impl_method_did)
        .ok_or_else(|| format!("{context}: resolved Default method lacks parent impl"))?;
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(default_fn)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != default_trait
    {
        return Err(format!("{context}: resolved method does not implement core::default::Default"));
    }
    if tcx.intrinsic(impl_method_did).is_some()
        || tcx.generics_of(impl_method_did).count() != 0
        || !tcx.predicates_of(impl_method_did).predicates.is_empty()
        || !inst.args.is_empty()
    {
        return Err(format!(
            "{context}: generic or intrinsic Default impl `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    let sig = tcx.fn_sig(impl_method_did).instantiate_identity().skip_binder();
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() || !sig.inputs().is_empty() {
        return Err(format!("{context}: unexpected Default signature {sig:?}"));
    }
    let out_ty = ty(tcx, sig.output())?;
    if !matches!(out_ty, ir::Ty::Int(_) | ir::Ty::Bool) {
        return Err(format!("{context}: unsupported Default type {out_ty:?}"));
    }
    verify_sysroot_const_return_mir(tcx, typing_env, impl_method_did, 0, &out_ty, 0, context)?;
    Ok(Some(ir::CoreCallOp::DefaultVal { ty: out_ty }))
}

/// Recognize and verify `<() as PartialEq>::{eq, ne}` and forwarding
/// `<&int as PartialEq<&int>>::{eq, ne}` strictly by `LangItem::PartialEq`,
/// diagnostic items `sym::cmp_partialeq_{eq,ne}`, sysroot `core` provenance,
/// resolved impl(s), and `tcx.instance_mir`.
///
/// `library/core/src/cmp.rs:240-266,1872-1900,2117-2129`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`:
///
/// > impl const PartialEq for () {
/// >     fn eq(&self, _other: &()) -> bool { true }
/// >     fn ne(&self, _other: &()) -> bool { false }
/// > }
/// > impl<A: PointeeSized, B: PointeeSized> const PartialEq<&B> for &A
/// > where A: [const] PartialEq<B> {
/// >     fn eq(&self, other: &&B) -> bool { PartialEq::eq(*self, *other) }
/// >     fn ne(&self, other: &&B) -> bool { PartialEq::ne(*self, *other) }
/// > }
fn try_verify_sysroot_partial_eq_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<ir::CoreCallOp>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(peq_trait) = tcx.lang_items().get(rustc_hir::LangItem::PartialEq) else {
        return Ok(None);
    };
    let Some(peq_eq) = tcx.get_diagnostic_item(rustc_span::sym::cmp_partialeq_eq) else {
        return Ok(None);
    };
    let Some(peq_ne) = tcx.get_diagnostic_item(rustc_span::sym::cmp_partialeq_ne) else {
        return Ok(None);
    };
    if peq_trait.is_local()
        || peq_trait.krate != core_crate
        || peq_eq.is_local()
        || peq_eq.krate != core_crate
        || peq_ne.is_local()
        || peq_ne.krate != core_crate
    {
        return Ok(None);
    }
    let trait_item_did = if def_id == peq_eq || def_id == peq_ne {
        def_id
    } else if let Some(tid) = tcx
        .opt_associated_item(def_id)
        .and_then(|item| item.trait_item_def_id())
        && (tid == peq_eq || tid == peq_ne)
    {
        tid
    } else {
        return Ok(None);
    };
    let is_ne = trait_item_did == peq_ne;
    // Preserve the existing structural `[T; N]` `ArrayEq` handler below.
    if !is_ne
        && def_id == peq_eq
        && fn_args
            .first()
            .and_then(|a| a.as_type())
            .is_some_and(|t| matches!(t.kind(), ty::Array(..)))
    {
        return Ok(None);
    }
    // Preserve the existing structural primitive/array `PartialEq::ne`
    // handler below for every receiver other than `&A` and `()`.
    if is_ne
        && def_id == peq_ne
        && fn_args
            .first()
            .and_then(|a| a.as_type())
            .is_some_and(|t| !matches!(t.kind(), ty::Ref(..)) && !t.is_unit())
    {
        return Ok(None);
    }
    let method_name = if is_ne { "ne" } else { "eq" };
    let context = if is_ne {
        "core::cmp::PartialEq::ne"
    } else {
        "core::cmp::PartialEq::eq"
    };
    let inst = ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args)
        .map_err(|err| format!("{context}: failed to resolve PartialEq impl: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable PartialEq impl"))?;
    let ty::InstanceKind::Item(impl_method_did) = inst.def else {
        return Err(format!("{context}: unexpected non-item PartialEq instance {:?}", inst.def));
    };
    if impl_method_did.is_local() || impl_method_did.krate != core_crate {
        return Err(format!(
            "external call to non-core/non-alloc def `{}` is unsupported",
            tcx.def_path_str(impl_method_did)
        ));
    }
    let impl_did = tcx
        .impl_of_assoc(impl_method_did)
        .ok_or_else(|| format!("{context}: resolved PartialEq method lacks parent impl"))?;
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(trait_item_did)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != peq_trait
    {
        return Err(format!("{context}: resolved method does not implement core::cmp::PartialEq"));
    }
    if tcx.intrinsic(impl_method_did).is_some() {
        return Err(format!("{context}: unexpected intrinsic PartialEq impl"));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    let bound_sig = tcx.fn_sig(impl_method_did).instantiate(tcx, inst.args);
    let sig = tcx
        .try_normalize_erasing_regions(typing_env, bound_sig)
        .map_err(|_| format!("{context}: failed to normalize PartialEq signature"))?
        .skip_binder();
    if sig.abi() != ExternAbi::Rust
        || sig.c_variadic()
        || sig.inputs().len() != 2
        || ty(tcx, sig.output())? != ir::Ty::Bool
    {
        return Err(format!("{context}: unexpected PartialEq signature {sig:?}"));
    }
    let in0 = ty(tcx, sig.inputs()[0])?;
    let in1 = ty(tcx, sig.inputs()[1])?;
    match (&in0, &in1) {
        (
            ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee: pt0,
            },
            ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee: pt1,
            },
        ) if **pt0 == ir::Ty::Unit && **pt1 == ir::Ty::Unit => {
            if !inst.args.is_empty()
                || tcx.generics_of(impl_method_did).count() != 0
                || !tcx.predicates_of(impl_method_did).predicates.is_empty()
            {
                return Err(format!("{context}: unexpected generic unit PartialEq impl"));
            }
            let expected_bits = if is_ne { 0 } else { 1 };
            verify_sysroot_const_return_mir(
                tcx,
                typing_env,
                impl_method_did,
                2,
                &ir::Ty::Bool,
                expected_bits,
                context,
            )?;
            Ok(Some(ir::CoreCallOp::UnitPartialEq { is_ne }))
        }
        (
            ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee: pt0,
            },
            ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee: pt1,
            },
        ) => {
            let (
                ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: inner0,
                },
                ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: inner1,
                },
            ) = (&**pt0, &**pt1)
            else {
                return Err(format!(
                    "unsupported PartialEq::{method_name} types ({pt0:?}, {pt1:?})"
                ));
            };
            let (ir::Ty::Int(ity0), ir::Ty::Int(ity1)) = (&**inner0, &**inner1) else {
                return Err(format!(
                    "unsupported PartialEq::{method_name} types ({pt0:?}, {pt1:?})"
                ));
            };
            if ity0 != ity1 {
                return Err(format!(
                    "unsupported PartialEq::{method_name} types ({pt0:?}, {pt1:?})"
                ));
            }
            verify_sysroot_ref_forwarding_partial_eq_mir(
                tcx,
                typing_env,
                impl_method_did,
                inst.args,
                peq_trait,
                trait_item_did,
                *ity0,
                is_ne,
                context,
            )?;
            Ok(Some(ir::CoreCallOp::RefIntPartialEq {
                int_ty: *ity0,
                is_ne,
            }))
        }
        _ => Err(format!(
            "unsupported PartialEq::{method_name} types ({in0:?}, {in1:?})"
        )),
    }
}

/// Verify that sysroot `core`'s forwarding `impl<A, B> PartialEq<&B> for &A`
/// `instance_mir` forwards `(*_1, *_2)` directly to `expected_trait_method`
/// and that the resolved inner `<int as PartialEq>::{eq, ne}` passes
/// [`verify_sysroot_int_partial_eq_mir`].
#[allow(clippy::too_many_arguments)]
fn verify_sysroot_ref_forwarding_partial_eq_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    impl_method_did: DefId,
    impl_args: ty::GenericArgsRef<'tcx>,
    peq_trait: DefId,
    expected_trait_method: DefId,
    ity: IntTy,
    is_ne: bool,
    context: &str,
) -> Result<()> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Err(format!("{context}: sysroot core unavailable"));
    };
    let inner_args = verify_sysroot_ref_forwarding_shape(
        tcx,
        typing_env,
        impl_method_did,
        impl_args,
        expected_trait_method,
        context,
    )?;
    let inner_inst = ty::Instance::try_resolve(tcx, typing_env, expected_trait_method, inner_args)
        .map_err(|err| format!("{context}: failed to resolve inner PartialEq: {err:?}"))?
        .ok_or_else(|| format!("{context}: unresolvable inner PartialEq"))?;
    let ty::InstanceKind::Item(inner_method_did) = inner_inst.def else {
        return Err(format!("{context}: unexpected non-item inner PartialEq instance"));
    };
    if inner_method_did.is_local() || inner_method_did.krate != core_crate {
        return Err(format!(
            "{context}: inner PartialEq impl `{}` is outside sysroot core",
            tcx.def_path_str(inner_method_did)
        ));
    }
    let inner_impl_did = tcx
        .impl_of_assoc(inner_method_did)
        .ok_or_else(|| format!("{context}: inner PartialEq lacks parent impl"))?;
    if tcx.associated_item(inner_method_did).trait_item_def_id() != Some(expected_trait_method)
        || tcx.impl_trait_header(inner_impl_did).trait_ref.skip_binder().def_id != peq_trait
        || tcx.intrinsic(inner_method_did).is_some()
        || tcx.generics_of(inner_method_did).count() != 0
        || !tcx.predicates_of(inner_method_did).predicates.is_empty()
        || !inner_inst.args.is_empty()
    {
        return Err(format!("{context}: unexpected inner PartialEq impl shape"));
    }
    codegen_attrs_for_def(tcx, inner_method_did, false)?;
    verify_sysroot_int_partial_eq_mir(tcx, inner_method_did, ity, is_ne, context)
}

/// Verify that sysroot `core`'s forwarding `impl<A, B> PartialEq<&B> for &A`
/// `instance_mir` is exactly a call of `expected_trait_method` with
/// `copy (*_1)` and `copy (*_2)` into `_0`, followed by `return`, and return
/// the forwarded call's generic arguments instantiated with `impl_args`.
fn verify_sysroot_ref_forwarding_shape<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    impl_method_did: DefId,
    impl_args: ty::GenericArgsRef<'tcx>,
    expected_trait_method: DefId,
    context: &str,
) -> Result<ty::GenericArgsRef<'tcx>> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(impl_method_did));
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 2
        || body.local_decls.len() < 3
    {
        return Err(format!("{context}: unexpected forwarding PartialEq MIR shape"));
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!("{context}: forwarding PartialEq entry block is cleanup"));
    }
    let mut temps: BTreeMap<u32, u32> = BTreeMap::new();
    for stmt in &entry_bb.statements {
        match &stmt.kind {
            mir::StatementKind::Nop => {}
            mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                if l.as_u32() > 2 =>
            {
                temps.remove(&l.as_u32());
            }
            mir::StatementKind::Assign(assign) => {
                let (dst, rv) = &**assign;
                let dst_id = dst.local.as_u32();
                if !dst.projection.is_empty() || dst_id <= 2 {
                    return Err(format!("{context}: unexpected forwarding assignment {dst:?}"));
                }
                let mir::Rvalue::Use(opnd, _) = rv else {
                    return Err(format!("{context}: unexpected forwarding temp rvalue {rv:?}"));
                };
                let Some(src_arg) = deref_arg_source(opnd, &temps) else {
                    return Err(format!("{context}: unexpected forwarding temp source {opnd:?}"));
                };
                temps.insert(dst_id, src_arg);
            }
            other => {
                return Err(format!("{context}: unexpected forwarding statement {other:?}"));
            }
        }
    }
    let Some(term) = entry_bb.terminator.as_ref() else {
        return Err(format!("{context}: missing forwarding terminator"));
    };
    let mir::TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(ret_bb_idx),
        unwind,
        call_source,
        ..
    } = &term.kind
    else {
        return Err(format!(
            "{context}: expected forwarding Call terminator, got {:?}",
            term.kind
        ));
    };
    check_call_source(*call_source)?;
    if matches!(unwind, mir::UnwindAction::Cleanup(_)) {
        return Err(format!("{context}: unexpected cleanup unwind in forwarding PartialEq"));
    }
    if !destination.projection.is_empty() || destination.local != mir::RETURN_PLACE {
        return Err(format!("{context}: forwarding Call destination is not _0"));
    }
    if args.len() != 2
        || deref_arg_source(&args[0].node, &temps) != Some(1)
        || deref_arg_source(&args[1].node, &temps) != Some(2)
    {
        return Err(format!("{context}: forwarding Call arguments do not match (*_1, *_2)"));
    }
    let mir::Operand::Constant(const_op) = func else {
        return Err(format!("{context}: indirect call in forwarding PartialEq"));
    };
    let ty::FnDef(inner_fn_did, inner_poly_args) = *const_op.const_.ty().kind() else {
        return Err(format!("{context}: non-FnDef call in forwarding PartialEq"));
    };
    if inner_fn_did != expected_trait_method {
        return Err(format!(
            "{context}: forwarding PartialEq calls unexpected def `{}`",
            tcx.def_path_str(inner_fn_did)
        ));
    }
    let ret_bb = &body.basic_blocks[*ret_bb_idx];
    if *ret_bb_idx == mir::START_BLOCK || ret_bb.is_cleanup {
        return Err(format!("{context}: unexpected forwarding return block"));
    }
    for stmt in &ret_bb.statements {
        if !is_sysroot_pure_noop_stmt(&stmt.kind) {
            return Err(format!(
                "{context}: unexpected statement {:?} in forwarding return block",
                stmt.kind
            ));
        }
    }
    if !matches!(
        ret_bb.terminator.as_ref().map(|t| &t.kind),
        Some(mir::TerminatorKind::Return)
    ) {
        return Err(format!("{context}: forwarding return block does not Return"));
    }
    // Instantiate the forwarded call's generic arguments.
    tcx.try_normalize_erasing_regions(
        typing_env,
        ty::EarlyBinder::bind(inner_poly_args).instantiate(tcx, impl_args),
    )
    .map_err(|_| format!("{context}: failed to normalize inner PartialEq args"))
}

/// `<Vec<T, A> as Index<I>>` is generic over every `I: SliceIndex<[T]>`
/// (`impl<T, I: SliceIndex<[T]>, A: Allocator> Index<I> for Vec<T, A>`), but
/// `CoreCallOp::VecIndex`/`VecIndexMut` model only `I = usize`, which returns
/// a single element. Ranges and other `SliceIndex` types are refused here
/// rather than relying on the later IR type check.
fn check_vec_index_usize_arg(fn_args: ty::GenericArgsRef<'_>, path: &str) -> Result<()> {
    match fn_args.get(1).and_then(|a| a.as_type()).map(|t| t.kind()) {
        Some(ty::Uint(ty::UintTy::Usize)) => Ok(()),
        _ => Err(format!("non-`usize` index type in `{path}` is unsupported")),
    }
}

/// `Vec::extend_from_slice`, `Vec::resize`, and `Box::clone` are modeled as
/// bitwise copies of the element (`CoreCallOp::VecExtendFromSlice`,
/// `VecResize`, and `BoxClone`), but they call `T::clone` unless `T` is
/// `TrivialClone`. Only then does the library copy bytes, and only then is
/// `T::clone` guaranteed to equal a copy. `resize` clones `n - 1` times
/// (`ptr::write(ptr, value.clone())`), while `extend_from_slice` (through
/// `append_elements`) and `Box::clone` (through `ConvertVec` and `CopySpec`)
/// copy bytes only in their `TrivialClone` specializations. `TrivialClone` is
/// unsafe and documented as: "`Clone::clone` must be equivalent to copying
/// the value, otherwise calling functions such as `slice::clone_from_slice`
/// can have undefined behaviour." It is "automatically implemented when using
/// `#[derive(Clone, Copy)]`" and by every primitive the element fragment
/// admits, so a hand-written `Clone` (which may, say, return a different enum
/// variant) is refused here. The trait is resolved as the `trivial_clone`
/// lang item, never by path.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/clone.rs#L253-L283
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/spec_extend.rs#L40-L58
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/vec/mod.rs#L3655-L3670
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/alloc/src/slice.rs#L408-L460
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/clone/uninit.rs#L12-L82
fn check_trivial_clone_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    fn_args: ty::GenericArgsRef<'tcx>,
    path: &str,
) -> Result<()> {
    let elem = fn_args
        .first()
        .and_then(|a| a.as_type())
        .ok_or_else(|| format!("missing element type in `{path}`"))?;
    let Some(trivial_clone) = tcx.lang_items().get(rustc_hir::LangItem::TrivialClone) else {
        return Err(format!("missing `TrivialClone` lang item for `{path}`"));
    };
    if !implements_trivial_clone(tcx, trivial_clone, elem) {
        return Err(format!(
            "`{path}` on element type {elem:?}, which is not `TrivialClone`, \
             is unsupported"
        ));
    }
    Ok(())
}

/// Whether `elem` implements `TrivialClone`, the lang item `trivial_clone`
/// ([`check_trivial_clone_arg`]).
fn implements_trivial_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    trivial_clone: DefId,
    elem: ty::Ty<'tcx>,
) -> bool {
    use rustc_trait_selection::infer::{InferCtxtExt as _, TyCtxtInferExt as _};
    let (infcx, param_env) =
        tcx.infer_ctxt().build_with_typing_env(TypingEnv::fully_monomorphized());
    infcx
        .type_implements_trait(trivial_clone, [elem], param_env)
        .must_apply_modulo_regions()
}

fn check_alloc_global_arg<'tcx>(
    tcx: TyCtxt<'tcx>,
    fn_args: ty::GenericArgsRef<'tcx>,
    alloc_idx: usize,
    path: &str,
) -> Result<()> {
    if let Some(alloc_ty) = fn_args.get(alloc_idx).and_then(|a| a.as_type())
        && !is_global_allocator(tcx, alloc_ty)
    {
        return Err(format!("non-Global allocator in `{path}` is unsupported"));
    }
    Ok(())
}

/// `SwitchInt` evaluates its operand and selects an explicit or otherwise edge.
/// `Assert` "Evaluates the operand, which must have type `bool`. If it is not
/// equal to `expected`, initiates a panic." Its condition, expected value,
/// message kind, target, and [`unwind_action`] are preserved without
/// normalization.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L853-L870
/// `Unreachable` is retained because "Executing this terminator is UB."
/// Diverging calls (`TerminatorKind::Call { target: None, .. }`, e.g.
/// `zx_process_exit -> !` or `_start -> !`) never return to a continuation
/// block (`target` is "Where to go after this call returns. If none, the
/// call necessarily diverges."). Under `-Cpanic=abort` without a crate-local
/// `#[panic_handler]`, calls to `core::panicking::{panic, panic_nounwind}`
/// carrying a shared `&str` operand lower 1:1 to `ir::Terminator::CoreCall`
/// (`CoreCallOp::PanicAbort`) with that operand; every other diverging call
/// (after [`check_call_source`], including `core::panicking::panic_fmt`)
/// lowers to `ir::Terminator::Unsupported`
/// (`Trusted.MirAst.TerminatorKind.unsupported`), which steps fail-closed to
/// `.fault .unsupported` in `Trusted.MirSemantics` if reachable while
/// permitting verified functions whose diverging guard branches are proved
/// unreachable.
/// Returning calls (`target: Some(_)`) without cleanup unwinds admit four
/// callee classes: intra-crate calls ([`RawTerminator::LocalCall`], direct or
/// dispatched to a crate-local impl by [`local_trait_impl_callee`]),
/// the provided `PartialEq::ne` on crate-local types
/// ([`default_partial_eq_ne`], [`RawTerminator::LocalCallNe`], Profile v2),
/// the closed [`ir::CoreCallOp`] table (Profile v2), and audited `core::num`
/// sysroot calls ([`verify_sysroot_num_call`], both profiles). A sysroot
/// `core` callee in the `CoreCallOp` table always lowers to `CoreCall`.
/// `Drop` is admitted in Profile v2 for unprojected locals and `*r`
/// dereferences (`r: &mut Vec<T>` or `&mut Box<P>`) whose drop glue contains
/// only `Vec`, `Box` (`Global` allocator), structs/tuples/arrays, and `Option`
/// over admitted owned data, with no user `Drop` impls, `ManuallyDrop`, or
/// self-recursive structs ([`check_drop_glue_tree`]).
/// Indirect calls, other generic or external callees, unwinds, assembly, and
/// other terminators stay refused at capture time. `TerminatorKind::Call`
/// runs [`check_call_source`] first so `CallSource::Use` fails closed even
/// for diverging calls.
///
/// Profile v2-only `Assert`s, `Drop`, the provided `ne`, and all `CoreCall`s
/// (both returning ops and diverging `PanicAbort`) select Profile v2;
/// `capture::collect` refuses both Profile v2 and `Assert`-bearing Profile v1
/// bodies under `--stdlib-crate`, where language items such as the `panic_*`
/// family would otherwise shape captured behavior. Admitting other returning
/// calls also widens what `capture.rs` must check under `--stdlib-crate` and
/// what metadata-only emission must evaluate (callee `required_consts`);
/// update `check_stdlib_capability` and the emission note in `capture::run`
/// first.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L692-L740
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L800-L821
fn terminator<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    instances: &mut Vec<ty::Instance<'tcx>>,
) -> Result<RawTerminator> {
    let local_decls = &body.local_decls;
    Ok(match term {
        mir::TerminatorKind::Goto { target } => RawTerminator::Resolved(ir::Terminator::Goto {
            block: target.as_u32(),
        }),
        mir::TerminatorKind::SwitchInt { discr, targets } => {
            RawTerminator::Resolved(ir::Terminator::SwitchInt {
                operand: operand(tcx, typing_env, discr)?,
                targets: targets
                    .iter()
                    .map(|(value, block)| (value, block.as_u32()))
                    .collect(),
                otherwise: targets.otherwise().as_u32(),
            })
        }
        mir::TerminatorKind::Assert {
            cond,
            expected,
            msg,
            target,
            unwind,
        } => {
            let unwind = unwind_action(*unwind, "assert")?;
            let msg_ir = match &**msg {
                mir::AssertMessage::Overflow(op, ..) => ir::AssertKind::Overflow {
                    op: bin_op(*op)?,
                },
                mir::AssertMessage::OverflowNeg(..) => ir::AssertKind::OverflowNeg,
                mir::AssertMessage::DivisionByZero(..) => ir::AssertKind::DivByZero,
                mir::AssertMessage::RemainderByZero(..) => ir::AssertKind::RemByZero,
                mir::AssertMessage::BoundsCheck { .. } => ir::AssertKind::BoundsCheck,
                mir::AssertMessage::MisalignedPointerDereference { .. } => {
                    ir::AssertKind::MisalignedPtrDeref
                }
                mir::AssertMessage::NullPointerDereference => ir::AssertKind::NullPtrDeref,
                other => return Err(format!("unsupported assert message: {other:?}")),
            };
            RawTerminator::Resolved(ir::Terminator::Assert {
                cond: operand(tcx, typing_env, cond)?,
                expected: *expected,
                msg: msg_ir,
                target: target.as_u32(),
                unwind,
            })
        }
        mir::TerminatorKind::Return => RawTerminator::Resolved(ir::Terminator::Ret),
        mir::TerminatorKind::Unreachable => RawTerminator::Resolved(ir::Terminator::Unreachable),
        mir::TerminatorKind::Call {
            func,
            args,
            destination,
            target,
            unwind,
            call_source,
            fn_span: _,
        } => {
            check_call_source(*call_source)?;
            let Some(target_bb) = target else {
                if admit_core_panicking_abort(tcx)
                    && destination.projection.is_empty()
                    && body.local_decls[destination.local].ty.is_never()
                    && args.len() == 1
                    && let Ok(uw) = unwind_action(*unwind, "call")
                    && let Some((_, generic_args, path)) = direct_core_call_callee(tcx, func)
                    && generic_args.is_empty()
                    && matches!(
                        path.as_str(),
                        "core::panicking::panic" | "core::panicking::panic_nounwind"
                    )
                    && matches!(
                        ty(tcx, args[0].node.ty(body, tcx)),
                        Ok(ir::Ty::Ref {
                            mutability: ir::Mutability::Shared,
                            pointee,
                        }) if *pointee == ir::Ty::Str
                    )
                    && let Ok(msg_arg) = operand(tcx, typing_env, &args[0].node)
                {
                    return Ok(RawTerminator::Resolved(ir::Terminator::CoreCall {
                        op: ir::CoreCallOp::PanicAbort,
                        args: vec![msg_arg],
                        dst: place(tcx, destination)?,
                        target: None,
                        unwind: uw,
                    }));
                }
                ctfe::check_diverging_call_no_location(tcx, typing_env, body, func, args)?;
                return Ok(RawTerminator::Resolved(ir::Terminator::Unsupported));
            };
            let mir::Operand::Constant(const_op) = func else {
                return Err(format!("indirect calls are unsupported: {func:?}"));
            };
            if !matches!(
                const_op.const_,
                mir::Const::Val(mir::ConstValue::ZeroSized, _)
            ) {
                return Err(format!("non-zero-sized call callee is unsupported: {func:?}"));
            }
            let ty::FnDef(callee_did, generic_args) = *const_op.const_.ty().kind() else {
                return Err(format!(
                    "calls through non-FnDef values are unsupported: {:?}",
                    const_op.const_.ty()
                ));
            };
            let args = args
                .iter()
                .map(|spanned| operand(tcx, typing_env, &spanned.node))
                .collect::<Result<Vec<_>>>()?;
            if let Some(callee) =
                local_trait_impl_callee(tcx, typing_env, callee_did, generic_args)?
            {
                match callee {
                    LocalCallTarget::Def(callee) => RawTerminator::LocalCall {
                        callee,
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call")?,
                    },
                    LocalCallTarget::Instance(instance) => RawTerminator::InstanceCall {
                        slot: instance_slot(instances, instance),
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call")?,
                    },
                }
            } else if let Some(eq_callee) =
                default_partial_eq_ne(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallNe {
                    eq_callee,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call")?,
                }
            } else if let Some((callee, greater, or_equal)) =
                default_partial_ord(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::PartialOrd { greater, or_equal },
                    callee,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call")?,
                }
            } else if let Some(forwarded) =
                ref_forwarded_local_partial_eq(tcx, typing_env, callee_did, generic_args)?
            {
                let (callee, negate) = match forwarded {
                    RefForwardedPartialEq::Call(callee) => (callee, false),
                    RefForwardedPartialEq::Ne(eq_callee) => (eq_callee, true),
                };
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::RefPartialEq { negate },
                    callee,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call")?,
                }
            } else if let Some((callee, pointee)) =
                local_box_clone(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::LocalCallVia {
                    via: ir::CallVia::BoxClone { pointee },
                    callee,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call")?,
                }
            } else if let Some((trait_id, slot_idx)) =
                virtual_trait_call(tcx, typing_env, callee_did, generic_args)?
            {
                RawTerminator::Resolved(ir::Terminator::VtableCall {
                    trait_id,
                    slot_idx,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call")?,
                })
            } else if let Some(path) = core_or_alloc_def_path(tcx, callee_did) {
                // `core_or_alloc_def_path` pins the callee to the authenticated
                // sysroot `core` or `alloc`, so neither a crate-local
                // `mod core` nor a local crate built with `--crate-name core`
                // reaches this branch. The closed Profile v2 `CoreCallOp`
                // table takes precedence;
                // remaining `core::num` arithmetic goes through the shared
                // sysroot path (both profiles), where `verify_sysroot_num_call`
                // re-checks the callee's `instance_mir` shape.
                match core_call_op(tcx, typing_env, callee_did, generic_args) {
                    Ok(op) => {
                        let unwind = unwind_action(*unwind, "call")?;
                        RawTerminator::Resolved(ir::Terminator::CoreCall {
                            op,
                            args,
                            dst: place(tcx, destination)?,
                            target: Some(target_bb.as_u32()),
                            unwind,
                        })
                    }
                    Err(core_err) => {
                        if parse_sysroot_num_path(&path).is_none() {
                            return Err(core_err);
                        }
                        if !generic_args.is_empty() {
                            return Err(format!(
                                "sysroot numeric function `{path}` unexpectedly instantiated"
                            ));
                        }
                        let op = verify_sysroot_num_call(tcx, callee_did, &path)?;
                        RawTerminator::Resolved(ir::Terminator::SysrootCall {
                            op,
                            args,
                            dst: local(destination)?,
                            target: Some(target_bb.as_u32()),
                            unwind: unwind_action(*unwind, "call")?,
                        })
                    }
                }
            } else {
                let path = canonical_def_path(tcx, callee_did);
                let Some(local_callee) = callee_did.as_local() else {
                    return Err(format!("calls to external function `{path}` are unsupported"));
                };
                if !is_uninstantiated_callable(tcx, callee_did) {
                    let instance = generic_call_instance(tcx, callee_did, generic_args, &path)?;
                    return Ok(RawTerminator::InstanceCall {
                        slot: instance_slot(instances, instance),
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call")?,
                    });
                }
                if ctfe::def_requires_caller_location(tcx, callee_did) {
                    return Err(format!(
                        "intra-crate calls to #[track_caller] function `{path}` are unsupported"
                    ));
                }
                RawTerminator::LocalCall {
                    callee: local_callee,
                    args,
                    dst: local(destination)?,
                    target: Some(target_bb.as_u32()),
                    unwind: unwind_action(*unwind, "call")?,
                }
            }
        }
        mir::TerminatorKind::Drop {
            place: dropped,
            target,
            unwind,
            replace: _,
            drop,
            async_fut,
        } => {
            // `drop` and `async_fut` exist only "for async drop".
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L784-L787
            if drop.is_some() || async_fut.is_some() {
                return Err("async drop terminators are unsupported".into());
            }
            let unwind_ir = unwind_action(*unwind, "drop")?;
            // After drop elaboration, "`Drop` terminators are a complete nop
            // for types that have no drop glue. For other types, `Drop`
            // terminators behave exactly like a call to
            // `core::mem::drop_glue` with a reference to the given place."
            // Elaboration has already resolved drop flags: a place that is not
            // maybe-initialized becomes `DropStyle::Dead` (the `Drop` is
            // replaced by a `Goto`), and a maybe-uninitialized one is guarded
            // by an explicit boolean flag local and `SwitchInt`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L744-L746
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/elaborate_drops.rs#L187-L192
            let dropped_ty = dropped.ty(local_decls, tcx).ty;
            if dropped_ty.has_non_region_param() {
                return Err(format!("Drop of generic type {dropped_ty:?} is unsupported"));
            }
            // If `needs_drop` "returns `false`, then `ty` definitely has no
            // destructor (i.e., no drop glue)". Cross-check that drop glue
            // resolution for such a type is the empty `DropGlue(_, None)` shim.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L1288-L1290
            let needs_drop = dropped_ty.needs_drop(tcx, typing_env);
            if needs_drop {
                check_drop_glue_tree(tcx, typing_env, dropped_ty, &mut Vec::new())?;
            } else if !matches!(
                ty::Instance::resolve_drop_glue(tcx, dropped_ty).def,
                ty::InstanceKind::DropGlue(_, None)
            ) {
                return Err(format!(
                    "Drop of {dropped_ty:?}: `needs_drop` is false but drop glue is not empty"
                ));
            }
            // The model decides whether to run drop glue from the type
            // (`Trusted.MirSemantics.tyNeedsDropV2`, mirrored by
            // `ir::Ty::needs_drop_v2`), so it must agree with `rustc`.
            let model_ty = ty(tcx, dropped_ty)?;
            if model_ty.needs_drop_v2() != needs_drop {
                return Err(format!(
                    "Drop of {dropped_ty:?}: rustc `needs_drop` is {needs_drop}, but the \
                     model's drop-glue predicate disagrees"
                ));
            }
            RawTerminator::Resolved(ir::Terminator::Drop {
                place: place(tcx, dropped)?,
                target: target.as_u32(),
                unwind: unwind_ir,
            })
        }
        other => return Err(format!("unsupported terminator: {other:?}")),
    })
}

/// Refuse a dropped type `t` (with drop glue) whose glue the model does not
/// run exactly. The destructor of a type "consists of: 1. If `T: Drop`,
/// calling `<T as core::ops::Drop>::drop` 2. Recursively running the
/// destructor of all of its fields", so this walks every type the glue
/// reaches:
///
/// - `Vec<T>` and `Box<P>` (with the `Global` allocator) are the only `Drop`
///   impls the model runs (`Trusted.MirSemantics.dropVecV2` and `dropBoxV2`);
///   their elements or pointee are walked in turn.
/// - Any other ADT with a `Drop` impl (`has_dtor`), and `ManuallyDrop`, are
///   refused.
/// - `Option<T>` has no `Drop` impl, so its glue drops the payload of `Some`
///   (`Trusted.MirSemantics.dropGlueV2`); the payload is walked in turn.
/// - Tuples, arrays, slices, and crate-local structs are walked field by
///   field. A non-recursive payload enum (`Result` or a crate-local enum)
///   drops the fields of its active variant (`dropGlueV2`), so the fields of
///   every variant are walked. References, raw pointers, and scalars end the
///   walk because their glue is empty. Every other type is refused.
/// - A self-recursive struct or payload enum runs the same glue through
///   `Trusted.MirSemantics.dropGlueFuelV2`. Its fields are walked once:
///   `visiting` holds the ADTs on the current path, and re-entering one (the
///   back edge under a `Box` or `Vec`) ends the walk, since its glue is the
///   glue already being checked.
///
/// https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/destructors.md?plain=1#L7-L15
fn check_drop_glue_tree<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<ty::Ty<'tcx>>,
) -> Result<()> {
    match *t.kind() {
        ty::Bool
        | ty::Char
        | ty::Int(_)
        | ty::Uint(_)
        | ty::Never
        | ty::Ref(..)
        | ty::RawPtr(..) => Ok(()),
        ty::Tuple(fields) => {
            for field in fields {
                check_drop_glue_tree(tcx, typing_env, field, visiting)?;
            }
            Ok(())
        }
        ty::Array(elem, _) | ty::Slice(elem) => {
            check_drop_glue_tree(tcx, typing_env, elem, visiting)
        }
        ty::Adt(adt, args) => {
            if adt.is_manually_drop() {
                return Err(format!(
                    "Drop of a type containing ManuallyDrop ({t:?}) is unsupported"
                ));
            }
            // A back edge of a self-recursive type: its glue is the one being
            // checked further up the path.
            if visiting.contains(&t) {
                return Ok(());
            }
            let model = ty(tcx, t)?;
            match model {
                ir::Ty::Vec { .. } | ir::Ty::Box { .. } => {
                    let Some(inner) = args.first().and_then(|arg| arg.as_type()) else {
                        return Err(format!("unsupported owned handle type in drop glue: {t:?}"));
                    };
                    check_drop_glue_tree(tcx, typing_env, inner, visiting)
                }
                ir::Ty::Option { .. } => {
                    let Some(payload) = args.first().and_then(|arg| arg.as_type()) else {
                        return Err(format!("unsupported Option type in drop glue: {t:?}"));
                    };
                    check_drop_glue_tree(tcx, typing_env, payload, visiting)
                }
                _ => {
                    if adt.has_dtor(tcx) {
                        return Err(format!(
                            "Drop of a type with a Drop impl ({t:?}) is unsupported"
                        ));
                    }
                    visiting.push(t);
                    let result = adt.all_fields().try_for_each(|field| {
                        let field_ty = tcx
                            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                            .map_err(|err| {
                                format!("unnormalizable field of {t:?} in drop glue: {err:?}")
                            })?;
                        check_drop_glue_tree(tcx, typing_env, field_ty, visiting)
                    });
                    visiting.pop();
                    result
                }
            }
        }
        _ => Err(format!("unsupported type in drop glue: {t:?}")),
    }
}

/// Resolve a trait method call that dispatches to a crate-local impl item,
/// such as `<Pair as PartialEq>::eq` for `a == b`, or return `None` when the
/// call does not resolve to a different crate-local item.
///
/// `Instance::try_resolve` "is used to find the precise code that will run
/// for a trait method invocation, if known". The resolved item must satisfy
/// the same restrictions as a direct intra-crate
/// [`RawTerminator::LocalCall`] callee (a non-generic method without
/// `#[track_caller]`), so its captured uninstantiated body is exactly the
/// code the call executes.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L476
fn virtual_trait_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<(u32, usize)>> {
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
        Ok(Some(ty::Instance {
            def: ty::InstanceKind::Virtual(trait_item_id, slot_idx),
            args: rcvr_args,
        })) => (trait_item_id, slot_idx, rcvr_args),
        _ => return Ok(None),
    };
    let (trait_item_id, slot_idx, rcvr_args) = resolved;
    let path = canonical_def_path(tcx, trait_item_id);
    if !trait_item_id.is_local() {
        return Err(format!("non-local virtual trait call `{path}` is unsupported"));
    }
    if !matches!(tcx.def_kind(trait_item_id), DefKind::AssocFn) {
        return Err(format!("virtual call to non-method `{path}` is unsupported"));
    }
    let gens = tcx.generics_of(trait_item_id);
    if gens
        .own_params
        .iter()
        .any(|p| !matches!(p.kind, ty::GenericParamDefKind::Lifetime))
    {
        return Err(format!(
            "virtual call to generic trait method `{path}` is unsupported"
        ));
    }
    if ctfe::def_requires_caller_location(tcx, def_id)
        || ctfe::def_requires_caller_location(tcx, trait_item_id)
        || tcx
            .codegen_fn_attrs(trait_item_id)
            .flags
            .contains(CodegenFnAttrFlags::TRACK_CALLER)
    {
        return Err(format!(
            "virtual call to #[track_caller] trait method `{path}` is unsupported"
        ));
    }
    let bound_sig = tcx.fn_sig(trait_item_id).instantiate(tcx, rcvr_args);
    let Ok(norm_sig) = tcx.try_normalize_erasing_regions(typing_env, bound_sig) else {
        return Err(format!(
            "failed to normalize virtual trait method signature `{path}`"
        ));
    };
    let sig = tcx.instantiate_bound_regions_with_erased(norm_sig);
    if sig.abi() != ExternAbi::Rust || sig.c_variadic() || sig.safety().is_unsafe() {
        return Err(format!(
            "unsafe, variadic, or non-Rust ABI virtual trait method `{path}` is unsupported"
        ));
    }
    let Some(self_ty) = rcvr_args.first().and_then(|a| a.as_type()) else {
        return Err(format!("missing virtual receiver type for `{path}`"));
    };
    let ir::Ty::DynTrait { trait_id } = ty(tcx, self_ty)? else {
        return Err(format!(
            "virtual receiver {self_ty:?} is not dyn Trait in `{path}`"
        ));
    };
    Ok(Some((trait_id, slot_idx)))
}

fn local_trait_impl_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<LocalCallTarget<'tcx>>> {
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. }))
            if resolved != def_id =>
        {
            resolved
        }
        _ => return Ok(None),
    };
    let Some(local) = resolved.as_local() else {
        return Ok(None);
    };
    let path = item_identity(tcx, resolved);
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) {
        return Err(format!(
            "calls to generic or monomorphized functions (`{path}`) are unsupported"
        ));
    }
    // A generic impl item (a generic method, or one of a generic impl) runs
    // as the monomorphic instance the call resolves to.
    if !is_uninstantiated_callable(tcx, resolved) {
        let instance = generic_call_instance(tcx, def_id, fn_args, &path)?;
        return Ok(Some(LocalCallTarget::Instance(instance)));
    }
    if tcx.codegen_fn_attrs(resolved).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!(
            "intra-crate calls to #[track_caller] function `{path}` are unsupported"
        ));
    }
    Ok(Some(LocalCallTarget::Def(local)))
}

/// Whether the crate-local callable `def` is captured as its own definition,
/// without instantiation, as `body_inner` does for a body with no instance:
/// every generic parameter of `def` and its parents is a lifetime, and none of
/// them has predicates. Lifetimes select no runtime value or layout, so every
/// instantiation of such a definition captures to the same body, and a call
/// to it is a [`RawTerminator::LocalCall`] keyed by the definition rather
/// than an instance with its own (equal) identity.
pub(crate) fn is_uninstantiated_callable(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let mut cur = Some(def);
    while let Some(did) = cur {
        let gens = tcx.generics_of(did);
        if gens
            .own_params
            .iter()
            .any(|param| !matches!(param.kind, ty::GenericParamDefKind::Lifetime))
            || !tcx.predicates_of(did).predicates.is_empty()
        {
            return false;
        }
        cur = gens.parent;
    }
    true
}

/// The crate-local callee of a [`RawTerminator::LocalCall`] (a definition
/// without generics, captured as itself) or [`RawTerminator::InstanceCall`]
/// (a monomorphic instance of a generic function).
pub(crate) enum LocalCallTarget<'tcx> {
    Def(LocalDefId),
    Instance(ty::Instance<'tcx>),
}

/// Resolve a call of the generic crate-local function `callee` with the
/// generic arguments `args` of an already monomorphic body to the instance it
/// runs ([`crate::mono::resolve_concrete_instance`]), which capture then
/// extracts as its own body. The resolved item must satisfy the other
/// restrictions on an intra-crate callee: no `#[track_caller]`.
///
/// `rustc`'s monomorphization collector resolves a direct call the same way,
/// from the callee's `ty::FnDef(def_id, args)`: `ty::Instance::expect_resolve`
/// with `ty::TypingEnv::fully_monomorphized()`, `def_id`, and `args`
/// (`visit_fn_use`).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L951-L959
fn generic_call_instance<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee: DefId,
    args: ty::GenericArgsRef<'tcx>,
    path: &str,
) -> Result<ty::Instance<'tcx>> {
    let instance = crate::mono::resolve_concrete_instance(tcx, callee, args, path)
        .map_err(|reason| format!("call to generic function `{path}`: {reason}"))?;
    let resolved = instance.def_id();
    if tcx.codegen_fn_attrs(resolved).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!(
            "intra-crate calls to #[track_caller] function `{}` are unsupported",
            instance_path(tcx, instance)
        ));
    }
    Ok(instance)
}

/// The slot of `instance` in `instances`, appending it when new.
fn instance_slot<'tcx>(
    instances: &mut Vec<ty::Instance<'tcx>>,
    instance: ty::Instance<'tcx>,
) -> usize {
    match instances.iter().position(|seen| *seen == instance) {
        Some(slot) => slot,
        None => {
            instances.push(instance);
            instances.len() - 1
        }
    }
}

/// Recognize `<Box<T> as Clone>::clone`, for the global allocator and a
/// crate-local `T` that is not `TrivialClone`, and return `T`'s crate-local
/// `clone` and `T`.
///
/// `alloc` implements it as (`library/alloc/src/boxed.rs:2043-2049`,
/// `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// > "let mut boxed = Self::new_uninit_in(self.1.clone());
/// > unsafe {
/// >     (**self).clone_to_uninit(boxed.as_mut_ptr().cast());
/// >     boxed.assume_init()
/// > }"
///
/// `clone_to_uninit` on a sized `T: Clone` is `CopySpec::clone_one`
/// (`library/core/src/clone.rs:631-637`), whose default body for a `T` that
/// is not `TrivialClone` is (`library/core/src/clone/uninit.rs:12-22`):
///
/// > "ptr::write(dst, src.clone());"
///
/// So the call allocates an uninitialized box for `T`, runs `T::clone` on the
/// boxed value, and writes the result into the box;
/// [`verify_sysroot_box_clone_mir`] checks that the pinned `instance_mir`s
/// are exactly that. Capture keeps the call itself, with its argument, as
/// `ir::Terminator::CallVia` with `ir::CallVia::BoxClone`, whose model
/// (`Trusted.MirSemantics.evalCallViaV2`) performs those three steps in that
/// order around a call of the `clone` found here. That `clone` must resolve
/// like an intra-crate callee ([`local_trait_impl_callee`]: a method without
/// generics or `#[track_caller]`). A `TrivialClone` `T` stays the bitwise
/// copy `CoreCallOp::BoxClone`.
fn local_box_clone<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    clone_did: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<(LocalDefId, ir::Ty)>> {
    if core_def_path(tcx, clone_did).as_deref() != Some("core::clone::Clone::clone") {
        return Ok(None);
    }
    let Some(self_ty) = fn_args.first().and_then(|a| a.as_type()) else {
        return Ok(None);
    };
    let ty::Adt(box_def, _) = *self_ty.kind() else {
        return Ok(None);
    };
    if !box_def.is_box() {
        return Ok(None);
    }
    let pointee = self_ty.expect_boxed_ty();
    let ty::Adt(pointee_adt, _) = *pointee.kind() else {
        return Ok(None);
    };
    if !pointee_adt.did().is_local() {
        return Ok(None);
    }
    let Some(trivial_clone) = tcx.lang_items().get(rustc_hir::LangItem::TrivialClone) else {
        return Err("missing `TrivialClone` lang item for `Box::clone`".into());
    };
    if implements_trivial_clone(tcx, trivial_clone, pointee) {
        return Ok(None);
    }
    let context = format!("`Box<{pointee:?}>::clone`");
    let (impl_did, impl_args) =
        match ty::Instance::try_resolve(tcx, typing_env, clone_did, fn_args) {
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), args })) => {
                (resolved, args)
            }
            _ => return Err(format!("{context} does not resolve to an item")),
        };
    if core_or_alloc_def_path(tcx, impl_did).as_deref()
        != Some("<alloc::boxed::Box<T, A> as core::clone::Clone>::clone")
    {
        return Err(format!("{context} does not resolve to `alloc`'s `Box::clone`"));
    }
    check_alloc_global_arg(tcx, impl_args, 1, &context)?;
    verify_sysroot_box_clone_mir(
        tcx, typing_env, impl_did, impl_args, clone_did, pointee, &context,
    )?;
    let clone_args = tcx.mk_args(&[pointee.into()]);
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, clone_did, clone_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) => resolved,
        _ => return Err(format!("{context}: `{pointee:?}::clone` does not resolve to an item")),
    };
    let Some(clone_callee) = resolved.as_local() else {
        return Err(format!("{context}: `{pointee:?}::clone` is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) || tcx.generics_of(resolved).count() != 0
    {
        return Err(format!("{context}: `{pointee:?}::clone` is generic or not a method"));
    }
    if tcx.codegen_fn_attrs(resolved).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!("{context}: `{pointee:?}::clone` is #[track_caller]"));
    }
    Ok(Some((clone_callee, ty(tcx, pointee)?)))
}

/// Where a local of `alloc`'s `<Box<T, A> as Clone>::clone` body got its
/// value ([`verify_sysroot_box_clone_mir`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum BoxCloneOrigin {
    /// `self`'s box pointer, `(*self).0.0: NonNull<T>`.
    SelfNonNull,
    /// That pointer transmuted to `*const T`.
    SelfPtr,
    /// `&*` of that pointer: `&**self`.
    SelfRef,
    /// The new box's pointer, `boxed.0.0` transmuted to a raw pointer.
    NewPtr,
    /// `&raw mut *` of the new box's pointer, or a pointer cast of it.
    NewRaw,
}

/// Verify the sysroot MIR that `local_box_clone` relies on.
///
/// `alloc`'s `<Box<T, A> as Clone>::clone` `instance_mir` must be exactly:
/// `x = &(*self).1`; `a = <A as Clone>::clone(x)`, which must resolve to
/// `Global`'s `clone`; `boxed = Box::<T, A>::new_uninit_in(a)`; then, from
/// only `self`'s box pointer and `boxed`'s pointer,
/// `<T as CopySpec>::clone_one(&**self, <boxed as *mut T>)`; then
/// `_0 = boxed` by transmute, and `return`. This is the source quoted at
/// [`local_box_clone`] with `as_mut_ptr`, `cast`, `clone_to_uninit`, and
/// `assume_init` inlined. `<T as CopySpec>::clone_one` must resolve to a body
/// that is exactly `v = <T as Clone>::clone(src)`; `(*dst) = move v`;
/// `return` (the default `ptr::write(dst, src.clone())` with `ptr::write`
/// inlined), not the `TrivialClone` specialization. Any other shape is
/// refused.
#[allow(clippy::too_many_arguments)]
fn verify_sysroot_box_clone_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    impl_did: DefId,
    impl_args: ty::GenericArgsRef<'tcx>,
    clone_did: DefId,
    pointee: ty::Ty<'tcx>,
    context: &str,
) -> Result<()> {
    fn plain_body(body: &mir::Body<'_>, arg_count: usize) -> bool {
        body.arg_count == arg_count
            && body.tainted_by_errors.is_none()
            && body.coroutine.is_none()
            && body.spread_arg.is_none()
    }
    fn is_marker(stmt: &mir::StatementKind<'_>) -> bool {
        matches!(
            stmt,
            mir::StatementKind::StorageLive(_)
                | mir::StatementKind::StorageDead(_)
                | mir::StatementKind::Nop
        )
    }
    fn unprojected(place: &mir::Place<'_>) -> Option<u32> {
        place.projection.is_empty().then(|| place.local.as_u32())
    }
    fn operand_local(op: &mir::Operand<'_>) -> Option<u32> {
        match op {
            mir::Operand::Copy(p) | mir::Operand::Move(p) => unprojected(p),
            _ => None,
        }
    }
    type Call<'a, 'tcx> = (
        DefId,
        ty::GenericArgsRef<'tcx>,
        &'a [rustc_span::Spanned<mir::Operand<'tcx>>],
        u32,
        mir::BasicBlock,
    );
    // A returning call `dst = f::<args>(ops)` with an unprojected `dst`.
    fn call<'a, 'tcx>(term: &'a mir::TerminatorKind<'tcx>) -> Option<Call<'a, 'tcx>> {
        let mir::TerminatorKind::Call {
            func: mir::Operand::Constant(c),
            args,
            destination,
            target: Some(target),
            ..
        } = term
        else {
            return None;
        };
        let ty::FnDef(did, fn_args) = *c.const_.ty().kind() else {
            return None;
        };
        Some((did, fn_args, args.as_ref(), unprojected(destination)?, *target))
    }
    let instantiate = |fn_args: ty::GenericArgsRef<'tcx>| {
        tcx.try_normalize_erasing_regions(
            typing_env,
            ty::EarlyBinder::bind(fn_args).instantiate(tcx, impl_args),
        )
        .map_err(|_| format!("{context}: failed to normalize sysroot call arguments"))
    };
    let refuse = |what: &str| Err(format!("{context}: unexpected `Box::clone` MIR: {what}"));
    let body = tcx.instance_mir(ty::InstanceKind::Item(impl_did));
    if !plain_body(body, 1) {
        return refuse("signature");
    }
    let block = |bb: mir::BasicBlock| -> Result<&mir::BasicBlockData<'tcx>> {
        let data = &body.basic_blocks[bb];
        if data.is_cleanup {
            return Err(format!("{context}: unexpected `Box::clone` MIR: cleanup block"));
        }
        data.terminator
            .as_ref()
            .map(|_| data)
            .ok_or_else(|| format!("{context}: unexpected `Box::clone` MIR: no terminator"))
    };

    // `x = &(*self).1; a = <A as Clone>::clone(x)`.
    let bb0 = block(mir::START_BLOCK)?;
    let mut alloc_ref = None;
    for stmt in &bb0.statements {
        match &stmt.kind {
            k if is_marker(k) => {}
            mir::StatementKind::Assign(assign)
                if alloc_ref.is_none()
                    && matches!(
                        &assign.1,
                        mir::Rvalue::Ref(_, mir::BorrowKind::Shared, p)
                            if p.local.as_u32() == 1
                                && matches!(
                                    p.projection.as_slice(),
                                    [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)]
                                        if f.as_u32() == 1
                                )
                    ) =>
            {
                alloc_ref = unprojected(&assign.0).filter(|l| *l > 1);
            }
            _ => return refuse("allocator borrow"),
        }
    }
    let Some((did, fn_args, args, alloc_val, bb1)) = call(&bb0.terminator().kind) else {
        return refuse("allocator clone call");
    };
    let alloc_clone = ty::Instance::try_resolve(tcx, typing_env, did, instantiate(fn_args)?);
    if did != clone_did
        || args.len() != 1
        || alloc_ref.is_none()
        || operand_local(&args[0].node) != alloc_ref
        || !matches!(
            alloc_clone,
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(d), .. }))
                if core_or_alloc_def_path(tcx, d).as_deref()
                    == Some("<alloc::alloc::Global as core::clone::Clone>::clone")
        )
    {
        return refuse("allocator clone call");
    }

    // `boxed = Box::<T, A>::new_uninit_in(a)`.
    let bb1 = block(bb1)?;
    let Some((did, _, args, boxed, bb2)) = call(&bb1.terminator().kind) else {
        return refuse("allocation call");
    };
    if !bb1.statements.iter().all(|s| is_marker(&s.kind))
        || core_or_alloc_def_path(tcx, did).as_deref()
            != Some("alloc::boxed::Box::<T, A>::new_uninit_in")
        || args.len() != 1
        || operand_local(&args[0].node) != Some(alloc_val)
        || boxed <= 1
    {
        return refuse("allocation call");
    }

    // `clone_one(&**self, <boxed as *mut T>)`.
    let bb2 = block(bb2)?;
    let mut origin: BTreeMap<u32, BoxCloneOrigin> = BTreeMap::new();
    for stmt in &bb2.statements {
        if is_marker(&stmt.kind) {
            continue;
        }
        let mir::StatementKind::Assign(assign) = &stmt.kind else {
            return refuse("pointer statement");
        };
        let Some(dst) = unprojected(&assign.0).filter(|l| *l > 1 && *l != boxed) else {
            return refuse("pointer statement destination");
        };
        let from = |op: &mir::Operand<'_>| operand_local(op).and_then(|l| origin.get(&l).copied());
        let derefs = |p: &mir::Place<'_>| {
            matches!(p.projection.as_slice(), [mir::ProjectionElem::Deref])
                .then(|| origin.get(&p.local.as_u32()).copied())
                .flatten()
        };
        let is_ptr_field = |p: &mir::Place<'_>, base: u32, deref: bool| {
            let fields = |rest: &[mir::PlaceElem<'_>]| {
                matches!(
                    rest,
                    [mir::ProjectionElem::Field(a, _), mir::ProjectionElem::Field(b, _)]
                        if a.as_u32() == 0 && b.as_u32() == 0
                )
            };
            p.local.as_u32() == base
                && match (deref, p.projection.as_slice()) {
                    (true, [mir::ProjectionElem::Deref, rest @ ..]) => fields(rest),
                    (false, rest) => fields(rest),
                    _ => false,
                }
        };
        let o = match &assign.1 {
            mir::Rvalue::Use(mir::Operand::Copy(p) | mir::Operand::Move(p), _)
                if is_ptr_field(p, 1, true) =>
            {
                BoxCloneOrigin::SelfNonNull
            }
            mir::Rvalue::Cast(mir::CastKind::Transmute, op, _)
                if from(op) == Some(BoxCloneOrigin::SelfNonNull) =>
            {
                BoxCloneOrigin::SelfPtr
            }
            mir::Rvalue::Cast(mir::CastKind::Transmute, mir::Operand::Copy(p), _)
                if is_ptr_field(p, boxed, false) =>
            {
                BoxCloneOrigin::NewPtr
            }
            mir::Rvalue::Ref(_, mir::BorrowKind::Shared, p)
                if derefs(p) == Some(BoxCloneOrigin::SelfPtr) =>
            {
                BoxCloneOrigin::SelfRef
            }
            mir::Rvalue::RawPtr(mir::RawPtrKind::Mut, p)
                if derefs(p) == Some(BoxCloneOrigin::NewPtr) =>
            {
                BoxCloneOrigin::NewRaw
            }
            mir::Rvalue::Cast(mir::CastKind::PtrToPtr, op, _)
                if from(op) == Some(BoxCloneOrigin::NewRaw) =>
            {
                BoxCloneOrigin::NewRaw
            }
            _ => return refuse("pointer statement"),
        };
        if origin.insert(dst, o).is_some() {
            return refuse("pointer local assigned twice");
        }
    }
    let Some((clone_one_did, fn_args, args, _, bb3)) = call(&bb2.terminator().kind) else {
        return refuse("clone_one call");
    };
    let arg_origin = |i: usize| operand_local(&args[i].node).and_then(|l| origin.get(&l).copied());
    if core_def_path(tcx, clone_one_did).as_deref()
        != Some("core::clone::uninit::CopySpec::clone_one")
        || args.len() != 2
        || arg_origin(0) != Some(BoxCloneOrigin::SelfRef)
        || arg_origin(1) != Some(BoxCloneOrigin::NewRaw)
    {
        return refuse("clone_one call");
    }
    let clone_one_args = instantiate(fn_args)?;
    if clone_one_args.first().and_then(|a| a.as_type()) != Some(pointee) {
        return refuse("clone_one type");
    }

    // `_0 = boxed` (by transmute, possibly through a moved copy); `return`.
    let bb3 = block(bb3)?;
    let mut boxed_copy = None;
    let mut returned = false;
    for stmt in &bb3.statements {
        match &stmt.kind {
            k if is_marker(k) => {}
            mir::StatementKind::Assign(assign) => {
                let dst = unprojected(&assign.0);
                match &assign.1 {
                    mir::Rvalue::Use(mir::Operand::Move(p), _)
                        if boxed_copy.is_none()
                            && unprojected(p) == Some(boxed)
                            && dst.is_some_and(|d| d > 1 && d != boxed) =>
                    {
                        boxed_copy = dst;
                    }
                    mir::Rvalue::Cast(mir::CastKind::Transmute, op, _)
                        if !returned
                            && dst == Some(0)
                            && (operand_local(op) == Some(boxed)
                                || (boxed_copy.is_some() && operand_local(op) == boxed_copy)) =>
                    {
                        returned = true;
                    }
                    _ => return refuse("return statement"),
                }
            }
            _ => return refuse("return statement"),
        }
    }
    if !returned || !matches!(bb3.terminator().kind, mir::TerminatorKind::Return) {
        return refuse("return");
    }

    // `<T as CopySpec>::clone_one` must be `(*dst) = <T as Clone>::clone(src)`.
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, clone_one_did, clone_one_args) {
        Ok(Some(ty::Instance { def: def @ ty::InstanceKind::Item(d), .. }))
            if core_def_path(tcx, d).is_some() =>
        {
            def
        }
        _ => return refuse("clone_one resolution"),
    };
    let body = tcx.instance_mir(resolved);
    if !plain_body(body, 2) {
        return refuse("clone_one signature");
    }
    let refuse_one = || Err(format!("{context}: unexpected `CopySpec::clone_one` MIR"));
    let entry = &body.basic_blocks[mir::START_BLOCK];
    let Some((did, fn_args, args, value, next)) =
        entry.terminator.as_ref().and_then(|t| call(&t.kind))
    else {
        return refuse_one();
    };
    let clone_arg = tcx
        .try_normalize_erasing_regions(
            typing_env,
            ty::EarlyBinder::bind(fn_args).instantiate(tcx, clone_one_args),
        )
        .ok()
        .and_then(|a| a.first().and_then(|a| a.as_type()));
    if entry.is_cleanup
        || !entry.statements.iter().all(|s| is_marker(&s.kind))
        || did != clone_did
        || clone_arg != Some(pointee)
        || args.len() != 1
        || operand_local(&args[0].node) != Some(1)
        || value <= 2
    {
        return refuse_one();
    }
    let next = &body.basic_blocks[next];
    let mut wrote = false;
    for stmt in &next.statements {
        match &stmt.kind {
            k if is_marker(k) => {}
            mir::StatementKind::Assign(assign)
                if !wrote
                    && assign.0.local.as_u32() == 2
                    && matches!(assign.0.projection.as_slice(), [mir::ProjectionElem::Deref])
                    && matches!(
                        &assign.1,
                        mir::Rvalue::Use(mir::Operand::Move(p), _) if unprojected(p) == Some(value)
                    ) =>
            {
                wrote = true;
            }
            _ => return refuse_one(),
        }
    }
    if next.is_cleanup
        || !wrote
        || !matches!(next.terminator.as_ref().map(|t| &t.kind), Some(mir::TerminatorKind::Return))
    {
        return refuse_one();
    }
    Ok(())
}

/// The crate-local code that `<&A as PartialEq<&A>>::{eq, ne}` runs
/// ([`ref_forwarded_local_partial_eq`]).
enum RefForwardedPartialEq {
    /// A crate-local `eq`, or an overriding crate-local `ne`.
    Call(LocalDefId),
    /// The provided `ne`, executed as the crate-local `eq` item and negated
    /// ([`default_partial_eq_ne`]).
    Ne(LocalDefId),
}

/// Recognize `core::cmp::PartialEq::{eq, ne}` on `&A` against `&A`, where `A`
/// is a crate-local type, and return the crate-local code that the call runs.
///
/// Sysroot `core` implements the trait for shared references by forwarding
/// through one dereference (`library/core/src/cmp.rs`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// > "fn eq(&self, other: &&B) -> bool {
/// >     PartialEq::eq(*self, *other)
/// > }"
///
/// and likewise for `ne`. [`verify_sysroot_ref_forwarding_shape`] checks that
/// the resolved impl's `instance_mir` is exactly that call followed by
/// `return`. Capture keeps the call itself, with its arguments, as
/// `ir::Terminator::CallVia` with `ir::CallVia::RefPartialEq`, whose model
/// (`Trusted.MirSemantics.evalCallViaV2`) executes that body: it reads `*a`
/// and `*b` and calls the crate-local method found here. That method must
/// resolve like an intra-crate callee ([`local_trait_impl_callee`]: an `eq`
/// or an overriding `ne` item without generics or `#[track_caller]`) or be
/// the provided `ne` ([`default_partial_eq_ne`]), whose `eq` the model calls
/// and negates. Any other reference comparison on a crate-local type is
/// refused.
fn ref_forwarded_local_partial_eq<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<RefForwardedPartialEq>> {
    let Some(core_crate) = sysroot_core_crate(tcx) else {
        return Ok(None);
    };
    let Some(peq_trait) = tcx.lang_items().get(rustc_hir::LangItem::PartialEq) else {
        return Ok(None);
    };
    let is_ne = match core_def_path(tcx, def_id).as_deref() {
        Some("core::cmp::PartialEq::eq") => false,
        Some("core::cmp::PartialEq::ne") => true,
        _ => return Ok(None),
    };
    if peq_trait.is_local() || peq_trait.krate != core_crate || tcx.parent(def_id) != peq_trait {
        return Ok(None);
    }
    let (Some(self_raw), Some(rhs_raw)) =
        (fn_args.first().and_then(|a| a.as_type()), fn_args.get(1).and_then(|a| a.as_type()))
    else {
        return Ok(None);
    };
    let (ty::Ref(_, pointee, Mutability::Not), ty::Ref(_, rhs_pointee, Mutability::Not)) =
        (*self_raw.kind(), *rhs_raw.kind())
    else {
        return Ok(None);
    };
    let ty::Adt(adt, _) = *pointee.kind() else {
        return Ok(None);
    };
    if !adt.did().is_local() {
        return Ok(None);
    }
    let method_name = if is_ne { "ne" } else { "eq" };
    let context = format!("PartialEq::{method_name} on &{pointee:?}");
    if pointee != rhs_pointee {
        return Err(format!("{context} against &{rhs_pointee:?} is unsupported"));
    }
    let (impl_method_did, impl_args) =
        match ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args) {
            Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), args })) => {
                (resolved, args)
            }
            _ => return Err(format!("{context} does not resolve to an item")),
        };
    if impl_method_did.is_local() || impl_method_did.krate != core_crate {
        return Err(format!("{context} does not resolve to sysroot core"));
    }
    let Some(impl_did) = tcx.impl_of_assoc(impl_method_did) else {
        return Err(format!("{context}: resolved method lacks parent impl"));
    };
    if tcx.associated_item(impl_method_did).trait_item_def_id() != Some(def_id)
        || tcx.impl_trait_header(impl_did).trait_ref.skip_binder().def_id != peq_trait
        || tcx.intrinsic(impl_method_did).is_some()
    {
        return Err(format!("{context}: resolved method does not implement PartialEq"));
    }
    codegen_attrs_for_def(tcx, impl_method_did, false)?;
    let inner_args = verify_sysroot_ref_forwarding_shape(
        tcx,
        typing_env,
        impl_method_did,
        impl_args,
        def_id,
        &context,
    )?;
    if inner_args.first().and_then(|a| a.as_type()) != Some(pointee)
        || inner_args.get(1).and_then(|a| a.as_type()) != Some(pointee)
    {
        return Err(format!("{context}: forwarded to unexpected arguments {inner_args:?}"));
    }
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, def_id, inner_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) => resolved,
        _ => return Err(format!("{context}: forwarded call does not resolve to an item")),
    };
    if is_ne && resolved == def_id {
        return default_partial_eq_ne(tcx, typing_env, def_id, inner_args)?
            .map(|eq| Some(RefForwardedPartialEq::Ne(eq)))
            .ok_or_else(|| format!("{context}: provided ne is unsupported"));
    }
    let Some(local) = resolved.as_local() else {
        return Err(format!("{context}: forwarded call is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) || tcx.generics_of(resolved).count() != 0
    {
        return Err(format!("{context}: forwarded call is generic or not a method"));
    }
    if tcx.codegen_fn_attrs(resolved).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!("{context}: forwarded call is #[track_caller]"));
    }
    Ok(Some(RefForwardedPartialEq::Call(local)))
}

/// Recognize `core::cmp::PartialEq::ne` on a crate-local admitted enum,
/// struct, payload enum, or self-recursive type whose `PartialEq` impl does
/// not override `ne`, returning that impl's `eq` item.
///
/// The provided method's body is `!self.eq(other)`, so the call executes the
/// impl's `eq` and negates the result; `Trusted.MirAst.TerminatorKind.callNe`
/// models exactly that. `Instance::try_resolve` "is used to find the precise
/// code that will run for a trait method invocation, if known"; both `ne`
/// (to its provided body) and `eq` (to a crate-local function item) must
/// resolve, and `eq` must satisfy the same restrictions as an intra-crate
/// [`RawTerminator::LocalCall`] callee: no generics and no
/// `#[track_caller]`. A call that resolves to an overriding crate-local `ne`
/// is captured as an ordinary call by [`local_trait_impl_callee`] instead.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L257-L265
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L476
fn default_partial_eq_ne<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<LocalDefId>> {
    if core_def_path(tcx, def_id).as_deref() != Some("core::cmp::PartialEq::ne") {
        return Ok(None);
    }
    let (Some(self_raw), Some(rhs_raw)) =
        (fn_args.first().and_then(|a| a.as_type()), fn_args.get(1).and_then(|a| a.as_type()))
    else {
        return Ok(None);
    };
    let ty::Adt(adt, _) = *self_raw.kind() else {
        return Ok(None);
    };
    if !adt.did().is_local() {
        return Ok(None);
    }
    if self_raw != rhs_raw
        || !matches!(
            ty(tcx, self_raw)?,
            ir::Ty::Enum(_) | ir::Ty::Struct(_) | ir::Ty::AdtEnum(_) | ir::Ty::RecAdt { .. }
        )
    {
        return Err(format!("PartialEq::ne between {self_raw:?} and {rhs_raw:?} is unsupported"));
    }
    // The call must execute the provided `ne` itself, not an override.
    if !matches!(
        ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args),
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) if resolved == def_id
    ) {
        return Err(format!("PartialEq::ne on {self_raw:?} does not resolve to its default body"));
    }
    let eq_did = tcx
        .associated_item_def_ids(tcx.parent(def_id))
        .iter()
        .copied()
        .find(|did| tcx.item_name(*did) == rustc_span::sym::eq)
        .filter(|did| core_def_path(tcx, *did).as_deref() == Some("core::cmp::PartialEq::eq"))
        .ok_or("core::cmp::PartialEq::eq is missing")?;
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, eq_did, fn_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) => resolved,
        _ => return Err(format!("PartialEq::eq on {self_raw:?} does not resolve to an item")),
    };
    let Some(local) = resolved.as_local() else {
        return Err(format!("PartialEq::eq on {self_raw:?} is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn)
        || tcx.generics_of(resolved).count() != 0
    {
        return Err(format!("PartialEq::eq on {self_raw:?} is generic or not a method"));
    }
    if tcx.codegen_fn_attrs(resolved).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!("PartialEq::eq on {self_raw:?} is #[track_caller]"));
    }
    Ok(Some(local))
}

/// Print `def`'s semantic path with path trimming and visible-reexport
/// shortcuts disabled, shared across selection, stubs, census, monomorphization
/// lookup, and [`item_identity`].
// FIXME: Interim band-aid guarding against `def_path_str` path-printing
// truncation and visible-reexport aliasing until capture migrates to
// crate-qualified structural `DefId` identities.
pub(crate) fn canonical_def_path(tcx: TyCtxt<'_>, def: impl Into<DefId>) -> String {
    let def = def.into();
    rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(tcx.def_path_str(def))
    )
}

/// Print `def`'s semantic path with trimming disabled while allowing rustc's
/// visible re-export paths (for example `core::num::NonZero<u8>` for
/// `core::num::nonzero::NonZero<u8>`). Used only as an unambiguous legacy
/// selector alias after fail-closed collision checks pass.
///
/// Upstream `print_def_path` invokes `try_print_visible_def_path(def_id)` when
/// `args.is_empty()`; `try_print_visible_def_path` checks
/// `"if with_no_visible_paths() { return Ok(false); }"` and
/// `try_print_visible_def_path_recur` returns early on
/// `"if def_id.is_local() { return Ok(false); }"` before consulting
/// `visible_parent_map.get(&def_id)`:
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L362-L368
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L535-L553
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2249-L2263
// FIXME: Interim band-aid keeping pinned legacy selectors (such as
// `core::num::NonZero<u8>` in existing proof requests) working while still
// preventing trimming and colliding re-exports, until selectors migrate to
// crate-qualified structural `DefId` identities.
pub(crate) fn untrimmed_visible_def_path(tcx: TyCtxt<'_>, def: impl Into<DefId>) -> String {
    let def = def.into();
    rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str(def))
}

/// Return `Some(first_segment)` when `path` is a relative plain path (not an
/// `<impl ...>` / `<T as Trait>` path, not `::...`, and not `crate::...`) whose
/// leading segment names any loaded external crate in `tcx.crates(())`
/// (including direct and transitive sysroot/dependency crates, whose defining
/// crate names appear verbatim in `canonical_def_path`).
// FIXME: Interim band-aid refusing external-crate-prefixed relative callable
// selectors that could silently bind to a crate-local shadowing item/module
// (such as `mod core` or `unsafe extern "C" { fn core(); }`) until capture
// migrates to crate-qualified structural `DefId` identities.
pub(crate) fn shadowed_external_crate_prefix<'a>(
    tcx: TyCtxt<'_>,
    path: &'a str,
) -> Option<&'a str> {
    if path.starts_with('<') || path.starts_with("::") || path.starts_with("crate::") {
        return None;
    }
    let first = path.split("::").next()?;
    if first.is_empty() || first == "_" {
        return None;
    }
    tcx.crates(()).iter().any(|&cnum| tcx.crate_name(cnum).as_str() == first).then_some(first)
}

/// Return the shadowed external crate name if `local_def` resides under a
/// top-level crate-local module or item whose name equals any loaded external
/// crate in `tcx.crates(())` (including transitive sysroot/dependency crates),
/// skipping namespace-transparent `DefKind::ForeignMod` parents so crate-root
/// `extern` items (`unsafe extern "C" { pub type/fn core; }`) are checked by
/// their own name just as `pretty.rs` prints them:
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2418-L2421
// FIXME: Interim band-aid guarding against crate-local items/modules shadowing
// external crate paths (including inside `<Self as Trait>` impl headers) until
// capture migrates to crate-qualified structural `DefId` identities.
pub(crate) fn local_def_shadowed_external_crate(
    tcx: TyCtxt<'_>,
    local_def: LocalDefId,
) -> Option<String> {
    if local_def == rustc_span::def_id::CRATE_DEF_ID {
        return None;
    }
    let mut cur = local_def;
    let mut top_named = None;
    loop {
        if cur == rustc_span::def_id::CRATE_DEF_ID {
            break;
        }
        if tcx.def_kind(cur) != DefKind::ForeignMod {
            top_named = Some(cur);
        }
        let Some(parent) = tcx.opt_local_parent(cur) else {
            break;
        };
        cur = parent;
    }
    let top = top_named?;
    let name = tcx.opt_item_name(top.to_def_id())?;
    tcx.crates(())
        .iter()
        .any(|&cnum| tcx.crate_name(cnum) == name)
        .then(|| name.as_str().to_owned())
}

fn check_shadowed_def_id<'tcx>(
    tcx: TyCtxt<'tcx>,
    did: DefId,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    let local_did = did.as_local()?;
    if !visited.insert(local_did) {
        return None;
    }
    if let Some(ext) = local_def_shadowed_external_crate(tcx, local_did) {
        return Some((ext, canonical_def_path(tcx, local_did)));
    }
    find_shadowed_impl_header_component_visited(tcx, local_did, visited)
}

struct ShadowedConstHirVisitor<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    typeck: Option<&'tcx ty::TypeckResults<'tcx>>,
    visited: &'a mut HashSet<LocalDefId>,
    visited_bodies: HashSet<rustc_hir::BodyId>,
}

impl<'tcx> intravisit::Visitor<'tcx> for ShadowedConstHirVisitor<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::All;
    type Result = ControlFlow<(String, String)>;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_nested_item(&mut self, id: rustc_hir::ItemId) -> Self::Result {
        let prev_typeck = self.typeck;
        self.typeck = None;
        let item = self.tcx.hir_item(id);
        let res = self.visit_item(item);
        self.typeck = prev_typeck;
        res
    }

    fn visit_nested_trait_item(&mut self, id: rustc_hir::TraitItemId) -> Self::Result {
        let prev_typeck = self.typeck;
        self.typeck = None;
        let item = self.tcx.hir_trait_item(id);
        let res = self.visit_trait_item(item);
        self.typeck = prev_typeck;
        res
    }

    fn visit_nested_impl_item(&mut self, id: rustc_hir::ImplItemId) -> Self::Result {
        let prev_typeck = self.typeck;
        self.typeck = None;
        let item = self.tcx.hir_impl_item(id);
        let res = self.visit_impl_item(item);
        self.typeck = prev_typeck;
        res
    }

    fn visit_nested_foreign_item(&mut self, id: rustc_hir::ForeignItemId) -> Self::Result {
        let prev_typeck = self.typeck;
        self.typeck = None;
        let item = self.tcx.hir_foreign_item(id);
        let res = self.visit_foreign_item(item);
        self.typeck = prev_typeck;
        res
    }

    fn visit_nested_body(&mut self, id: rustc_hir::BodyId) -> Self::Result {
        if !self.visited_bodies.insert(id) {
            return ControlFlow::Continue(());
        }
        let owner = self.tcx.hir_body_owner_def_id(id);
        let typeck_root = self.tcx.typeck_root_def_id_local(owner);
        let prev_typeck = self.typeck;
        self.typeck =
            self.tcx.has_typeck_results(typeck_root).then(|| self.tcx.typeck(typeck_root));
        let body = self.tcx.hir_body(id);
        let res = self.visit_body(body);
        self.typeck = prev_typeck;
        res
    }

    fn visit_path(
        &mut self,
        path: &rustc_hir::Path<'tcx>,
        _id: rustc_hir::HirId,
    ) -> Self::Result {
        if let Some(did) = path.res.opt_def_id()
            && let Some(hit) = check_shadowed_def_id(self.tcx, did, self.visited)
        {
            return ControlFlow::Break(hit);
        }
        intravisit::walk_path(self, path)
    }

    fn visit_expr(&mut self, ex: &'tcx rustc_hir::Expr<'tcx>) -> Self::Result {
        if let Some(typeck) = self.typeck
            && typeck.hir_owner == ex.hir_id.owner
        {
            if let Some(ty) = typeck.expr_ty_opt(ex)
                && let Some(hit) =
                    find_shadowed_local_def_in_arg_visited(self.tcx, ty.into(), self.visited)
            {
                return ControlFlow::Break(hit);
            }
            if let Some(args) = typeck.node_args_opt(ex.hir_id)
                && let Some(hit) =
                    find_shadowed_local_def_in_args_visited(self.tcx, args, self.visited)
            {
                return ControlFlow::Break(hit);
            }
            if let Some(did) = typeck.type_dependent_def_id(ex.hir_id)
                && let Some(hit) = check_shadowed_def_id(self.tcx, did, self.visited)
            {
                return ControlFlow::Break(hit);
            }
        }
        intravisit::walk_expr(self, ex)
    }
}

fn find_shadowed_local_def_in_local_const_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    local_const: LocalDefId,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    if let Some(hit) = find_shadowed_local_def_in_arg_visited(
        tcx,
        tcx.type_of(local_const).instantiate_identity().skip_norm_wip().into(),
        visited,
    ) {
        return Some(hit);
    }
    let has_body = matches!(
        tcx.def_kind(local_const),
        DefKind::AnonConst | DefKind::InlineConst | DefKind::Const { .. } | DefKind::AssocConst { .. }
    ) && tcx.hir_node_by_def_id(local_const).body_id().is_some();
    if !has_body {
        return None;
    }
    let typeck_root = tcx.typeck_root_def_id_local(local_const);
    let typeck = tcx.has_typeck_results(typeck_root).then(|| tcx.typeck(typeck_root));
    let body = tcx.hir_body_owned_by(local_const);
    let mut visited_bodies = HashSet::new();
    visited_bodies.insert(body.id());
    let mut visitor = ShadowedConstHirVisitor { tcx, typeck, visited, visited_bodies };
    if let ControlFlow::Break(hit) = intravisit::Visitor::visit_body(&mut visitor, body) {
        return Some(hit);
    }
    None
}

fn find_shadowed_local_def_in_arg_visited<'tcx>(
    tcx: TyCtxt<'tcx>,
    root_arg: ty::GenericArg<'tcx>,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    // `GenericArg::walk` traverses `ty::ConstKind::Unevaluated` generic args
    // and `ty::ConstKind::Expr` sub-arguments alongside nested types.
    for arg in root_arg.walk() {
        match arg.kind() {
            ty::GenericArgKind::Type(inner) => match *inner.kind() {
                ty::Adt(adt, _) => {
                    if let Some(hit) = check_shadowed_def_id(tcx, adt.did(), visited) {
                        return Some(hit);
                    }
                }
                ty::Foreign(did)
                | ty::FnDef(did, _)
                | ty::Closure(did, _)
                | ty::CoroutineClosure(did, _)
                | ty::Coroutine(did, _)
                | ty::CoroutineWitness(did, _) => {
                    if let Some(hit) = check_shadowed_def_id(tcx, did, visited) {
                        return Some(hit);
                    }
                }
                ty::Alias(alias) => {
                    if let Some(hit) = check_shadowed_def_id(tcx, alias.kind.def_id(), visited) {
                        return Some(hit);
                    }
                }
                ty::Dynamic(preds, _) => {
                    if let Some(principal) = preds.principal_def_id()
                        && let Some(hit) = check_shadowed_def_id(tcx, principal, visited)
                    {
                        return Some(hit);
                    }
                    for auto_did in preds.auto_traits() {
                        if let Some(hit) = check_shadowed_def_id(tcx, auto_did, visited) {
                            return Some(hit);
                        }
                    }
                    for pred in preds.iter() {
                        if let ty::ExistentialPredicate::Projection(proj) = pred.skip_binder()
                            && let Some(hit) = check_shadowed_def_id(tcx, proj.def_id, visited)
                        {
                            return Some(hit);
                        }
                    }
                }
                _ => {}
            },
            ty::GenericArgKind::Const(ct) => match ct.kind() {
                ty::ConstKind::Unevaluated(uv) => {
                    if let Some(hit) = check_shadowed_def_id(tcx, uv.def, visited) {
                        return Some(hit);
                    }
                    if let Some(local_const) = uv.def.as_local()
                        && let Some(hit) =
                            find_shadowed_local_def_in_local_const_body(tcx, local_const, visited)
                    {
                        return Some(hit);
                    }
                }
                ty::ConstKind::Value(val) => {
                    if let Some(hit) =
                        find_shadowed_local_def_in_arg_visited(tcx, val.ty.into(), visited)
                    {
                        return Some(hit);
                    }
                }
                _ => {}
            },
            ty::GenericArgKind::Lifetime(_) => {}
        }
    }
    None
}

fn find_shadowed_local_def_in_args_visited<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    for arg in args.iter() {
        if let Some(hit) = find_shadowed_local_def_in_arg_visited(tcx, arg, visited) {
            return Some(hit);
        }
    }
    None
}

/// Walk `args` (such as a monomorphized `ty::Instance`'s generic arguments) and
/// return `(external_crate, local_def_path)` if any type or const argument
/// references a crate-local definition under a top-level module shadowing an
/// external crate (including nested items inside shadowed impls and anonymous
/// const expressions).
// FIXME: Interim band-aid guarding instantiated generic/trait arguments against
// emitting spoofed external-crate `Body.identity` paths until capture migrates
// to crate-qualified structural `DefId` identities.
pub(crate) fn find_shadowed_local_def_in_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
) -> Option<(String, String)> {
    let mut visited = HashSet::new();
    find_shadowed_local_def_in_args_visited(tcx, args, &mut visited)
}

fn find_shadowed_impl_header_component_visited<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    visited: &mut HashSet<LocalDefId>,
) -> Option<(String, String)> {
    let mut cur = Some(def);
    while let Some(anc) = cur {
        if let DefKind::Impl { of_trait } = tcx.def_kind(anc)
            && visited.insert(anc)
        {
            if let Some(hit) = find_shadowed_local_def_in_arg_visited(
                tcx,
                tcx.type_of(anc).instantiate_identity().skip_norm_wip().into(),
                visited,
            ) {
                return Some(hit);
            }
            if of_trait {
                let trait_ref =
                    tcx.impl_trait_header(anc).trait_ref.instantiate_identity().skip_norm_wip();
                if let Some(hit) = check_shadowed_def_id(tcx, trait_ref.def_id, visited) {
                    return Some(hit);
                }
                if let Some(hit) =
                    find_shadowed_local_def_in_args_visited(tcx, trait_ref.args, visited)
                {
                    return Some(hit);
                }
            }
        }
        cur = tcx.opt_local_parent(anc);
    }
    None
}

/// If `def` is a local `impl` block—or any item nested inside one at any
/// depth—whose `Self` type, implemented trait, or trait generic/const arguments
/// reference a local definition inside a top-level module shadowing an external
/// crate (for example local `mod core` or `mod std`), return
/// `(external_crate, local_def_path)`.
// FIXME: Interim band-aid catching `<Self as Trait>` impl-header shadowing of
// external crates (even when no real local impl counterpart exists or when
// items are nested inside impl methods) until capture migrates to
// crate-qualified structural `DefId` identities.
pub(crate) fn find_shadowed_impl_header_component(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
) -> Option<(String, String)> {
    let mut visited = HashSet::new();
    find_shadowed_impl_header_component_visited(tcx, def, &mut visited)
}

/// Namespace prefix distinguishing trait declarations, impl methods, and free
/// functions in alpha-normalized collision keys so a trait method declaration
/// (`Tr::f`) never collides with a blanket impl (`impl<T> Tr for T`).
pub(crate) fn alpha_callable_owner_tag(tcx: TyCtxt<'_>, def: LocalDefId) -> &'static str {
    match tcx.def_kind(def) {
        DefKind::AssocFn => match tcx.opt_local_parent(def).map(|p| tcx.def_kind(p)) {
            Some(DefKind::Trait) => "trait_decl",
            Some(DefKind::Impl { .. }) => "impl_fn",
            _ => "assoc_fn",
        },
        _ => "free_fn",
    }
}

fn collect_param_appearance_order<'tcx>(
    ty: ty::Ty<'tcx>,
    ty_order: &mut BTreeMap<u32, u32>,
    const_order: &mut BTreeMap<u32, u32>,
) {
    for arg in ty.walk() {
        match arg.kind() {
            ty::GenericArgKind::Type(inner) => {
                if let ty::Param(p) = *inner.kind() {
                    let next = ty_order.len() as u32;
                    ty_order.entry(p.index).or_insert(next);
                }
            }
            ty::GenericArgKind::Const(ct) => {
                if let ty::ConstKind::Param(p) = ct.kind() {
                    let next = const_order.len() as u32;
                    const_order.entry(p.index).or_insert(next);
                }
            }
            ty::GenericArgKind::Lifetime(_) => {}
        }
    }
}

/// Print `def`'s owner-namespaced canonical and untrimmed-visible paths with
/// generic type and const parameters normalized by first left-to-right
/// appearance order and all lifetime parameters erased to `'_`, so
/// alpha-renamed or parameter-reordered local impls (`impl<T>` vs `impl<U>`,
/// `impl<B, A>` vs `impl<A, B>`, `impl<'a>` vs `impl<'b>` vs `impl<'_>`) map
/// to the same collision key without colliding trait declarations with blanket
/// impls.
///
/// Relies on pinned `rustc_middle` pretty-printing: `ty::Param` dispatches to
/// `param_ty.print(self)` (`write!(p, "{}", self.name)?`),
/// `ty::ConstKind::Param(ParamConst { name, .. })` runs
/// `write!(self, "{name}")?`, and `ty::ReErased => {}` falls through to
/// `write!(self, "'_")?;`:
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L787
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L1600
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2657-L2666
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L3381-L3386
// FIXME: Interim band-aid guarding against alpha-renamed and
// parameter-reordered generic/lifetime canonical path collisions until capture
// migrates to crate-qualified structural `DefId` identities.
fn collect_impl_header_param_order(
    tcx: TyCtxt<'_>,
    impl_def: LocalDefId,
    of_trait: bool,
    ty_order: &mut BTreeMap<u32, u32>,
    const_order: &mut BTreeMap<u32, u32>,
) {
    collect_param_appearance_order(
        tcx.type_of(impl_def).instantiate_identity().skip_norm_wip(),
        ty_order,
        const_order,
    );
    if of_trait {
        let trait_ref =
            tcx.impl_trait_header(impl_def).trait_ref.instantiate_identity().skip_norm_wip();
        for arg in trait_ref.args.iter() {
            match arg.kind() {
                ty::GenericArgKind::Type(arg_ty) => {
                    collect_param_appearance_order(arg_ty, ty_order, const_order);
                }
                ty::GenericArgKind::Const(ct) => {
                    if let ty::ConstKind::Param(p) = ct.kind() {
                        let next = const_order.len() as u32;
                        const_order.entry(p.index).or_insert(next);
                    }
                }
                ty::GenericArgKind::Lifetime(_) => {}
            }
        }
    }
}

fn alpha_args_for_def<'tcx>(
    tcx: TyCtxt<'tcx>,
    def_id: DefId,
    ty_order: &mut BTreeMap<u32, u32>,
    const_order: &mut BTreeMap<u32, u32>,
) -> ty::GenericArgsRef<'tcx> {
    ty::GenericArgs::for_item(tcx, def_id, |param, _| match param.kind {
        ty::GenericParamDefKind::Lifetime => tcx.lifetimes.re_erased.into(),
        ty::GenericParamDefKind::Type { .. } => {
            let next = ty_order.len() as u32;
            let ord = *ty_order.entry(param.index).or_insert(next);
            let name = rustc_span::Symbol::intern(&format!("__anneal_T{ord}"));
            ty::Ty::new_param(tcx, param.index, name).into()
        }
        ty::GenericParamDefKind::Const { .. } => {
            let next = const_order.len() as u32;
            let ord = *const_order.entry(param.index).or_insert(next);
            let name = rustc_span::Symbol::intern(&format!("__anneal_C{ord}"));
            ty::Const::new_param(tcx, ty::ParamConst::new(param.index, name)).into()
        }
    })
}

pub(crate) fn alpha_normalized_def_paths(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
) -> (String, String) {
    let def_id = def.to_def_id();
    let tag = alpha_callable_owner_tag(tcx, def);
    let mut ty_order: BTreeMap<u32, u32> = BTreeMap::new();
    let mut const_order: BTreeMap<u32, u32> = BTreeMap::new();
    if tcx.def_kind(def) == DefKind::AssocFn
        && let Some(parent) = tcx.opt_local_parent(def)
        && let DefKind::Impl { of_trait } = tcx.def_kind(parent)
    {
        collect_impl_header_param_order(tcx, parent, of_trait, &mut ty_order, &mut const_order);
        let args = alpha_args_for_def(tcx, def_id, &mut ty_order, &mut const_order);
        let canon = format!("{tag}::{}", canonical_def_path_with_args(tcx, def_id, args));
        let visible = format!(
            "{tag}::{}",
            rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str_with_args(
                def_id, args
            ))
        );
        return (canon, visible);
    }
    // Nested callables inside an `impl` method (e.g. `fn inner()` inside
    // `impl<T> Trait for Boxed<T>`) do not inherit the enclosing `impl`'s
    // generics in `tcx.generics_of(def)`, so normalize the nearest enclosing
    // `Impl` ancestor's parameters directly and append the nested suffix.
    let mut suffix: Vec<String> = Vec::new();
    let mut cur = Some(def);
    let mut enclosing_impl = None;
    while let Some(anc) = cur {
        if let DefKind::Impl { of_trait } = tcx.def_kind(anc) {
            enclosing_impl = Some((anc, of_trait));
            break;
        }
        let seg = tcx
            .opt_item_name(anc.to_def_id())
            .map(|sym| sym.as_str().to_owned())
            .unwrap_or_else(|| format!("_{}", anc.local_def_index.as_u32()));
        suffix.push(seg);
        cur = tcx.opt_local_parent(anc);
    }
    if let Some((impl_def, of_trait)) = enclosing_impl {
        suffix.reverse();
        collect_impl_header_param_order(tcx, impl_def, of_trait, &mut ty_order, &mut const_order);
        let impl_args =
            alpha_args_for_def(tcx, impl_def.to_def_id(), &mut ty_order, &mut const_order);
        let impl_canon = canonical_def_path_with_args(tcx, impl_def.to_def_id(), impl_args);
        let impl_visible = rustc_middle::ty::print::with_no_trimmed_paths!(
            tcx.def_path_str_with_args(impl_def.to_def_id(), impl_args)
        );
        let tail = suffix.join("::");
        return (format!("{tag}::{impl_canon}::{tail}"), format!("{tag}::{impl_visible}::{tail}"));
    }
    let args = alpha_args_for_def(tcx, def_id, &mut ty_order, &mut const_order);
    let canon = format!("{tag}::{}", canonical_def_path_with_args(tcx, def_id, args));
    let visible = format!(
        "{tag}::{}",
        rustc_middle::ty::print::with_no_trimmed_paths!(tcx.def_path_str_with_args(def_id, args))
    );
    (canon, visible)
}

/// Recognize `PartialOrd`'s provided `lt`, `le`, `gt`, or `ge` on a
/// crate-local admitted enum, struct, payload enum, or self-recursive type
/// `A` (`Self = Rhs = A`) whose `PartialOrd` impl does not override the
/// method, returning that impl's `partial_cmp` item and the method's
/// `(greater, or_equal)` ([`ir::CallVia::PartialOrd`]).
///
/// The provided bodies are
/// `self.partial_cmp(other).is_some_and(Ordering::is_*)`, so the call
/// executes the impl's `partial_cmp` and maps its result to a `bool`, which
/// `Trusted.MirAst.CallVia.partialOrd` models. As for
/// [`default_partial_eq_ne`], both the provided method (to its own body) and
/// `partial_cmp` (to a crate-local function item) must resolve, and
/// `partial_cmp` must satisfy the restrictions on an intra-crate
/// [`RawTerminator::LocalCall`] callee: no generics and no `#[track_caller]`.
/// A call that resolves to an overriding crate-local method is captured as an
/// ordinary call by [`local_trait_impl_callee`] instead.
/// [`verify_provided_partial_ord_mir`] checks the provided body.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L1410-L1466
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L476
fn default_partial_ord<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def_id: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
) -> Result<Option<(LocalDefId, bool, bool)>> {
    let (greater, or_equal, cmp_op) = match core_def_path(tcx, def_id).as_deref() {
        Some("core::cmp::PartialOrd::lt") => (false, false, mir::BinOp::Lt),
        Some("core::cmp::PartialOrd::le") => (false, true, mir::BinOp::Le),
        Some("core::cmp::PartialOrd::gt") => (true, false, mir::BinOp::Gt),
        Some("core::cmp::PartialOrd::ge") => (true, true, mir::BinOp::Ge),
        _ => return Ok(None),
    };
    let (Some(self_raw), Some(rhs_raw)) =
        (fn_args.first().and_then(|a| a.as_type()), fn_args.get(1).and_then(|a| a.as_type()))
    else {
        return Ok(None);
    };
    let ty::Adt(adt, _) = *self_raw.kind() else {
        return Ok(None);
    };
    if !adt.did().is_local() {
        return Ok(None);
    }
    let context = format!("PartialOrd comparison on {self_raw:?}");
    if self_raw != rhs_raw
        || !matches!(
            ty(tcx, self_raw)?,
            ir::Ty::Enum(_) | ir::Ty::Struct(_) | ir::Ty::AdtEnum(_) | ir::Ty::RecAdt { .. }
        )
    {
        return Err(format!("PartialOrd between {self_raw:?} and {rhs_raw:?} is unsupported"));
    }
    // The call must execute the provided method itself, not an override.
    if !matches!(
        ty::Instance::try_resolve(tcx, typing_env, def_id, fn_args),
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) if resolved == def_id
    ) {
        return Err(format!("{context} does not resolve to its default body"));
    }
    let cmp_did = tcx
        .associated_item_def_ids(tcx.parent(def_id))
        .iter()
        .copied()
        .find(|did| tcx.item_name(*did) == rustc_span::sym::partial_cmp)
        .filter(|did| {
            core_def_path(tcx, *did).as_deref() == Some("core::cmp::PartialOrd::partial_cmp")
        })
        .ok_or("core::cmp::PartialOrd::partial_cmp is missing")?;
    verify_provided_partial_ord_mir(tcx, typing_env, def_id, fn_args, cmp_did, cmp_op, &context)?;
    let resolved = match ty::Instance::try_resolve(tcx, typing_env, cmp_did, fn_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), .. })) => resolved,
        _ => return Err(format!("{context}: partial_cmp does not resolve to an item")),
    };
    let Some(local) = resolved.as_local() else {
        return Err(format!("{context}: partial_cmp is not a crate-local function"));
    };
    if !matches!(tcx.def_kind(resolved), DefKind::AssocFn) || tcx.generics_of(resolved).count() != 0
    {
        return Err(format!("{context}: partial_cmp is generic or not a method"));
    }
    if tcx.codegen_fn_attrs(resolved).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!("{context}: partial_cmp is #[track_caller]"));
    }
    Ok(Some((local, greater, or_equal)))
}

/// Verify that sysroot `core`'s `instance_mir` of `PartialOrd`'s provided
/// `method_did` (one of `lt`, `le`, `gt`, `ge`) is
/// `self.partial_cmp(other).is_some_and(Ordering::is_*)` with
/// `Option::is_some_and` and `Ordering::is_*` inlined, as the pinned `core`
/// ships it (`library/core/src/cmp.rs:481-540,1410-1466`,
/// `library/core/src/option.rs:658-663`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
///
/// ```text
/// bb0: r = <Self as PartialOrd<Rhs>>::partial_cmp(_1, _2) -> bb1
/// bb1: d = discriminant(r); switchInt(d) -> [0: none, 1: some, otherwise: bb3]
/// none: _0 = const false; goto -> ret
/// some: x = ((r as Some).0); y = discriminant(x); _0 = cmp_op(y, const 0_i8);
///       goto -> ret
/// bb3: unreachable
/// ret: return
/// ```
///
/// `partial_cmp` must be `cmp_did` with the generic arguments `fn_args`.
fn verify_provided_partial_ord_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    method_did: DefId,
    fn_args: ty::GenericArgsRef<'tcx>,
    cmp_did: DefId,
    cmp_op: mir::BinOp,
    context: &str,
) -> Result<()> {
    let body = tcx.instance_mir(ty::InstanceKind::Item(method_did));
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.basic_blocks.len() != 6
    {
        return Err(format!("{context}: unexpected provided PartialOrd MIR shape"));
    }
    let shape_err = |what: &str| format!("{context}: provided PartialOrd MIR {what}");
    let block = |bb: mir::BasicBlock| -> Result<&mir::BasicBlockData<'tcx>> {
        let data = &body.basic_blocks[bb];
        if data.is_cleanup {
            return Err(shape_err("has a cleanup block"));
        }
        Ok(data)
    };
    // The statements of a block other than `Nop` and storage markers of
    // temporaries.
    let effects = |data: &'tcx mir::BasicBlockData<'tcx>| -> Vec<&'tcx mir::StatementKind<'tcx>> {
        data.statements
            .iter()
            .map(|stmt| &stmt.kind)
            .filter(|kind| !is_sysroot_pure_noop_stmt(kind))
            .collect()
    };
    let terminator =
        |data: &'tcx mir::BasicBlockData<'tcx>| -> Result<&'tcx mir::TerminatorKind<'tcx>> {
            data.terminator
                .as_ref()
                .map(|t| &t.kind)
                .ok_or_else(|| shape_err("lacks a terminator"))
        };
    let temp = |place: &mir::Place<'_>| -> Option<mir::Local> {
        (place.projection.is_empty() && place.local.as_u32() > 2).then_some(place.local)
    };
    let reads_temp = |op: &mir::Operand<'_>, local: mir::Local| match op {
        mir::Operand::Copy(place) | mir::Operand::Move(place) => temp(place) == Some(local),
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => false,
    };
    let is_const = |op: &mir::Operand<'tcx>, expected: ty::Ty<'tcx>, bits: u128| match op {
        mir::Operand::Constant(c) => match c.const_ {
            mir::Const::Val(value, cty) => {
                cty == expected
                    && value.try_to_scalar_int().is_some_and(|s| s.to_bits_unchecked() == bits)
            }
            _ => false,
        },
        mir::Operand::Copy(_) | mir::Operand::Move(_) | mir::Operand::RuntimeChecks(_) => false,
    };

    // bb0: `r = <Self as PartialOrd<Rhs>>::partial_cmp(_1, _2) -> b1`.
    let entry = block(mir::START_BLOCK)?;
    if !effects(entry).is_empty() {
        return Err(shape_err("computes before calling partial_cmp"));
    }
    let mir::TerminatorKind::Call {
        func,
        args,
        destination,
        target: Some(b1),
        unwind,
        call_source,
        ..
    } = terminator(entry)?
    else {
        return Err(shape_err("does not start with a returning call"));
    };
    check_call_source(*call_source)?;
    if matches!(unwind, mir::UnwindAction::Cleanup(_)) {
        return Err(shape_err("has a cleanup unwind"));
    }
    let Some(r) = temp(destination) else {
        return Err(shape_err("calls partial_cmp into an unexpected place"));
    };
    if args.len() != 2
        || !is_arg_local_operand(&args[0].node, 1)
        || !is_arg_local_operand(&args[1].node, 2)
    {
        return Err(shape_err("calls partial_cmp with unexpected arguments"));
    }
    let mir::Operand::Constant(const_op) = func else {
        return Err(shape_err("calls indirectly"));
    };
    let ty::FnDef(callee, poly_args) = *const_op.const_.ty().kind() else {
        return Err(shape_err("calls a non-FnDef"));
    };
    let call_args = tcx
        .try_normalize_erasing_regions(
            typing_env,
            ty::EarlyBinder::bind(poly_args).instantiate(tcx, fn_args),
        )
        .map_err(|_| shape_err("has partial_cmp arguments that do not normalize"))?;
    if callee != cmp_did || call_args != fn_args {
        return Err(shape_err("calls something other than partial_cmp(self, other)"));
    }

    // b1: `d = discriminant(r); switchInt(d) -> [0: none, 1: some, otherwise]`.
    let switch = block(*b1)?;
    let [mir::StatementKind::Assign(assign)] = effects(switch)[..] else {
        return Err(shape_err("does not read the Option discriminant once"));
    };
    let (d_place, rv) = &**assign;
    let (Some(d), mir::Rvalue::Discriminant(r_place)) = (temp(d_place), rv) else {
        return Err(shape_err("does not read the Option discriminant"));
    };
    if temp(r_place) != Some(r) {
        return Err(shape_err("reads another discriminant"));
    }
    let mir::TerminatorKind::SwitchInt { discr, targets } = terminator(switch)? else {
        return Err(shape_err("does not switch on the Option discriminant"));
    };
    let arms: Vec<(u128, mir::BasicBlock)> = targets.iter().collect();
    let [(0, none_bb), (1, some_bb)] = arms[..] else {
        return Err(shape_err("switches on unexpected values"));
    };
    if !reads_temp(discr, d) {
        return Err(shape_err("switches on another value"));
    }

    // otherwise: `unreachable`.
    let other = block(targets.otherwise())?;
    if !effects(other).is_empty()
        || !matches!(terminator(other)?, mir::TerminatorKind::Unreachable)
    {
        return Err(shape_err("has a reachable otherwise arm"));
    }

    // none: `_0 = const false; goto -> ret`.
    let none = block(none_bb)?;
    let [mir::StatementKind::Assign(assign)] = effects(none)[..] else {
        return Err(shape_err("None arm does not assign once"));
    };
    let (dst, rv) = &**assign;
    let mir::Rvalue::Use(value, _) = rv else {
        return Err(shape_err("None arm does not assign a constant"));
    };
    if dst.local != mir::RETURN_PLACE
        || !dst.projection.is_empty()
        || !is_const(value, tcx.types.bool, 0)
    {
        return Err(shape_err("None arm does not return false"));
    }
    let mir::TerminatorKind::Goto { target: ret_bb } = terminator(none)? else {
        return Err(shape_err("None arm does not continue"));
    };

    // some: `x = ((r as Some).0); y = discriminant(x); _0 = cmp_op(y, 0_i8)`.
    let some = block(some_bb)?;
    let [
        mir::StatementKind::Assign(read_some),
        mir::StatementKind::Assign(read_discr),
        mir::StatementKind::Assign(compare),
    ] = effects(some)[..]
    else {
        return Err(shape_err("Some arm has an unexpected shape"));
    };
    let (x_place, rv) = &**read_some;
    let (Some(x), mir::Rvalue::Use(mir::Operand::Copy(payload) | mir::Operand::Move(payload), _)) =
        (temp(x_place), rv)
    else {
        return Err(shape_err("Some arm does not read the payload"));
    };
    let is_some_payload = payload.local == r
        && matches!(
            payload.projection.as_slice(),
            [mir::ProjectionElem::Downcast(_, variant), mir::ProjectionElem::Field(field, _)]
                if variant.as_u32() == 1 && field.as_u32() == 0
        );
    if !is_some_payload {
        return Err(shape_err("Some arm reads another place"));
    }
    let (y_place, rv) = &**read_discr;
    let (Some(y), mir::Rvalue::Discriminant(x_read)) = (temp(y_place), rv) else {
        return Err(shape_err("Some arm does not read the Ordering discriminant"));
    };
    if temp(x_read) != Some(x) {
        return Err(shape_err("Some arm reads another discriminant"));
    }
    let (dst, rv) = &**compare;
    let mir::Rvalue::BinaryOp(op, operands) = rv else {
        return Err(shape_err("Some arm does not compare"));
    };
    if dst.local != mir::RETURN_PLACE
        || !dst.projection.is_empty()
        || *op != cmp_op
        || !reads_temp(&operands.0, y)
        || !is_const(&operands.1, tcx.types.i8, 0)
    {
        return Err(shape_err("Some arm does not compare the Ordering with zero"));
    }
    if !matches!(terminator(some)?, mir::TerminatorKind::Goto { target } if *target == *ret_bb) {
        return Err(shape_err("Some arm does not join the None arm"));
    }

    // ret: `return`.
    let ret = block(*ret_bb)?;
    if !effects(ret).is_empty() || !matches!(terminator(ret)?, mir::TerminatorKind::Return) {
        return Err(shape_err("does not return"));
    }
    Ok(())
}

/// Bind an item to an owned, versioned source identity for this compiler.
///
/// The pinned compiler calls `def_path_str` a string "suitable for user
/// output"; it is not a stable identifier contract. Anneal's v1 scheme fixes
/// that pinned semantic path printer with trimming and visible reexports
/// disabled. Thus a public alias cannot replace the defining path. In this
/// phase impl paths use their self/trait types rather than file positions.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L115-L124
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2191-L2210
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2266-L2306
///
/// Raw compiler indices cannot identify a contract across source edits. Even a
/// raw DefPath disambiguator has "some artificial ordering dependency", notably
/// for impl blocks, so v1 uses the pinned semantic owner/type path instead.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/definitions.rs#L103-L109
///
/// Identities are crate-relative and tied to this scheme and compiler pin.
/// Item renames and owner changes change the key. Toolchain changes require
/// reviewing the scheme and its specifications; this is an Anneal format, not
/// an assumption that Rust's diagnostic formatter remains stable forever.
///
/// Anonymous-owner components can still depend on source order. Such functions
/// are admitted only through selected scope today, whose reviewed roots already
/// expose selectors such as `outer::{closure#0}::inner`. This v1 key exposes
/// the same selector; persistent identity across anonymous-owner edits needs a
/// reviewed stable anchor or a separate binding protocol. It is not established
/// by prefixing a diagnostic path with a version number.
///
/// `ir::Program::try_new` separately refuses duplicate function identities
/// before publishing a subject, so a printer collision cannot share one
/// contract between distinct functions. `capture.rs` performs the
/// corresponding check for the enum keys that [`enum_id`] derives from this
/// identity.
fn item_identity(tcx: TyCtxt<'_>, def: DefId) -> String {
    format!("rust-path-v1::{}", canonical_def_path(tcx, def))
}

/// Print `def` applied to `args` with path trimming and visible-reexport
/// shortcuts disabled, shared across monomorphized instance identities and
/// instantiation diagnostics.
// FIXME: Interim band-aid guarding against `def_path_str_with_args`
// path-printing truncation and visible-reexport aliasing until capture
// migrates to crate-qualified structural `DefId` identities.
pub(crate) fn canonical_def_path_with_args<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: impl Into<DefId>,
    args: ty::GenericArgsRef<'tcx>,
) -> String {
    let def = def.into();
    rustc_middle::ty::print::with_no_trimmed_paths!(
        rustc_middle::ty::print::with_no_visible_paths!(tcx.def_path_str_with_args(def, args))
    )
}

pub(crate) fn instance_path<'tcx>(tcx: TyCtxt<'tcx>, instance: ty::Instance<'tcx>) -> String {
    canonical_def_path_with_args(tcx, instance.def_id(), instance.args)
}

fn instance_identity<'tcx>(tcx: TyCtxt<'tcx>, instance: ty::Instance<'tcx>) -> String {
    format!("rust-path-v1::{}", instance_path(tcx, instance))
}

/// Collect intra-crate static callable identities from a `ty::FnDef` operand
/// type for Tarjan SCC condensation. External (`!is_local()`) or non-`FnDef`
/// types insert nothing.
///
/// Matches the pinned `rustc` representation:
/// - `TyKind::FnDef(I::FunctionId, I::GenericArgs)` holds "the anonymous type
///   of a function declaration/definition" where "each function has a unique
///   type" paired with its generic arguments:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L156-L168
/// - `Instance::try_resolve` "resolves a `(def_id, args)` pair to an
///   (optional) instance" ("returns `Ok(None)` if we cannot resolve `Instance`
///   to a specific instance"):
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L471-L502
/// - The resolved `Instance` pairs `def: InstanceKind<'tcx>` and
///   `args: GenericArgsRef<'tcx>`, with `Instance::def_id` delegating to
///   `InstanceKind::def_id`:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L33-L36
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L239-L262
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L466-L469
/// - Monomorphized callee identities use `tcx.def_path_str_with_args` with
///   trimming and visible-path shortcuts disabled, matching
///   `instance_path`/`item_identity`:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/print/pretty.rs#L2195-L2209
fn collect_local_callee_identities<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    out: &mut BTreeSet<String>,
) {
    let ty::FnDef(def_id, args) = *raw_ty.kind() else {
        return;
    };
    if !args.has_non_region_param()
        && !args.has_non_region_infer()
        && !args.references_error()
        && let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, typing_env, def_id, args)
    {
        if !inst.def_id().is_local() {
            return;
        }
        let lifetime_only = inst
            .args
            .iter()
            .all(|arg| matches!(arg.kind(), ty::GenericArgKind::Lifetime(_)));
        if lifetime_only {
            // Uninstantiated capture (`body_inner` with `instance: None`)
            // admits local defs whose generics are purely lifetimes under
            // `item_identity` (named `'a`), whereas explicit `--instantiate`
            // captures record `instance_identity` (erased `'_`). Emit the
            // item identity unconditionally and also the instance identity
            // when lifetime args are present so either form matches.
            out.insert(item_identity(tcx, inst.def_id()));
            if !inst.args.is_empty() {
                out.insert(instance_identity(tcx, inst));
            }
        } else {
            out.insert(instance_identity(tcx, inst));
        }
        return;
    }
    if def_id.is_local()
        && args.iter().all(|arg| matches!(arg.kind(), ty::GenericArgKind::Lifetime(_)))
    {
        out.insert(item_identity(tcx, def_id));
    }
}

fn collect_operand_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    op: &mir::Operand<'tcx>,
    out: &mut BTreeSet<String>,
) {
    collect_local_callee_identities(tcx, typing_env, op.ty(body, tcx), out);
}

/// Sharded captures permute `Captured.program.bodies` into canonical
/// callee-first Tarjan-SCC order while keeping `Program.entryDefId = 0`, so
/// sharded crates must identify verified items by `Body.identity`.
///
/// Exhaustive MIR call-site matching follows pinned `rust-lang/rust`
/// (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
/// - `StatementKind::Assign`: "Assign statements roughly correspond to an
///   assignment in Rust proper (`x = ...`)":
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L305-L335
/// - `Rvalue::{Use, Repeat, Cast, BinaryOp, UnaryOp, Aggregate,
///   WrapUnsafeBinder}` cover operand-bearing right-hand sides;
///   reference/discriminant/layout rvalues hold `Place`/`DefId` values rather
///   than `Operand` function items:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1363-L1488
/// - `TerminatorKind::Call { func, args, .. }`: "evaluates the `func` operand
///   and the arguments, and starts execution of the referred to function";
///   `SwitchInt { discr, .. }`, `TailCall { func, args, .. }`,
///   `Assert { cond, .. }`, and `Yield { value, .. }` carry direct operands,
///   while `Drop`, `InlineAsm` (rejected by `extract::terminator`; any
///   `InlineAsmOperand::SymFn` symbol is not a direct MIR `Call` edge), and
///   control-flow-only terminators are skipped:
///   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L692-L981
///
/// Callee edges are purely SCC-partitioning and topological-ordering hints;
/// indirect `fn()` calls or unmodeled aggregates cannot alter
/// `ProgramVerified` theorem meaning because every captured body is verified.
fn collect_block_callees<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    block: &mir::BasicBlockData<'tcx>,
    out: &mut BTreeSet<String>,
) {
    for stmt in &block.statements {
        if let mir::StatementKind::Assign(assign) = &stmt.kind {
            match &assign.1 {
                mir::Rvalue::Use(op, _)
                | mir::Rvalue::Repeat(op, _)
                | mir::Rvalue::UnaryOp(_, op)
                | mir::Rvalue::Cast(_, op, _)
                | mir::Rvalue::WrapUnsafeBinder(op, _) => {
                    collect_operand_callee(tcx, typing_env, body, op, out);
                }
                mir::Rvalue::BinaryOp(_, pair) => {
                    collect_operand_callee(tcx, typing_env, body, &pair.0, out);
                    collect_operand_callee(tcx, typing_env, body, &pair.1, out);
                }
                mir::Rvalue::Aggregate(_, ops) => {
                    for op in ops {
                        collect_operand_callee(tcx, typing_env, body, op, out);
                    }
                }
                mir::Rvalue::Ref(..)
                | mir::Rvalue::ThreadLocalRef(..)
                | mir::Rvalue::RawPtr(..)
                | mir::Rvalue::Discriminant(..)
                | mir::Rvalue::CopyForDeref(..)
                | mir::Rvalue::Reborrow(..) => {}
            }
        }
    }
    if let Some(term) = &block.terminator {
        match &term.kind {
            mir::TerminatorKind::Call { func, args, .. }
            | mir::TerminatorKind::TailCall { func, args, .. } => {
                collect_operand_callee(tcx, typing_env, body, func, out);
                for arg in args {
                    collect_operand_callee(tcx, typing_env, body, &arg.node, out);
                }
            }
            mir::TerminatorKind::SwitchInt { discr, .. } => {
                collect_operand_callee(tcx, typing_env, body, discr, out);
            }
            mir::TerminatorKind::Assert { cond, .. } => {
                collect_operand_callee(tcx, typing_env, body, cond, out);
            }
            mir::TerminatorKind::Yield { value, .. } => {
                collect_operand_callee(tcx, typing_env, body, value, out);
            }
            mir::TerminatorKind::Goto { .. }
            | mir::TerminatorKind::UnwindResume
            | mir::TerminatorKind::UnwindTerminate(..)
            | mir::TerminatorKind::Return
            | mir::TerminatorKind::Unreachable
            | mir::TerminatorKind::Drop { .. }
            | mir::TerminatorKind::CoroutineDrop
            | mir::TerminatorKind::FalseEdge { .. }
            | mir::TerminatorKind::FalseUnwind { .. }
            | mir::TerminatorKind::InlineAsm { .. } => {}
        }
    }
}

/// Key a crate-local enum for `Trusted.MirAst.EnumTy.id`.
///
/// Lean compares this key when deciding enum type equality, and a reviewed
/// specification may name it as a literal. A `DefIndex` would silently select
/// another type once unrelated items are inserted before the enum. The key is
/// instead the first four bytes, read big-endian, of the SHA-256 digest of
/// `anneal:enum:v1:` followed by the enum's `item_identity`. The key thus
/// follows that identity, including its anonymous-owner caveat: renaming or
/// moving the enum changes the key, while inserting or reordering unrelated
/// items does not.
///
/// Truncation to the `u32` width of `ir::EnumTy`'s key can collide, and
/// distinct definitions can print the same path (for example, same-named enums
/// in sibling blocks of one function or repeated anonymous `const _` blocks).
/// `capture.rs` therefore refuses any admitted or captured enum key that two
/// local enum definitions in the crate share, while ignoring collisions among
/// unreferenced enums outside the captured scope.
pub fn enum_id(tcx: TyCtxt<'_>, def: DefId) -> u32 {
    let digest = Sha256::digest(format!("anneal:enum:v1:{}", item_identity(tcx, def)));
    u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]])
}

/// Key a crate-local struct for `Trusted.MirAst.StructLayout.id`, exactly as
/// [`enum_id`] keys enums but with the `anneal:struct:v1:` prefix. The same
/// caveats apply, and `capture.rs` likewise refuses any admitted or captured
/// struct key that two local struct definitions share.
pub fn struct_id(tcx: TyCtxt<'_>, def: DefId) -> u32 {
    let digest = Sha256::digest(format!("anneal:struct:v1:{}", item_identity(tcx, def)));
    u32::from_be_bytes([digest[0], digest[1], digest[2], digest[3]])
}

/// The only codegen flags admitted: hints that change neither the captured
/// body nor its entry contract.
///
/// `#[cold]` "suggests that the attributed function is unlikely to be called
/// which may help the compiler produce better code."
/// https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/attributes/codegen.md?plain=1#L91-L92
///
/// `#[track_caller]` "allows code within `f` to get a hint of the `Location`
/// of the "topmost" tracked call", which `core` observes through "the
/// `core::intrinsics::caller_location` intrinsic". `rustc` passes the
/// location "by appending an implicit parameter to the function ABI", outside
/// the MIR locals. Reading it takes a returning call to `caller_location`
/// (returning `&'static Location<'_>`), which is outside the closed
/// [`ir::CoreCallOp`] table and the audited `core::num` sysroot table, so no
/// captured body can observe it. Passing it on to a `#[track_caller]` callee
/// is refused for intra-crate callees (including the `eq` that the provided
/// `PartialEq::ne` calls) and skipped on `UbChecks == 0` sysroot
/// paths. Otherwise the location only reaches panic payloads (of a failed
/// `Assert` or of the `#[track_caller]` `core` functions in the `CoreCallOp`
/// table), never a captured local.
/// The compiler also sets this flag when a trait method inherits the
/// attribute from its declaration.
/// https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/attributes/codegen.md?plain=1#L763-L779
/// https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/attributes/codegen.md?plain=1#L855-L856
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L355-L358
///
/// Every other flag at the pinned revision is refused; see
/// [`codegen_attrs_for_def`].
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L156-L214
const ADMITTED_CODEGEN_FLAGS: CodegenFnAttrFlags = CodegenFnAttrFlags::COLD;

/// Refuse code-generation attributes whose effect the model does not state.
///
/// `codegen_fn_attrs` combines an item's codegen attributes with the settings
/// that the compiler implies for it. Destructuring every field of
/// `CodegenFnAttrs` makes a compiler upgrade that adds a field fail to compile
/// here until the field is classified. Only settings that cannot change what
/// a call executes or what the body may assume are admitted: inlining hints,
/// `#[optimize]` goals, and [`ADMITTED_CODEGEN_FLAGS`] (plus `TRACK_CALLER`
/// when `allow_track_caller` holds). Everything else is a refusal, including
/// attributes that are rare or impossible on an admitted function, so an
/// unclassified case cannot pass silently.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L60-L112
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L551-L577
pub(crate) fn codegen_attrs(tcx: TyCtxt<'_>, def: LocalDefId) -> Result<()> {
    codegen_attrs_for_def(tcx, def.to_def_id(), true)
}

fn codegen_attrs_for_def(tcx: TyCtxt<'_>, def: DefId, allow_track_caller: bool) -> Result<()> {
    codegen_attrs_for_def_with_options(tcx, def, allow_track_caller, false, false)
}

fn codegen_attrs_for_def_with_options(
    tcx: TyCtxt<'_>,
    def: DefId,
    allow_track_caller: bool,
    is_stub: bool,
    allow_foreign_export_symbol: bool,
) -> Result<()> {
    let CodegenFnAttrs {
        flags,
        inline,
        optimize,
        symbol_name,
        foreign_item_symbol_aliases,
        link_ordinal,
        target_features,
        safe_target_features,
        linkage,
        import_linkage,
        link_section,
        sanitizers,
        instruction_set,
        alignment,
        patchable_function_entry,
        objc_class,
        objc_selector,
    } = tcx.codegen_fn_attrs(def);
    // Refuse `#[target_feature]` functions unless the caller is explicitly
    // extracting an external stub (`is_stub = true`).
    // `target_features` records "The `#[target_feature(enable = "...")]`
    // attribute and the enabled features", and `safe_target_features` records
    // "Whether the function was declared safe, but has target features". A safe
    // function with target features has `HeaderSafety::SafeTargetFeatures`; the
    // type system "treats this function as an unsafe function", and
    // `FnHeader::safety` maps it to `Safety::Unsafe`. The signature safety read
    // in [`body`] would therefore report `Unsafe`, capture would emit
    // `isUnsafe := true`, and verification would assume `specs.safety` without
    // modeling the hardware-feature entry obligation.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L82-L87
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L4668-L4673
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L4708-L4713
    if !is_stub && (!target_features.is_empty() || *safe_target_features) {
        return Err("target-feature entry obligations are unsupported".into());
    }
    // `linkage` holds "The `#[linkage = "..."]` attribute on Rust-defined
    // items", whose values are LLVM linkage types. The LLVM that the pinned
    // compiler builds against (its `src/llvm-project` submodule) never emits
    // an `available_externally` definition: "From the linker's perspective,
    // an `available_externally` global is equivalent to an external
    // declaration." `linkonce` globals "are merged with other globals of the
    // same name when linkage occurs", so "the body may be overridden with a
    // more definitive definition later", and `weak` "has the same merging
    // semantics". As with the intrinsics refused in [`body`], calls need not
    // execute the captured body. `import_linkage` is the same attribute on a
    // foreign item, which has no body to capture; refuse it too.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L88-L91
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/attrs/data_structures.rs#L282-L298
    // https://github.com/rust-lang/llvm-project/blob/08c84e69a84d95936296dfcab0e38b34100725d5/llvm/docs/LangRef.rst?plain=1#L237-L264
    if let Some(linkage) = linkage.or(*import_linkage) {
        return Err(format!(
            "linkage attribute {linkage:?} is unsupported: calls need not execute the captured body"
        ));
    }
    // Symbol and section attributes impose link-time obligations that neither
    // the captured body nor `isUnsafe`, which [`body`] reads from the
    // signature alone, records. The Reference requires `unsafe` on each:
    // `export_name` because "a symbol with a custom name may collide with
    // another symbol with the same name (or with a well-known symbol),
    // leading to undefined behavior", `no_mangle` (the `NO_MANGLE` flag
    // below) for the same collision, and `link_section` because "it allows
    // users to place data and code into sections of memory not expecting
    // them". `symbol_name` is "The name this function will be
    // imported/exported under"; weak lang items also receive one.
    // `foreign_item_symbol_aliases` additionally exports this function under
    // the symbol of a foreign item that it should "satisfy", binding calls to
    // that item, whose contract the model does not state, to this body.
    // https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/abi.md?plain=1#L114-L115
    // https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/abi.md?plain=1#L145-L146
    // https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/abi.md?plain=1#L172-L173
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L67-L76
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L92-L94
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L518-L523
    if let Some(name) = symbol_name {
        if !(allow_foreign_export_symbol && !is_stub && !tcx.is_foreign_item(def)) {
            return Err(format!(
                "exported symbol name `{name}` is unsupported: symbol obligations are unmodeled"
            ));
        }
        crate::ffi_exports::check_foreign_export_symbol_name(name.as_str())?;
    }
    if let Some(section) = link_section {
        return Err(format!(
            "link section `{section}` is unsupported: section obligations are unmodeled"
        ));
    }
    if !foreign_item_symbol_aliases.is_empty() {
        return Err("foreign-item symbol aliases are unsupported".into());
    }
    // Refuse every flag outside [`ADMITTED_CODEGEN_FLAGS`]. The others carry
    // obligations or behavior the model lacks: `NO_MANGLE` (admitted only on
    // non-unwinding foreign-ABI export definitions, where the link symbol is
    // recorded in `ffi_exports.json` and `symbol_binding` stays an ambient
    // contract clause), `RUSTC_STD_INTERNAL_SYMBOL` (a "weird symbol" with
    // "slightly different linkage, visibility, and reachability rules"), and
    // `EXTERNALLY_IMPLEMENTABLE_ITEM` bind symbols; `NEVER_UNWIND` asserts
    // that the "function will never unwind"; the allocator flags make claims
    // such as "the pointer returned from this function is never null";
    // `NAKED` omits the prologue; `OFFLOAD_KERNEL` adds "an extra ptr arg";
    // and `NO_BUILTINS` (set for every function of a `#![no_builtins]` crate)
    // is unreviewed. The rest apply to statics or foreign items.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L156-L214
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L348-L353
    let mut allowed_flags = if allow_track_caller {
        ADMITTED_CODEGEN_FLAGS.union(CodegenFnAttrFlags::TRACK_CALLER)
    } else {
        ADMITTED_CODEGEN_FLAGS
    };
    // Foreign function declarations (`extern "C" { fn ...; }`) inherently carry
    // `FOREIGN_ITEM | NO_MANGLE` from rustc. Admit those two flags only for
    // explicitly stubbed foreign declarations; non-foreign `#[no_mangle]`
    // definitions are admitted only for foreign-ABI exports.
    if is_stub && tcx.is_foreign_item(def) {
        allowed_flags = allowed_flags
            .union(CodegenFnAttrFlags::FOREIGN_ITEM)
            .union(CodegenFnAttrFlags::NO_MANGLE);
    } else if allow_foreign_export_symbol && !is_stub && !tcx.is_foreign_item(def) {
        if flags.contains(CodegenFnAttrFlags::NO_MANGLE) {
            let name = tcx.item_name(def);
            crate::ffi_exports::check_foreign_export_symbol_name(name.as_str())?;
        }
        allowed_flags = allowed_flags.union(CodegenFnAttrFlags::NO_MANGLE);
    }
    let unmodeled = flags.difference(allowed_flags);
    if !unmodeled.is_empty() {
        return Err(format!(
            "codegen attribute flags {unmodeled:?} are unsupported"
        ));
    }
    // The Reference documents three inlining modes and says: "In every form
    // the attribute is a hint. The compiler may ignore it." Forced inlining
    // (`#[rustc_force_inline]`) is an internal attribute outside those modes,
    // so it stays refused until reviewed. An `#[optimize]` goal (`none`,
    // `speed` or `size`) selects optimization effort, which must preserve the
    // captured MIR's meaning just as the optimization level must. Matching
    // every variant makes a new mode fail to compile here.
    // https://github.com/rust-lang/reference/blob/a286e1ecb8ce193d50056e4bb042eea9b23876ef/src/attributes/codegen.md?plain=1#L65-L73
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/attrs/data_structures.rs#L108-L150
    match inline {
        InlineAttr::None | InlineAttr::Hint | InlineAttr::Always | InlineAttr::Never => {}
        InlineAttr::Force { .. } => {
            return Err("forced inlining is unsupported".into());
        }
    }
    match optimize {
        OptimizeAttr::Default
        | OptimizeAttr::DoNotOptimize
        | OptimizeAttr::Speed
        | OptimizeAttr::Size => {}
    }
    // The remaining settings have no counterpart in the model: `#[sanitize]`
    // overrides, `#[instruction_set]`, function alignment (from
    // `#[rustc_align]` or `-Zmin-function-alignment`, which capture does not
    // pass), the "nops ... around the function entry" that
    // `#[patchable_function_entry]` reserves for patching, the foreign-only
    // `#[link_ordinal]`, and Objective-C class and selector names.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L77-L81
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/middle/codegen_fn_attrs.rs#L95-L111
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L305-L317
    if *sanitizers != SanitizerFnAttrs::default() {
        return Err(format!("sanitizer settings {sanitizers:?} are unsupported"));
    }
    if let Some(set) = instruction_set {
        return Err(format!("instruction set {set:?} is unsupported"));
    }
    if let Some(align) = alignment {
        return Err(format!("function alignment {align:?} is unsupported"));
    }
    if patchable_function_entry.is_some() {
        return Err("patchable function entries are unsupported".into());
    }
    if link_ordinal.is_some() || objc_class.is_some() || objc_selector.is_some() {
        return Err("link ordinals and Objective-C names are unsupported".into());
    }
    Ok(())
}

/// Extract only the signature (`is_external = true`, `blocks = []`) of an
/// explicitly stubbed `Fn`, `AssocFn`, or `ForeignMod` `extern "Rust"`
/// function item.
///
/// Fails closed on intrinsics, non-lifetime generics or predicates, variadic or
/// non-Rust ABIs (admitting only non-variadic `extern "Rust"` stubs by policy),
/// unmodeled codegen attributes (admitting `#[target_feature]`), and any
/// parameter or return type outside the modeled Profile v2 fragment.
pub(crate) fn extract_stub_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    features: crate::capture::FeaturePolicy<'_>,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    if let Some(intrinsic) = tcx.intrinsic(def) {
        return Err(format!(
            "intrinsic `{}` is unsupported: intrinsics cannot be stubbed",
            intrinsic.name
        ));
    }
    if !tcx.sess.opts.unstable_opts.mir_preserve_ub {
        return Err(
            "capture requires -Zmir-preserve-ub so PlaceMention and SwitchInt \
             UB checks survive Runtime(PostCleanup)"
                .into(),
        );
    }
    crate::capture::check_allowed_features(tcx, features)?;
    if tcx.features().ergonomic_clones() {
        return Err(
            "#![feature(ergonomic_clones)] is unsupported during capture: \
             post-capture optimize_use_clone can diverge from captured MIR"
                .into(),
        );
    }
    let mut cur_gen = Some(def.to_def_id());
    while let Some(did) = cur_gen {
        let gens = tcx.generics_of(did);
        for param in &gens.own_params {
            if !matches!(param.kind, ty::GenericParamDefKind::Lifetime) {
                return Err(
                    "generic functions require quantified instantiation obligations".into(),
                );
            }
        }
        if !tcx.predicates_of(did).predicates.is_empty() {
            return Err("functions with generic or lifetime bounds are unsupported".into());
        }
        cur_gen = gens.parent;
    }
    let bound_sig = tcx.fn_sig(def).instantiate_identity();
    let normalized_sig = tcx
        .try_normalize_erasing_regions(TypingEnv::fully_monomorphized(), bound_sig)
        .map_err(|_| "failed to normalize stubbed function signature".to_owned())?;
    // Instantiate late-bound lifetime parameters with `ReErased` before
    // querying `tcx.layout_of` inside `ty(...)`; calling `skip_binder()`
    // directly would leak escaping `ReBound` regions into `check_vec_layout`
    // / `verify_addressable_option_layout` and ICE.
    let signature = tcx.instantiate_bound_regions_with_erased(normalized_sig);
    if signature.has_non_region_param()
        || signature.has_non_region_infer()
        || signature.references_error()
    {
        return Err("stubbed function signature remains generic or erroneous".into());
    }
    if signature.c_variadic() || signature.abi() != ExternAbi::Rust {
        return Err(format!(
            "stubbed function ABI {:?} (c_variadic={}) is unsupported: \
             only non-variadic Rust ABI stubs are currently admitted",
            signature.abi(),
            signature.c_variadic()
        ));
    }
    codegen_attrs_for_def_with_options(tcx, def.to_def_id(), false, true, false)?;
    let ret_ty = ty(tcx, signature.output())?;
    let mut local_tys = Vec::with_capacity(1 + signature.inputs().len());
    local_tys.push(ret_ty);
    for &input in signature.inputs() {
        local_tys.push(ty(tcx, input)?);
    }
    let arg_count = signature.inputs().len();
    let identity = item_identity(tcx, def.to_def_id());
    let extracted = ExtractedBody {
        arg_count,
        is_unsafe: signature.safety().is_unsafe(),
        local_tys,
        blocks: Vec::new(),
        identity,
        is_external: true,
        abi: ir::AbiKind::Rust,
        local_callees: Vec::new(),
        instances: Vec::new(),
        callees: BTreeSet::new(),
        ffi_export: None,
    };
    let _ = extracted.clone().resolve(&BTreeMap::new(), &[])?;
    let mut dyn_info = BodyDynInfo::default();
    collect_dyn_in_ty(tcx, signature.output(), &mut dyn_info.dyn_traits);
    for &input in signature.inputs() {
        collect_dyn_in_ty(tcx, input, &mut dyn_info.dyn_traits);
    }
    Ok((extracted, dyn_info))
}

/// Translate the provider's exact body, evaluating all `required_consts`
/// compile-time obligations before admitting the body.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L265-L271
pub(crate) fn extract_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &mir::Body<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    body_inner(
        tcx,
        def,
        None,
        body,
        TypingEnv::fully_monomorphized(),
        features,
        allow_foreign_exports,
    )
}

/// Translate an explicitly monomorphized body validated by [`crate::mono`].
pub(crate) fn extract_instantiated_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    resolved: &crate::mono::ResolvedMonoBody<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    body_inner(
        tcx,
        resolved.resolved_local,
        Some(resolved.instance),
        &resolved.body,
        resolved.typing_env,
        features,
        allow_foreign_exports,
    )
}

fn body_inner<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    instance: Option<ty::Instance<'tcx>>,
    body: &mir::Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
    features: crate::capture::FeaturePolicy<'_>,
    allow_foreign_exports: bool,
) -> Result<(ExtractedBody<'tcx>, BodyDynInfo<'tcx>)> {
    // Refuse intrinsics before reading the body: calls to an intrinsic need
    // not execute its fallback body. Once `#![feature(intrinsics)]` is
    // enabled, `intrinsic_raw` "Determines whether an item is an intrinsic"
    // from the `#[rustc_intrinsic]` attribute, even when the function has a
    // fallback body. Calls resolve to `ty::InstanceKind::Intrinsic(def_id)`,
    // and `LowerIntrinsics`, which runs before `Runtime(PostCleanup)`,
    // rewrites calls by intrinsic name in this crate and downstream: a call
    // to `unreachable` becomes `TerminatorKind::Unreachable` even when the
    // fallback body is a benign loop. A contract verified for the fallback
    // body therefore need not describe what callers execute.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/context.rs#L2667-L2673
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L1669-L1689
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/instance.rs#L35-L37
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L649-L663
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lower_intrinsics.rs#L17-L25
    if let Some(intrinsic) = tcx.intrinsic(def) {
        return Err(format!(
            "intrinsic `{}` is unsupported: calls need not execute its fallback body",
            intrinsic.name
        ));
    }
    // RUSTC-WORKAROUND(#4365): MIR UB checks survive only under this flag.
    // Defense in depth: `-Zmir-preserve-ub` disables `RemovePlaceMention` and
    // trivial `SwitchInt` read erasure before `Runtime(PostCleanup)`.
    if !tcx.sess.opts.unstable_opts.mir_preserve_ub {
        return Err(
            "capture requires -Zmir-preserve-ub so PlaceMention and SwitchInt \
             UB checks survive Runtime(PostCleanup)"
                .into(),
        );
    }
    // RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls after capture.
    // Defense in depth: re-enforce the closed positive `#![feature(...)]`
    // allowlist and explicitly refuse `#![feature(ergonomic_clones)]` before
    // per-body translation. Post-capture `optimize_use_clone` in
    // `rustc_codegen_ssa` ("Replace `clone` calls that come from `use`
    // statements with direct copies if possible", guarded by
    // `if tcx.features().ergonomic_clones()`) rewrites `CallSource::Use` calls
    // on `&T` (`T: Copy`) to bitwise copies after `Runtime(PostCleanup)`.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L217-L224
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L350-L407
    crate::capture::check_allowed_features(tcx, features)?;
    if tcx.features().ergonomic_clones() {
        return Err(
            "#![feature(ergonomic_clones)] is unsupported during capture: \
             post-capture optimize_use_clone can diverge from captured MIR"
                .into(),
        );
    }
    // The phase determines the meaning and allowed grammar of MIR. The
    // compiler's phase field records progress through "desugaring and
    // optimization". Refuse another phase instead of guessing how to normalize
    // it into the syntax modeled here.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L211-L216
    if body.phase != MirPhase::Runtime(RuntimePhase::PostCleanup) {
        return Err(format!("unexpected MIR phase: {:?}", body.phase));
    }
    // For injected bodies, "Everything that comes before this `MirPhase`
    // should be skipped." The phase alone cannot establish ordinary lowering.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L302-L309
    if body.injection_phase.is_some() {
        return Err("compiler-injected MIR is unsupported".into());
    }
    // An error-tainted body is not compiler approval. Coroutine state and
    // rust-call tuple spreading need entry/continuation rules absent from this
    // IR. `spread_arg` passes "its individual components at the LLVM level";
    // treating that as ordinary flat arguments would change the call contract.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L227-L257
    if body.tainted_by_errors.is_some() || body.coroutine.is_some() || body.spread_arg.is_some() {
        return Err("tainted, coroutine or spread-argument body is unsupported".into());
    }
    eval_required_consts(tcx, typing_env, body)?;
    // Unrequested generic entry points would require quantified instantiation
    // obligations; compiler completion alone does not prove every future
    // instantiation. Explicit concrete instantiations are admitted only after
    // `mono::instantiate_body` resolves and validates concrete args and trait
    // obligations.
    // `Generics` describes "the formal type/lifetime parameters associated
    // with an item or method", optionally starting with `Self`, and `count`
    // is `self.parent_count + self.own_params.len()`. A method therefore also
    // counts its parent's parameters, including a trait's implicit `Self`.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L112-L116
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L153-L156
    let (signature, identity) = match instance {
        None => {
            // Admit uninstantiated bodies whose own and parent generics are
            // all `GenericParamDefKind::Lifetime` (of `Lifetime`, `Type`, and
            // `Const`) and carry no predicates (`predicates_of` returns "the
            // (elaborated) *predicates* of the definition ... that must be
            // proven true at usage sites"). Walking `parent` covers impl and
            // trait parameters, including a trait's implicit `Self` (a
            // `Type` parameter). Lifetime parameters select no runtime value
            // or layout: [`ty`] ignores the region of `ty::Ref`, so every
            // instantiation of such a body captures to the same IR. Bounds
            // (including `'a: 'b`) are refused because they would be
            // unrecorded entry assumptions.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L12-L17
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/generics.rs#L112-L121
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L416-L423
            let mut cur_gen = Some(def.to_def_id());
            while let Some(did) = cur_gen {
                let gens = tcx.generics_of(did);
                for param in &gens.own_params {
                    if !matches!(param.kind, ty::GenericParamDefKind::Lifetime) {
                        return Err(
                            "generic functions require quantified instantiation obligations".into(),
                        );
                    }
                }
                if !tcx.predicates_of(did).predicates.is_empty() {
                    return Err("functions with generic or lifetime bounds are unsupported".into());
                }
                cur_gen = gens.parent;
            }
            // With non-lifetime generics and bounds refused, the identity
            // instantiation is the only one. Normalize projections and
            // instantiate late-bound regions with `ReErased` so signature types
            // forwarded to `ffi_exports::extract_export` never retain
            // unnormalized aliases or escaping `ReBound` regions.
            let bound_sig = tcx.fn_sig(def).instantiate_identity();
            let normalized_sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| "failed to normalize function signature".to_owned())?;
            let sig = tcx.instantiate_bound_regions_with_erased(normalized_sig);
            (sig, item_identity(tcx, def.to_def_id()))
        }
        Some(inst) => {
            let bound_sig = tcx.fn_sig(def).instantiate(tcx, inst.args);
            let normalized_sig = tcx
                .try_normalize_erasing_regions(typing_env, bound_sig)
                .map_err(|_| "failed to normalize instantiated function signature".to_owned())?;
            let sig = tcx.instantiate_bound_regions_with_erased(normalized_sig);
            if sig.has_non_region_param() || sig.has_non_region_infer() || sig.references_error() {
                return Err("instantiated function signature remains generic or erroneous".into());
            }
            (sig, instance_identity(tcx, inst))
        }
    };
    // Admit non-variadic `extern "Rust"`, `extern "C"` (`unwind: false`), and
    // Linux `extern "system"` (`unwind: false`, identical to `extern "C"` on
    // Linux). Keep C-variadic functions, every `unwind: true` ABI, and all
    // other calling conventions refused fail-closed.
    // `abi` returns the ABI "including the unwind flag", `c_variadic` answers
    // "Do the function arguments end with a C-style variadic argument?", and
    // `ExternAbi::Rust` is the native Rust ABI ("that's us!").
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L871-L890
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L929-L935
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/extern_abi.rs#L31-L32
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/abi_map.rs#L108-L117
    if !allow_foreign_exports {
        if signature.abi() != ExternAbi::Rust || signature.c_variadic() {
            return Err("only non-variadic Rust ABI functions are admitted".into());
        }
    } else if signature.c_variadic() {
        return Err("C-variadic functions are unsupported".into());
    }
    let abi = match signature.abi() {
        ExternAbi::Rust => ir::AbiKind::Rust,
        ExternAbi::C { unwind: false } => ir::AbiKind::C { unwind: false },
        ExternAbi::System { unwind: false }
            if tcx.sess.target.os == rustc_target::spec::Os::Linux =>
        {
            ir::AbiKind::System { unwind: false }
        }
        other => {
            return Err(format!(
                "ABI {other:?} is unsupported: only non-variadic Rust and \
                 non-unwinding `extern \"C\"` / `extern \"system\"` (Linux) \
                 functions are admitted"
            ));
        }
    };
    // Codegen attributes can make calls execute another definition or add
    // entry and link-time obligations that the signature does not record.
    // Foreign-ABI export definitions additionally admit `#[no_mangle]` and
    // `#[export_name = ...]` (recorded in `ffi_exports.json`), while refusing
    // `#[track_caller]` (whose implicit caller-location ABI parameter C callers
    // do not supply) and keeping every other codegen attribute refused.
    codegen_attrs_for_def_with_options(tcx, def.to_def_id(), abi.is_rust(), false, !abi.is_rust())?;
    // A cleanup block "lies on an unwind path", and "Unwind blocks must only
    // branch to other unwind blocks." Such blocks need an unwinding
    // interpretation even when their ordinary edges are unreachable, and the
    // scalar fragment has none. Checking every block before translating
    // locals keeps this refusal reachable: holding a value with drop glue
    // across a call that may unwind produces a cleanup block and also a
    // non-scalar local, which local translation would otherwise report first.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L1337-L1341
    if let Some((id, _)) = body
        .basic_blocks
        .iter_enumerated()
        .find(|(_, block)| block.is_cleanup)
    {
        if !abi.is_rust() {
            return Err(format!(
                "cleanup block {id:?} is unsupported: export has a local with drop glue; \
                 `Drop::drop` may unwind, so rustc emits cleanup blocks"
            ));
        }
        return Err(format!("cleanup block {id:?} is unsupported"));
    }
    // Preserve all compiler local indices and block indices, including unused
    // locals and unreachable blocks. The compiler places arguments "Starting
    // at local 1" and block references index its basic-block vector. Filtering
    // or renumbering would change the subject and require a separate proof.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L207-L209
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L235-L251
    // A dead local whose type the model cannot express is kept with type `()`
    // ([`ir::dead_local_ty`]), so it does not refuse the body. For
    // unconditionally diverging panic-formatting tails
    // ([`compute_panic_format_erasure`]), erased blocks keep their indices as
    // empty `Terminator::Unsupported` blocks and formatting-only locals keep
    // their indices retyped to `()` (with remaining live-block storage markers
    // lowered to `Nop`), which is sound because erased blocks fault
    // `.unsupported` if reachable and erased locals have no non-storage use
    // outside them.
    let panic_erasure = compute_panic_format_erasure(tcx, typing_env, body)?;
    check_nested_mut_ref_copies(body, &panic_erasure.erased_blocks)?;
    let mentioned = mentioned_locals(body, &panic_erasure);
    let mut local_tys = body
        .local_decls
        .iter_enumerated()
        .map(|(local, decl)| {
            let idx = local.as_usize();
            if panic_erasure.erased_locals[idx] {
                Ok(ir::Ty::Unit)
            } else {
                ir::dead_local_ty(idx, body.arg_count, mentioned[idx], ty(tcx, decl.ty))
            }
        })
        .collect::<Result<Vec<_>>>()?;
    // Enforce the Profile v2 local type fragment before lowering statements so
    // disallowed local types (e.g. `&&T` or `*const &T`) report the type
    // boundary error rather than secondary statement errors inside the body.
    // The full mixed ref/raw-pointer check (`validate_local_tys`) runs after
    // promoting single-purpose shared `Box<P>` deref temps to `BoxAsRef`.
    // Only non-argument `*const P` locals can be promoted, so if the other
    // locals already mix, the body is refused here, before secondary
    // statement or call errors. Such a local is checked here as the `&P` it
    // may be promoted to, since `&P` admits owned pointees (such as `[S]`
    // for a struct `S`) that `*const P` does not; `ir::Body::try_new`
    // re-checks every local after promotion, so an unpromoted one is still
    // refused. A raw pointer to a `Vec` or `Box` handle is never a promotion
    // candidate (the temporary points at the box's pointee), so it is
    // checked as itself.
    // `FakeForPtrMetadata` temporaries are pre-classified here, exempted from
    // the mixing check, and independently re-validated on the lowered
    // `ir::Body` in `ir::Body::try_new_with_callees`.
    let fake_meta_locals =
        collect_mir_fake_ptr_metadata_locals(body, &local_tys, &panic_erasure.erased_blocks);
    let promotable_view: Vec<ir::Ty> = local_tys
        .iter()
        .enumerate()
        .map(|(i, t)| match t {
            ir::Ty::RawPtr {
                mutability: ir::Mutability::Shared,
                pointee,
            } if i > body.arg_count
                && !matches!(&**pointee, ir::Ty::Vec { .. } | ir::Ty::Box { .. }) =>
            {
                ir::Ty::Ref {
                    mutability: ir::Mutability::Shared,
                    pointee: pointee.clone(),
                }
            }
            _ => t.clone(),
        })
        .collect();
    ir::validate_local_ty_fragment(&promotable_view)?;
    let mut local_callees = Vec::new();
    let mut seen_callees = BTreeSet::new();
    let mut callees = BTreeSet::new();
    // RUSTC-WORKAROUND(#4367): `Box` deref temporaries are promoted after
    // lowering, so only the unpromotable locals are checked here.
    let mut instances = Vec::new();
    let unpromotable_tys: Vec<ir::Ty> = local_tys
        .iter()
        .enumerate()
        .map(|(i, t)| match t {
            ir::Ty::RawPtr {
                mutability: ir::Mutability::Shared,
                ..
            } if i > body.arg_count => ir::Ty::Unit,
            _ => t.clone(),
        })
        .collect();
    ir::validate_local_tys_with_exemptions(&unpromotable_tys, &fake_meta_locals)?;
    let mut blocks = body
        .basic_blocks
        .iter_enumerated()
        .map(|(id, block)| {
            if panic_erasure.erased_blocks[id.as_usize()] {
                return Ok((
                    Vec::new(),
                    RawTerminator::Resolved(ir::Terminator::Unsupported),
                ));
            }
            collect_block_callees(tcx, typing_env, body, block, &mut callees);
            let statements = block
                .statements
                .iter()
                .enumerate()
                .map(|(index, stmt)| {
                    if panic_erasure.is_erased_storage_stmt(&stmt.kind) {
                        return Ok(ir::Statement::Nop);
                    }
                    statement(tcx, typing_env, &body.local_decls, &stmt.kind)
                        .map_err(|error| format!("{id:?} statement {index}: {error}"))
                })
                .collect::<Result<Vec<_>>>()?;
            // The terminator "should generally ONLY be `None` during
            // construction"; a provided body without one is malformed.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L1327-L1335
            let term = block.terminator.as_ref().ok_or("missing terminator")?;
            let terminator = terminator(tcx, typing_env, body, &term.kind, &mut instances)
                .map_err(|error| format!("{id:?} terminator: {error}"))?;
            if let RawTerminator::LocalCall { callee, .. }
            | RawTerminator::LocalCallNe {
                eq_callee: callee, ..
            }
            | RawTerminator::LocalCallVia { callee, .. } = &terminator
                && seen_callees.insert(callee.local_def_index.as_u32())
            {
                local_callees.push(*callee);
                // A `CallNe` or `CallVia` callee is reached through a sysroot
                // method that `collect_block_callees` does not see through,
                // so record its identity here too: sharding orders bodies
                // and computes callee shards from `callees`. Every such
                // callee has no generics, so its identity is
                // `item_identity`, as for a `Body`.
                callees.insert(item_identity(tcx, callee.to_def_id()));
            }
            // `collect_block_callees` sees the call operand of a provided
            // `PartialEq::ne`, which resolves to the non-local `core` item, so
            // it records no edge. Record the crate-local `eq` that `CallNe`
            // runs, so sharding's call graph sees the edge.
            if let RawTerminator::LocalCallNe { eq_callee, .. } = &terminator {
                callees.insert(item_identity(tcx, eq_callee.to_def_id()));
            }
            Ok((statements, terminator))
        })
        .collect::<Result<Vec<_>>>()?;
    promote_box_as_ref(body.arg_count, &mut local_tys, &mut blocks);
    // fn_sig lowers ordinary declarations with "sig.header.safety()";
    // lower_fn_ty preserves it with ".set_safety(safety)". FnSig::safety
    // delegates to the getter documented as "Returns the safety mode."
    // hir::Safety::is_unsafe is "!self.is_safe()", with Unsafe/Safe mapped
    // to false/true by is_safe. Read declaration safety from that signature,
    // not from whether this scalar MIR happens to contain unsafe operations.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/collect.rs#L1066-L1084
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/hir_ty_lowering/mod.rs#L3434-L3458
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L882-L885
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/ty_kind.rs#L925-L927
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L4610-L4621
    //
    // The model uses this bit to decide whether reviewed caller requirements
    // apply. `codegen_attrs_for_def_with_options` above excludes
    // `#[target_feature]` and section attributes on all definitions, and
    // excludes unsafe symbol attributes on Rust-ABI definitions; for opt-in
    // foreign-ABI definitions (`--allow-foreign-exports`), non-reserved
    // `#[no_mangle]`/`#[export_name]` bindings are recorded in
    // `ffi_exports.json` alongside the residual `ambient.symbol_binding`
    // obligation. Pointer-free syntax alone does not authorize treating an
    // unsafe declaration as an unrestricted safe entry point.
    let ffi_export = if !abi.is_rust() {
        Some(crate::ffi_exports::extract_export(
            tcx, def, instance, signature, &identity, abi, typing_env,
        )?)
    } else {
        None
    };
    // A generic callee is recorded under its instance identity
    // (`collect_local_callee_identities`), the identity its captured body
    // gets, so sharding sees the edge.
    for &instance in &instances {
        callees.insert(instance_identity(tcx, instance));
    }
    let extracted = ExtractedBody {
        arg_count: body.arg_count,
        is_unsafe: signature.safety().is_unsafe(),
        local_tys,
        blocks,
        identity,
        is_external: false,
        abi,
        local_callees,
        instances,
        callees,
        ffi_export,
    };
    // Run single-body structural and type validation immediately so an
    // unsupported body reports its diagnostic even before cross-body
    // resolution.
    let mut dummy_indices = BTreeMap::new();
    for callee in &extracted.local_callees {
        dummy_indices.insert(callee.local_def_index.as_u32(), 0);
    }
    let dummy_instance_indices = vec![0; extracted.instances.len()];
    let _ = extracted.clone().resolve(&dummy_indices, &dummy_instance_indices)?;
    let dyn_info = collect_dyn_uses_from_body(
        tcx,
        typing_env,
        body,
        &mentioned,
        &panic_erasure.erased_blocks,
    );
    Ok((extracted, dyn_info))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn use_retag_is_admitted_only_for_retag_noop_types() {
        let u64_ty = ir::Ty::Int(IntTy {
            width: IntWidth::I64,
            signed: false,
        });
        assert!(ir::check_use_retag(&u64_ty, false).is_ok());
        assert!(ir::check_use_retag(&u64_ty, true).is_ok());
        assert!(ir::check_use_retag(&ir::Ty::Bool, true).is_ok());
        assert!(ir::check_use_retag(&ir::Ty::Unit, true).is_ok());
        let ety = ir::EnumTy::try_new(
            1,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            ir::EnumTagRepr::Scalar(IntTy {
                width: IntWidth::I8,
                signed: false,
            }),
            vec![0, 1],
        )
        .unwrap();
        assert!(ir::check_use_retag(&ir::Ty::Enum(ety), true).is_ok());
    }

    #[test]
    fn enum_ty_constructor_enforces_discriminant_and_tag_invariants() {
        let isize_discr = IntTy {
            width: IntWidth::Isize,
            signed: true,
        };
        assert!(ir::EnumTy::try_new(1, isize_discr, ir::EnumTagRepr::ZeroSized, vec![0]).is_ok());
        assert!(ir::EnumTy::try_new(1, isize_discr, ir::EnumTagRepr::ZeroSized, vec![]).is_err());
        assert!(
            ir::EnumTy::try_new(1, isize_discr, ir::EnumTagRepr::ZeroSized, vec![0, 1]).is_err()
        );
        let i8_signed = ir::EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: true,
        });
        let u8_unsigned = ir::EnumTagRepr::Scalar(IntTy {
            width: IntWidth::I8,
            signed: false,
        });
        assert!(
            ir::EnumTy::try_new(2, isize_discr, i8_signed, vec![u128::from(u64::MAX), 0, 1])
                .is_ok()
        );
        assert!(ir::EnumTy::try_new(2, isize_discr, i8_signed, vec![7, 7]).is_err());
        assert!(
            ir::EnumTy::try_new(
                2,
                isize_discr,
                u8_unsigned,
                vec![u128::from(u64::MAX), 0, 1]
            )
            .is_err()
        );
        assert!(
            ir::EnumTy::try_new(
                3,
                IntTy {
                    width: IntWidth::I8,
                    signed: false,
                },
                u8_unsigned,
                vec![256]
            )
            .is_err()
        );
    }

    #[test]
    fn body_and_program_constructors_enforce_static_admission_and_unique_identities() {
        let block = ir::Block {
            statements: vec![],
            terminator: ir::Terminator::Ret,
        };
        assert!(
            ir::Body::try_new(
                0,
                false,
                vec![ir::Ty::Unit],
                vec![],
                "rust-path-v1::empty".into(),
            )
            .is_err()
        );
        assert!(
            ir::Body::try_new(
                1,
                false,
                vec![ir::Ty::Unit],
                vec![block.clone()],
                "rust-path-v1::bad_args".into(),
            )
            .is_err()
        );
        assert!(
            ir::Body::try_new(
                0,
                false,
                vec![ir::Ty::Unit],
                vec![ir::Block {
                    statements: vec![ir::Statement::StorageLive { local: 3 }],
                    terminator: ir::Terminator::Ret,
                }],
                "rust-path-v1::oob_storage".into(),
            )
            .is_err()
        );

        let valid = ir::Body::try_new(
            0,
            false,
            vec![ir::Ty::Unit],
            vec![block],
            "rust-path-v1::entry".into(),
        )
        .unwrap();
        assert!(ir::Program::try_new(ir::Scope::Crate { excluded_traits: BTreeSet::new() }, vec![]).is_err());
        assert!(
            ir::Program::try_new(
                ir::Scope::SelectedUnit {
                    roots: std::collections::BTreeSet::new(),
                    instantiations: std::collections::BTreeSet::new(),
                },
                vec![valid.clone()],
            )
            .is_err()
        );
        let duplicate =
            ir::Program::try_new(ir::Scope::Crate { excluded_traits: BTreeSet::new() }, vec![valid.clone(), valid]).unwrap_err();
        assert!(duplicate.contains("ambiguous captured function identity"));
    }

    #[test]
    fn body_constructor_rejects_storage_dead_return_place_and_invalid_constants() {
        let u8_ty = ir::Ty::Int(IntTy {
            width: IntWidth::I8,
            signed: false,
        });
        let storage_dead_ret = ir::Body::try_new(
            0,
            false,
            vec![u8_ty.clone()],
            vec![ir::Block {
                statements: vec![ir::Statement::StorageDead { local: 0 }],
                terminator: ir::Terminator::Ret,
            }],
            "rust-path-v1::dead_ret".into(),
        )
        .unwrap_err();
        assert!(storage_dead_ret.contains("StorageDead on return place _0"));

        let u8_overflow = ir::Body::try_new(
            0,
            false,
            vec![u8_ty.clone()],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Constant {
                            ty: u8_ty.clone(),
                            lit: ConstLit::Scalar { bits: 300 },
                        },
                        with_retag: false,
                    },
                }],
                terminator: ir::Terminator::Ret,
            }],
            "rust-path-v1::u8_overflow".into(),
        )
        .unwrap_err();
        assert!(u8_overflow.contains("exceeds 8-bit width"));

        let signed_enum = ir::EnumTy::try_new(
            7,
            IntTy {
                width: IntWidth::Isize,
                signed: true,
            },
            ir::EnumTagRepr::Scalar(IntTy {
                width: IntWidth::I8,
                signed: true,
            }),
            vec![u128::from(u64::MAX), 0, 1],
        )
        .unwrap();
        let enum_ty = ir::Ty::Enum(signed_enum);
        let enum_tag_overflow = ir::Body::try_new(
            0,
            false,
            vec![enum_ty.clone()],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Constant {
                            ty: enum_ty.clone(),
                            lit: ConstLit::Scalar { bits: 256 },
                        },
                        with_retag: false,
                    },
                }],
                terminator: ir::Terminator::Ret,
            }],
            "rust-path-v1::enum_overflow".into(),
        )
        .unwrap_err();
        assert!(enum_tag_overflow.contains("exceeds 8-bit tag width"));

        let enum_bad_variant = ir::Body::try_new(
            0,
            false,
            vec![enum_ty.clone()],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Constant {
                            ty: enum_ty.clone(),
                            lit: ConstLit::Scalar { bits: 5 },
                        },
                        with_retag: false,
                    },
                }],
                terminator: ir::Terminator::Ret,
            }],
            "rust-path-v1::enum_bad_variant".into(),
        )
        .unwrap_err();
        assert!(enum_bad_variant.contains("does not match any declared variant"));

        let valid_neg = ir::Body::try_new(
            0,
            false,
            vec![enum_ty.clone()],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Constant {
                            ty: enum_ty,
                            lit: ConstLit::Scalar { bits: 0xff },
                        },
                        with_retag: false,
                    },
                }],
                terminator: ir::Terminator::Ret,
            }],
            "rust-path-v1::enum_neg_tag".into(),
        )
        .unwrap();
        let zst_enum = ir::Ty::Enum(
            ir::EnumTy::try_new(
                8,
                IntTy {
                    width: IntWidth::Isize,
                    signed: true,
                },
                ir::EnumTagRepr::ZeroSized,
                vec![42],
            )
            .unwrap(),
        );
        let valid_zst = ir::Body::try_new(
            0,
            false,
            vec![zst_enum.clone()],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Use {
                        operand: ir::Operand::Constant {
                            ty: zst_enum,
                            lit: ConstLit::ZeroSized,
                        },
                        with_retag: false,
                    },
                }],
                terminator: ir::Terminator::Ret,
            }],
            "rust-path-v1::enum_zst".into(),
        )
        .unwrap();
        let prog = ir::Program::try_new(
            ir::Scope::SelectedUnit {
                roots: std::collections::BTreeSet::from(["enum_neg_tag".into(), "enum_zst".into()]),
                instantiations: std::collections::BTreeSet::new(),
            },
            vec![valid_neg, valid_zst],
        )
        .unwrap();
        let rendered = crate::lean::render(&prog);
        assert!(
            rendered.contains("ConstLit.scalar (BitVec.ofNat 128 255)"),
            "{rendered}"
        );
        assert!(rendered.contains("ConstLit.zeroSized"), "{rendered}");

        let non_enum_discr = ir::Body::try_new(
            1,
            false,
            vec![u8_ty.clone(), u8_ty],
            vec![ir::Block {
                statements: vec![ir::Statement::Assign {
                    local: 0,
                    value: ir::Rvalue::Discriminant {
                        place: ir::Place {
                            local: 1,
                            projection: vec![],
                        },
                    },
                }],
                terminator: ir::Terminator::Ret,
            }],
            "rust-path-v1::non_enum_discr".into(),
        )
        .unwrap_err();
        assert!(non_enum_discr.contains("requires an enum, Ordering, or Option place"));
    }

    #[test]
    fn operator_and_cast_extractors_admit_modeled_variants_and_refuse_others() {
        assert_eq!(un_op(mir::UnOp::Not).unwrap(), ir::UnOp::Not);
        assert_eq!(un_op(mir::UnOp::Neg).unwrap(), ir::UnOp::Neg);
        assert_eq!(un_op(mir::UnOp::PtrMetadata).unwrap(), ir::UnOp::PtrMetadata);

        assert_eq!(
            cast_kind(mir::CastKind::IntToInt).unwrap(),
            ir::CastKind::IntToInt
        );
        assert_eq!(
            cast_kind(mir::CastKind::PtrToPtr).unwrap(),
            ir::CastKind::PtrToPtr
        );
        assert_eq!(
            cast_kind(mir::CastKind::PointerWithExposedProvenance).unwrap(),
            ir::CastKind::IntToPtr
        );
        for refused_cast in [
            mir::CastKind::PointerExposeProvenance,
            mir::CastKind::FloatToInt,
            mir::CastKind::FloatToFloat,
            mir::CastKind::IntToFloat,
            mir::CastKind::FnPtrToPtr,
            mir::CastKind::Transmute,
            mir::CastKind::Subtype,
        ] {
            let err = cast_kind(refused_cast).unwrap_err();
            assert!(err.contains("unsupported cast kind"), "{err}");
        }
        // `CleanupPostBorrowck` rewrites `MutToConstPointer` and
        // `ArrayToPointer` to `PtrToPtr` before `Runtime(PostCleanup)`, so
        // capture refuses every `PointerCoercion` except `Unsize`.
        use rustc_middle::ty::adjustment::PointerCoercion;
        assert_eq!(
            cast_kind(mir::CastKind::PointerCoercion(
                PointerCoercion::Unsize,
                mir::CoercionSource::Implicit,
            ))
            .unwrap(),
            ir::CastKind::Unsize
        );
        for coercion in [
            PointerCoercion::MutToConstPointer,
            PointerCoercion::ArrayToPointer,
            PointerCoercion::UnsafeFnPointer,
        ] {
            let err = cast_kind(mir::CastKind::PointerCoercion(
                coercion,
                mir::CoercionSource::Implicit,
            ))
            .unwrap_err();
            assert!(err.contains("unsupported cast kind"), "{err}");
        }

        assert_eq!(
            unwind_action(mir::UnwindAction::Continue, "call").unwrap(),
            ir::UnwindAction::Continue
        );
        assert_eq!(
            unwind_action(mir::UnwindAction::Unreachable, "call").unwrap(),
            ir::UnwindAction::Unreachable
        );
        for (reason, expected) in [
            (
                mir::UnwindTerminateReason::Abi,
                ir::UnwindAction::Terminate { reason: ir::UnwindTerminateReason::Abi },
            ),
            (
                mir::UnwindTerminateReason::InCleanup,
                ir::UnwindAction::Terminate { reason: ir::UnwindTerminateReason::InCleanup },
            ),
        ] {
            assert_eq!(
                unwind_action(mir::UnwindAction::Terminate(reason), "assert").unwrap(),
                expected
            );
        }
        let err = unwind_action(mir::UnwindAction::Cleanup(mir::START_BLOCK), "assert")
            .unwrap_err();
        assert!(err.contains("cleanup unwinds on assert are unsupported"), "{err}");

        for (mir_op, expected) in [
            (mir::BinOp::AddUnchecked, ir::BinOp::AddUnchecked),
            (mir::BinOp::SubUnchecked, ir::BinOp::SubUnchecked),
            (mir::BinOp::MulUnchecked, ir::BinOp::MulUnchecked),
            (mir::BinOp::Div, ir::BinOp::Div),
            (mir::BinOp::Rem, ir::BinOp::Rem),
            (mir::BinOp::AddWithOverflow, ir::BinOp::AddWithOverflow),
            (mir::BinOp::SubWithOverflow, ir::BinOp::SubWithOverflow),
            (mir::BinOp::MulWithOverflow, ir::BinOp::MulWithOverflow),
            (mir::BinOp::Cmp, ir::BinOp::Cmp),
            (mir::BinOp::Offset, ir::BinOp::Offset),
        ] {
            assert_eq!(bin_op(mir_op).unwrap(), expected);
        }
        // Pin every method-to-kind entry and the operator each kind's pinned
        // body must apply (`Trusted.MirSemantics.sysrootNumBinOp`).
        for (method, kind, op) in [
            ("unchecked_add", ir::SysrootNumKind::UncheckedAdd, mir::BinOp::AddUnchecked),
            ("unchecked_sub", ir::SysrootNumKind::UncheckedSub, mir::BinOp::SubUnchecked),
            ("unchecked_mul", ir::SysrootNumKind::UncheckedMul, mir::BinOp::MulUnchecked),
            ("wrapping_add", ir::SysrootNumKind::WrappingAdd, mir::BinOp::Add),
            ("wrapping_sub", ir::SysrootNumKind::WrappingSub, mir::BinOp::Sub),
            ("wrapping_mul", ir::SysrootNumKind::WrappingMul, mir::BinOp::Mul),
        ] {
            let path = format!("core::num::<impl u16>::{method}");
            let (ity, parsed) = parse_sysroot_num_path(&path).unwrap();
            assert_eq!(parsed, kind, "{method}");
            assert_eq!(ity, IntTy { width: IntWidth::I16, signed: false });
            assert_eq!(sysroot_kind_mir_op(kind), op, "{method}");
        }
        assert!(parse_sysroot_num_path("core::num::<impl u16>::saturating_add").is_none());
        assert!(parse_sysroot_num_path("core::num::<impl f32>::unchecked_add").is_none());
        for refused_bin in [
            mir::BinOp::ShlUnchecked,
            mir::BinOp::ShrUnchecked,
        ] {
            let err = bin_op(refused_bin).unwrap_err();
            assert!(err.contains("unsupported binary operator"), "{err}");
        }
    }

    #[test]
    fn call_source_use_fails_closed_while_other_call_sources_pass_guard() {
        let err = check_call_source(mir::CallSource::Use).unwrap_err();
        assert!(err.contains("CallSource::Use"), "{err}");
        assert!(err.contains("optimize_use_clone"), "{err}");

        for other in [
            mir::CallSource::Normal,
            mir::CallSource::OverloadedOperator,
            mir::CallSource::MatchCmp,
            mir::CallSource::Misc,
        ] {
            assert!(check_call_source(other).is_ok(), "{other:?}");
        }
    }

    #[test]
    fn rodata_global_alloc_reader_enforces_immutability_init_bounds_endian_and_no_provenance() {
        use rustc_abi::{AddressSpace, Align, TargetDataLayout};
        use rustc_middle::mir::interpret::{AllocId, CtfeProvenance, Pointer, Scalar};
        use std::num::NonZero;

        let le_dl = TargetDataLayout::parse_from_llvm_datalayout_string(
            "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
            AddressSpace::ZERO,
        )
        .ok()
        .expect("valid little-endian data layout");
        let be_dl = TargetDataLayout::parse_from_llvm_datalayout_string(
            "E-m:e-p:64:64-i64:64-i128:128-n32:64-S128",
            AddressSpace::ZERO,
        )
        .ok()
        .expect("valid big-endian data layout");

        // 1. Valid immutable `.rodata` scalar at non-zero offset (little-endian).
        let bytes = [
            0xaa, 0xbb, 0x01, 0x00, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08,
        ];
        let ro_alloc: Allocation<CtfeProvenance> =
            Allocation::from_bytes(bytes.as_slice(), Align::EIGHT, Mutability::Not, ());
        assert_eq!(
            read_rodata_scalar_from_alloc(&le_dl, &ro_alloc, Size::from_bytes(3), 64).unwrap(),
            0x0807_0605_0403_0200
        );
        assert_eq!(
            read_rodata_scalar_from_alloc(&le_dl, &ro_alloc, Size::from_bytes(2), 8).unwrap(),
            1
        );

        // 2. Reject big-endian layouts, mutable allocations, and out-of-bounds ranges.
        let be_err =
            read_rodata_scalar_from_alloc(&be_dl, &ro_alloc, Size::ZERO, 8).unwrap_err();
        assert!(be_err.contains("non-little-endian"), "{be_err}");

        let mut_alloc: Allocation<CtfeProvenance> =
            Allocation::from_bytes(bytes.as_slice(), Align::EIGHT, Mutability::Mut, ());
        let mut_err =
            read_rodata_scalar_from_alloc(&le_dl, &mut_alloc, Size::ZERO, 64).unwrap_err();
        assert!(mut_err.contains("mutable global allocations"), "{mut_err}");

        let oob_err =
            read_rodata_scalar_from_alloc(&le_dl, &ro_alloc, Size::from_bytes(8), 64).unwrap_err();
        assert!(oob_err.contains("exceeds allocation size"), "{oob_err}");

        // 3. Reject uninitialized bytes inside range.
        let mut uninit_alloc: Allocation<CtfeProvenance> = Allocation::from_bytes(
            [1u8, 2, 3, 4, 5, 6, 7, 8].as_slice(),
            Align::EIGHT,
            Mutability::Mut,
            (),
        );
        uninit_alloc.write_uninit(
            &le_dl,
            AllocRange {
                start: Size::from_bytes(2),
                size: Size::from_bytes(1),
            },
        );
        uninit_alloc.mutability = Mutability::Not;
        let uninit_err =
            read_rodata_scalar_from_alloc(&le_dl, &uninit_alloc, Size::ZERO, 64).unwrap_err();
        assert!(uninit_err.contains("unreadable global allocation"), "{uninit_err}");

        // 4. Reject pointer provenance inside the read range.
        let mut prov_alloc: Allocation<CtfeProvenance> =
            Allocation::from_bytes([0u8; 8].as_slice(), Align::EIGHT, Mutability::Mut, ());
        let ptr = Pointer::new(
            CtfeProvenance::from(AllocId(NonZero::new(7).unwrap())),
            Size::from_bytes(16),
        );
        prov_alloc
            .write_scalar(
                &le_dl,
                AllocRange {
                    start: Size::ZERO,
                    size: Size::from_bytes(8),
                },
                Scalar::from_pointer(ptr, &le_dl),
            )
            .unwrap();
        prov_alloc.mutability = Mutability::Not;
        let prov_err =
            read_rodata_scalar_from_alloc(&le_dl, &prov_alloc, Size::ZERO, 64).unwrap_err();
        assert!(prov_err.contains("provenance-bearing"), "{prov_err}");
    }
}
