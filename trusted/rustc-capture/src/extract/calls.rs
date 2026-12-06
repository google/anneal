// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet};

use rustc_abi::ExternAbi;
use rustc_ast::Mutability;
use rustc_hir::def::DefKind;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::ctfe;
use crate::ir::{self, IntTy, IntWidth};

use super::drops::{
    check_drop_glue_tree, check_no_manually_drop_ty, lower_validated_drop_terminator,
    unwind_action,
};
use super::generics::{
    LocalCallTarget, canonical_def_path, generic_call_instance, instance_identity, instance_slot,
    is_uninstantiated_callable, item_identity,
};
use super::places::{local, place};
use super::rvalues::{bin_op, decode_scalar_bits, eval_mir_const, operand};
use super::types::{int_ty, ty};
use super::{RawTerminator, Result, codegen_attrs_for_def};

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
pub(super) fn check_call_source(call_source: mir::CallSource) -> Result<()> {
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
pub(crate) fn core_or_alloc_def_path(tcx: TyCtxt<'_>, def: DefId) -> Option<String> {
    if def.is_local() {
        return None;
    }
    if tcx.crate_name(def.krate).as_str() != "alloc" {
        return core_def_path(tcx, def);
    }
    Some(canonical_def_path(tcx, def))
}

pub(crate) fn is_global_allocator(tcx: TyCtxt<'_>, alloc_ty: ty::Ty<'_>) -> bool {
    match *alloc_ty.kind() {
        ty::Adt(adt, args) if args.is_empty() => {
            core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::alloc::Global")
        }
        _ => false,
    }
}

// RUSTC-WORKAROUND(#4367): match the private `Box`/`Unique`/`NonNull` fields
// that the rustc 1.98 `ElaborateBoxDerefs` transmute reaches through.
pub(super) fn is_unique_ptr_ty(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Adt(adt, _) => matches!(
            core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("core::ptr::Unique" | "core::ptr::unique::Unique")
        ),
        _ => false,
    }
}

pub(super) fn is_nonnull_ptr_ty(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Adt(adt, _) => matches!(
            core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("core::ptr::NonNull" | "core::ptr::non_null::NonNull")
        ),
        _ => false,
    }
}

/// The admitted `core::ops::range` structs.
#[derive(Clone, Copy)]
pub(super) enum CoreRange {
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
pub(super) fn core_range(tcx: TyCtxt<'_>, def: DefId) -> Option<CoreRange> {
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
pub(super) fn is_core_option(tcx: TyCtxt<'_>, def: DefId) -> bool {
    !def.is_local()
        && Some(def.krate) == sysroot_core_crate(tcx)
        && tcx.is_lang_item(def, rustc_hir::LangItem::Option)
}

pub(super) fn parse_core_num_impl_method(path: &str) -> Option<(IntTy, &str)> {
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

/// Verify that `rustc`'s computed layout for `raw_ty` is sized and agrees in
/// byte size with `ir_ty`'s modeled Profile v2 layout.
fn verify_v2_layout_matches<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    path: &str,
    raw_ty: ty::Ty<'tcx>,
    ir_ty: &ir::Ty,
    kind: &str,
) -> Result<()> {
    let Some((expected_size, _)) = ir_ty.v2_layout() else {
        return Err(format!("unsupported {path} {kind} {ir_ty:?} lacks v2 layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for {raw_ty:?}: {err}"))?;
    if layout.is_unsized() || layout.size.bytes() as usize != expected_size {
        return Err(format!(
            "{path} {kind} layout (unsized={}, size={}) disagrees with \
             modeled size {expected_size} for {ir_ty:?}",
            layout.is_unsized(),
            layout.size.bytes(),
        ));
    }
    Ok(())
}

/// Translate `raw_ty` as a sized Profile v2 pointee type and verify that its
/// modeled Profile v2 size and alignment agree with `rustc`'s `layout_of`.
fn verify_pointee_v2_layout<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    raw_ty: ty::Ty<'tcx>,
    path: &str,
) -> Result<ir::Ty> {
    let ty_ir = ty(tcx, raw_ty)?;
    if !ty_ir.is_sized() || !ty_ir.is_supported_v2_pointee() {
        return Err(format!("unsupported {path} pointee type {ty_ir:?}"));
    }
    let Some((expected_size, expected_align_log2)) = ty_ir.v2_layout() else {
        return Err(format!("unsupported {path} type {ty_ir:?} lacks v2 layout"));
    };
    let layout = tcx
        .layout_of(typing_env.as_query_input(raw_ty))
        .map_err(|err| format!("failed to compute layout for {raw_ty:?}: {err}"))?;
    if layout.is_unsized()
        || layout.size.bytes() as usize != expected_size
        || layout.align.abi.bytes().trailing_zeros() != expected_align_log2
    {
        return Err(format!(
            "{path} layout (unsized={}, size={}, align_log2={}) disagrees with \
             modeled ({expected_size}, {expected_align_log2}) for {ty_ir:?}",
            layout.is_unsized(),
            layout.size.bytes(),
            layout.align.abi.bytes().trailing_zeros(),
        ));
    }
    Ok(ty_ir)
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
///   `[T; N]` for `Range<usize>` and `RangeFrom<usize>`
///   (`< [T] >::as_ptr` / `as_mut_ptr` and `core::slice::from_raw_parts` /
///   `from_raw_parts_mut` remain refused fail-closed until a pointer aliasing
///   model lands);
/// - `<[T]>::get_unchecked::<I>`
///   (`get_unchecked<I>(&self, index: I) -> &I::Output`), admitted for
///   `I = Range<usize>`, `RangeTo<usize>`, `RangeFrom<usize>` (over integer
///   slices `[Int]`), or `usize` (over sized ref-free elements,
///   `SliceIndex<[T]>` in `library/core/src/slice/index.rs`);
///   `get_unchecked_mut` is not captured;
/// - `<*const T>::{add, cast, is_null, is_aligned, read_unaligned,
///   copy_to_nonoverlapping}`, `<*mut T>::{add, cast, is_null, is_aligned,
///   read_unaligned, write_unaligned, copy_to_nonoverlapping,
///   copy_from_nonoverlapping}`, and
///   `core::ptr::{read_unaligned, write_unaligned, copy_nonoverlapping}` (`add`
///   requires `T: Sized`; `cast::<U>` preserves address and provenance for
///   thin-to-thin and wide-to-thin slice casts to a sized pointee `U`);
/// - `core::num` inherent integer methods `unchecked_sub` (`usize` only),
///   `is_multiple_of` / `next_multiple_of` / `div_ceil` / `next_power_of_two`
///   (unsigned), `checked_{add, mul, sub, shl}`, `saturating_add`,
///   `wrapping_{shl, shr}`, `leading_zeros`, `count_ones`, `trailing_zeros`,
///   `overflowing_{add, sub, mul}`, `{to, from}_{le, be, ne}_bytes`;
/// - `core::cmp::{min, max}` on integers, `core::mem::replace`,
///   `core::mem::size_of` (sized Profile v2 layout types),
///   `core::mem::zeroed` (sized non-heap-handle Profile v2 types; fails closed
///   with `.unsupported` on invalid all-zero values),
///   `core::mem::size_of_val<T: ?Sized>(val: &T)`
///   (sized Profile v2 pointees plus unsized `str` and `[T]` over sized-no-ref
///   or owned-data elements whose layout matches `rustc`),
///   `core::str::<impl str>::as_bytes`,
///   `core::option::Option::<T>::{is_some, is_none, take, unwrap}`, and
///   structural `<[T; N] as core::cmp::PartialEq>::eq`.
///
/// It also maps the `Vec<T, Global>` and `Box<T, Global>` methods matched
/// below, whose contracts are stated in `Trusted.MirSemantics.AllocContracts`.
///
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L101-L138
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L639-L660
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L726-L760
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/mod.rs#L1953-L1992
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/raw.rs#L124-L191
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/slice/index.rs#L237-L616
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/array/mod.rs#L383-L405
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ops/index.rs#L73-L179
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L22-L35
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L48-L50
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L811-L832
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L1207-L1253
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/const_ptr.rs#L1332-L1337
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L22-L24
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L31-L33
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L909-L930
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L1299-L1385
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L1473-L1479
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mut_ptr.rs#L1598-L1603
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mod.rs#L530-L545
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mod.rs#L1812-L1824
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/ptr/mod.rs#L2014-L2023
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/uint_macros.rs#L84-L4085
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/num/int_macros.rs#L76-L3887
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/cmp.rs#L1034-L1078
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/mod.rs#L373-L932
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/str/mod.rs#L498-L501
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/option.rs#L632-L1903
///
/// Disjointness invariant for `--exclude-trait`: every admitted `core_call_op`
/// must remain free of trait dispatch into crate-local excluded impls; adding
/// any new `core`/`alloc` op whose bounds or body can invoke a trait method
/// must be checked against `ExclusionIndex::check_fn_ty` (which also rejects
/// non-local `FnDef`s whose elaborated `predicates_of` mention an excluded
/// trait or supertrait).
pub(super) fn core_call_op<'tcx>(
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
            "is_power_of_two" if !ity.signed => Ok(ir::CoreCallOp::NumIsPowerOfTwo(ity)),
            "overflowing_add" => Ok(ir::CoreCallOp::NumOverflowingAdd(ity)),
            "overflowing_sub" => Ok(ir::CoreCallOp::NumOverflowingSub(ity)),
            "overflowing_mul" => Ok(ir::CoreCallOp::NumOverflowingMul(ity)),
            "unchecked_sub" if ity == usize_int => Ok(ir::CoreCallOp::UsizeUncheckedSub),
            "to_le_bytes" => Ok(ir::CoreCallOp::IntToLeBytes { int_ty: ity }),
            "from_le_bytes" => Ok(ir::CoreCallOp::IntFromLeBytes { int_ty: ity }),
            "to_be_bytes" => Ok(ir::CoreCallOp::IntToBeBytes { int_ty: ity }),
            "from_be_bytes" => Ok(ir::CoreCallOp::IntFromBeBytes { int_ty: ity }),
            "to_ne_bytes" => Ok(ir::CoreCallOp::IntToNeBytes { int_ty: ity }),
            "from_ne_bytes" => Ok(ir::CoreCallOp::IntFromNeBytes { int_ty: ity }),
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
        "core::mem::size_of" | "core::mem::zeroed" => {
            let is_zeroed = path == "core::mem::zeroed";
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            let ty_ir = ty(tcx, arg_ty)?;
            if !ty_ir.is_sized()
                || !ty_ir.is_supported_v2_local()
                || (is_zeroed
                    && (ty_ir.has_heap_handle_v2() || matches!(ty_ir, ir::Ty::OverflowPair(_))))
            {
                return Err(format!("unsupported {path} type {ty_ir:?}"));
            }
            verify_v2_layout_matches(tcx, typing_env, &path, arg_ty, &ty_ir, "type")?;
            Ok(if is_zeroed {
                ir::CoreCallOp::MemZeroed { ty: ty_ir }
            } else {
                ir::CoreCallOp::MemSizeOf { ty: ty_ir }
            })
        }
        "core::mem::size_of_val" => {
            let arg_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing type argument in {path}"))?;
            let pt_ir = ty(tcx, arg_ty)?;
            match (arg_ty.kind(), &pt_ir) {
                (ty::Str, ir::Ty::Str) => {}
                (ty::Slice(elem_raw), ir::Ty::Slice { elem }) => {
                    if !elem.is_sized_no_ref() && !elem.is_owned_data() {
                        return Err(format!(
                            "unsupported {path} slice element type {elem:?}"
                        ));
                    }
                    verify_v2_layout_matches(
                        tcx,
                        typing_env,
                        &path,
                        *elem_raw,
                        elem,
                        "slice element",
                    )?;
                }
                _ => {
                    if !pt_ir.is_sized()
                        || (!pt_ir.is_supported_v2_pointee() && !pt_ir.is_owned_data())
                    {
                        return Err(format!("unsupported {path} pointee type {pt_ir:?}"));
                    }
                    verify_v2_layout_matches(tcx, typing_env, &path, arg_ty, &pt_ir, "pointee")?;
                }
            }
            Ok(ir::CoreCallOp::MemSizeOfVal { pointee: pt_ir })
        }
        "core::str::<impl str>::as_bytes" => Ok(ir::CoreCallOp::StrAsBytes),
        "core::ptr::const_ptr::<impl *const T>::cast" => Ok(ir::CoreCallOp::PtrCast {
            mutability: ir::Mutability::Shared,
        }),
        "core::ptr::mut_ptr::<impl *mut T>::cast" => Ok(ir::CoreCallOp::PtrCast {
            mutability: ir::Mutability::Mut,
        }),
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
        "core::num::nonzero::NonZero::<T>::get" | "core::num::NonZero::<T>::get" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing NonZero element type in {path}"))?;
            match ty(tcx, elem_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::NonZeroGet(ity)),
                other => Err(format!("unsupported NonZero element type {other:?} in {path}")),
            }
        }
        "core::num::nonzero::NonZero::<T>::new" | "core::num::NonZero::<T>::new" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing NonZero element type in {path}"))?;
            match ty(tcx, elem_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::NonZeroNew(ity)),
                other => Err(format!("unsupported NonZero element type {other:?} in {path}")),
            }
        }
        "core::num::nonzero::NonZero::<T>::new_unchecked"
        | "core::num::NonZero::<T>::new_unchecked" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing NonZero element type in {path}"))?;
            match ty(tcx, elem_ty)? {
                ir::Ty::Int(ity) => Ok(ir::CoreCallOp::NonZeroNewUnchecked(ity)),
                other => Err(format!("unsupported NonZero element type {other:?} in {path}")),
            }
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
        "core::ptr::const_ptr::<impl *const T>::is_null"
        | "core::ptr::mut_ptr::<impl *mut T>::is_null" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrIsNull {
                mutability,
                pointee: ty(tcx, pt)?,
            })
        }
        "core::ptr::const_ptr::<impl *const T>::is_aligned"
        | "core::ptr::mut_ptr::<impl *mut T>::is_aligned" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrIsAligned {
                mutability,
                pointee: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::read_unaligned"
        | "core::ptr::const_ptr::<impl *const T>::read_unaligned"
        | "core::ptr::mut_ptr::<impl *mut T>::read_unaligned" => {
            let mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrReadUnaligned {
                mutability,
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::write_unaligned" | "core::ptr::mut_ptr::<impl *mut T>::write_unaligned" => {
            let pt = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing pointee type in {path}"))?;
            Ok(ir::CoreCallOp::PtrWriteUnaligned {
                ty: verify_pointee_v2_layout(tcx, typing_env, pt, &path)?,
            })
        }
        "core::ptr::copy_nonoverlapping"
        | "core::ptr::const_ptr::<impl *const T>::copy_to_nonoverlapping"
        | "core::ptr::mut_ptr::<impl *mut T>::copy_to_nonoverlapping" => {
            let src_mutability = if path.contains("mut_ptr") {
                ir::Mutability::Mut
            } else {
                ir::Mutability::Shared
            };
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopyNonoverlapping {
                src_mutability,
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
            })
        }
        "core::ptr::mut_ptr::<impl *mut T>::copy_from_nonoverlapping" => {
            let elem_ty = fn_args
                .first()
                .and_then(|a| a.as_type())
                .ok_or_else(|| format!("missing element type in {path}"))?;
            Ok(ir::CoreCallOp::PtrCopyFromNonoverlapping {
                elem: verify_pointee_v2_layout(tcx, typing_env, elem_ty, &path)?,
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

/// Map a printed `core::num` method path to its operand type and
/// [`ir::SysrootNumKind`]. The kind alone selects the Lean semantics, so
/// [`verify_sysroot_num_call`] checks the callee's MIR against the operator
/// that [`sysroot_kind_mir_op`] derives from this kind, not against a second
/// entry in this table.
pub(super) fn parse_sysroot_num_path(path: &str) -> Option<(IntTy, ir::SysrootNumKind)> {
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
pub(super) fn sysroot_kind_mir_op(kind: ir::SysrootNumKind) -> mir::BinOp {
    match kind {
        ir::SysrootNumKind::UncheckedAdd => mir::BinOp::AddUnchecked,
        ir::SysrootNumKind::UncheckedSub => mir::BinOp::SubUnchecked,
        ir::SysrootNumKind::UncheckedMul => mir::BinOp::MulUnchecked,
        ir::SysrootNumKind::WrappingAdd => mir::BinOp::Add,
        ir::SysrootNumKind::WrappingSub => mir::BinOp::Sub,
        ir::SysrootNumKind::WrappingMul => mir::BinOp::Mul,
    }
}

pub(super) fn is_sysroot_pure_noop_stmt(stmt: &mir::StatementKind<'_>) -> bool {
    match stmt {
        mir::StatementKind::Nop => true,
        mir::StatementKind::StorageLive(local) | mir::StatementKind::StorageDead(local) => {
            local.as_u32() > 2
        }
        _ => false,
    }
}

pub(super) fn is_arg_local_operand(op: &mir::Operand<'_>, expected_local: u32) -> bool {
    match op {
        mir::Operand::Copy(place) | mir::Operand::Move(place) => {
            place.projection.is_empty() && place.local.as_u32() == expected_local
        }
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => false,
    }
}

pub(super) fn is_binop_assign_on_args(stmt: &mir::StatementKind<'_>, expected_op: mir::BinOp) -> bool {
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

pub(super) fn verify_sysroot_arith_block<'tcx>(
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
pub(super) fn verify_sysroot_num_call<'tcx>(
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
pub(super) fn admit_core_panicking_abort(tcx: TyCtxt<'_>) -> bool {
    tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort
        && !tcx.lang_items().iter().any(|(lang_item, def)| {
            def.is_local() && matches!(lang_item, rustc_hir::LangItem::PanicImpl)
        })
}

/// Extract a direct zero-sized sysroot `core` `FnDef` callee and its generic
/// args from a MIR `Call` `func` operand.
pub(super) fn direct_core_call_callee<'tcx>(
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

pub(super) struct PanicFormatErasure {
    pub(super) erased_blocks: Vec<bool>,
    pub(super) erased_locals: Vec<bool>,
}

impl PanicFormatErasure {
    pub(super) fn is_erased_storage_stmt(&self, kind: &mir::StatementKind<'_>) -> bool {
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
/// solely to a diverging `core::panicking::*` sink) and, when
/// `erased_cleanup_blocks` is `Some(...)` (under `-Cpanic=abort` for Rust-ABI
/// bodies), validated dead `is_cleanup` blocks so their blocks lower to
/// [`ir::Terminator::Unsupported`] and their purely erased-only temporaries
/// lower to `()` in [`super::body_inner`] (bypassing [`ir::dead_local_ty`],
/// which keeps supported dead locals such as `&[u8]` that would otherwise
/// violate Profile v2 ref/raw-pointer mixing checks).
///
/// Soundness: every panic-erased block has only pure formatting/setup
/// statements and unconditionally reaches a diverging panic sink
/// (`Terminator::Unsupported`), and every erased cleanup block lies strictly
/// on a dead unwind path under `-Cpanic=abort` (verified unreachable from
/// normal edges by [`super::drops::validate_dead_cleanup_blocks`]); both fault
/// `.unsupported` in `Trusted.MirSemantics` if ever reached.
/// `eval_required_consts`, `check_call_source`, and
/// `ctfe::check_diverging_call_no_location` still enforce compile-time constant
/// validity, `CallSource::Use` rejection, and `Location` hygiene.
pub(super) fn compute_panic_format_erasure<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    erased_cleanup_blocks: Option<&[bool]>,
) -> Result<PanicFormatErasure> {
    use mir::visit::Visitor;
    let block_count = body.basic_blocks.len();
    let mut erased_blocks = vec![false; block_count];
    let is_erased_cleanup = |bb: mir::BasicBlock| {
        erased_cleanup_blocks.is_some_and(|blocks| blocks.get(bb.as_usize()).copied().unwrap_or(false))
    };

    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if is_erased_cleanup(bb) {
            continue;
        }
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
        if unwind_action(*unwind, "call", erased_cleanup_blocks).is_err()
            || !destination.projection.is_empty()
        {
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
            if is_erased_cleanup(bb) || erased_blocks[bb.as_usize()] {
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
                    unwind_action(*unwind, "call", erased_cleanup_blocks).is_ok()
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

    if let Some(cleanup_blocks) = erased_cleanup_blocks {
        for (erased, &is_cleanup) in erased_blocks.iter_mut().zip(cleanup_blocks) {
            if is_cleanup {
                *erased = true;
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
pub(super) fn verify_sysroot_const_return_mir<'tcx>(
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
pub(super) fn deref_arg_source(op: &mir::Operand<'_>, temps: &BTreeMap<u32, u32>) -> Option<u32> {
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
pub(super) fn verify_sysroot_int_partial_eq_mir<'tcx>(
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
pub(super) fn try_verify_sysroot_default_call<'tcx>(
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
pub(super) fn try_verify_sysroot_partial_eq_call<'tcx>(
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
pub(super) fn verify_sysroot_ref_forwarding_partial_eq_mir<'tcx>(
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
pub(super) fn verify_sysroot_ref_forwarding_shape<'tcx>(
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
pub(super) fn check_vec_index_usize_arg(fn_args: ty::GenericArgsRef<'_>, path: &str) -> Result<()> {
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
pub(super) fn check_trivial_clone_arg<'tcx>(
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
pub(super) fn implements_trivial_clone<'tcx>(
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

pub(super) fn check_alloc_global_arg<'tcx>(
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
pub(super) fn terminator<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    instances: &mut Vec<ty::Instance<'tcx>>,
    erased_cleanup_blocks: Option<&[bool]>,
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
            let unwind = unwind_action(*unwind, "assert", erased_cleanup_blocks)?;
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
                    && let Ok(uw) = unwind_action(*unwind, "call", erased_cleanup_blocks)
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
            // Foreign items with unwinding ABIs (such as `ForeignMod`
            // `extern "C-unwind"` / `extern "system-unwind"` declarations, or
            // any future unwinding foreign ABI) can still unwind under
            // `-Cpanic=abort` (`rustc_middle::ty::layout::fn_can_unwind`
            // returns `true` for foreign unwinding ABIs), so
            // `AbortUnwindingCalls` retains live `UnwindAction::Cleanup` edges
            // on calls to them. Pass `None` for all `tcx.is_foreign_item`
            // callees so live `Cleanup` edges on foreign calls fail closed
            // immediately while admitted `extern "Rust"`, `extern "C"`, and
            // `extern "system"` foreign stubs (whose `unwind` is `Unreachable`
            // under `-Cpanic=abort`) stay admitted.
            let call_erased_cleanup =
                erased_cleanup_blocks.filter(|_| !tcx.is_foreign_item(callee_did));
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
                        unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                    },
                    LocalCallTarget::Instance(instance) => RawTerminator::InstanceCall {
                        slot: instance_slot(instances, instance),
                        args,
                        dst: local(destination)?,
                        target: Some(target_bb.as_u32()),
                        unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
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
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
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
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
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
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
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
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
                }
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
                        let unwind = unwind_action(*unwind, "call", call_erased_cleanup)?;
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
                            unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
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
                        unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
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
                    unwind: unwind_action(*unwind, "call", call_erased_cleanup)?,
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
            let unwind_ir = unwind_action(*unwind, "drop", erased_cleanup_blocks)?;
            // After drop elaboration, "`Drop` terminators are a complete nop
            // for types that have no drop glue. For other types, `Drop`
            // terminators behave exactly like a call to
            // `core::mem::drop_glue` with a reference to the given place."
            // The `replace` flag "should only be used for diagnostic purposes,
            // and does not have any operational meaning." Upstream's required
            // `RemoveUnneededDrops` pass rewrites `!ty.needs_drop(...)` `Drop`
            // terminators to `Goto { target }`, `codegen_drop_terminator`
            // emits a direct branch to `target` when `resolve_drop_glue` is
            // `DropGlue(_, None)`, and Miri's `eval_terminator` jumps directly
            // to `target` without running drop glue. Elaboration has already
            // resolved drop flags: a place that is not maybe-initialized
            // becomes `DropStyle::Dead` (the `Drop` is replaced by a `Goto`),
            // and a maybe-uninitialized one is guarded by an explicit boolean
            // flag local and `SwitchInt`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L742-L760
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/elaborate_drops.rs#L187-L192
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/remove_unneeded_drops.rs#L16-L33
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/block.rs#L595-L612
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/step.rs#L599-L617
            let raw_dropped_ty = dropped.ty(local_decls, tcx).ty;
            let dropped_ty = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(raw_dropped_ty))
                .map_err(|_| {
                    format!("Drop of unnormalizable type {raw_dropped_ty:?} is unsupported")
                })?;
            if dropped_ty.has_non_region_param()
                || dropped_ty.has_non_region_infer()
                || dropped_ty.references_error()
            {
                return Err(format!("Drop of generic type {dropped_ty:?} is unsupported"));
            }
            // If `needs_drop` "returns `false`, then `ty` definitely has no
            // destructor (i.e., no drop glue)". Cross-check that drop glue
            // resolution for such a type is the empty `DropGlue(_, None)` shim
            // and explicitly refuse `ManuallyDrop` before eliding to `Goto`.
            // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/util.rs#L1288-L1290
            let needs_drop = dropped_ty.needs_drop(tcx, typing_env);
            if needs_drop {
                check_drop_glue_tree(tcx, typing_env, dropped_ty, &mut Vec::new())?;
            } else {
                check_no_manually_drop_ty(tcx, typing_env, dropped_ty, &mut Vec::new())?;
                if !matches!(
                    ty::Instance::resolve_drop_glue(tcx, dropped_ty).def,
                    ty::InstanceKind::DropGlue(_, None)
                ) {
                    return Err(format!(
                        "Drop of {dropped_ty:?}: `needs_drop` is false but drop glue is not empty"
                    ));
                }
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
            let place_ir = place(tcx, dropped)?;
            RawTerminator::Resolved(lower_validated_drop_terminator(
                needs_drop, place_ir, *target, unwind_ir,
            ))
        }
        other => return Err(format!("unsupported terminator: {other:?}")),
    })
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
pub(super) fn local_trait_impl_callee<'tcx>(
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
pub(super) fn local_box_clone<'tcx>(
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
pub(super) enum BoxCloneOrigin {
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
pub(super) fn verify_sysroot_box_clone_mir<'tcx>(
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
pub(super) enum RefForwardedPartialEq {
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
pub(super) fn ref_forwarded_local_partial_eq<'tcx>(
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
    // Zero-variant enums lower to `ir::Ty::Never`, which `RefPartialEq` does
    // not admit (matching `default_partial_eq_ne` and `ir/body.rs`).
    if pointee != rhs_pointee || adt.variants().is_empty() {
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
pub(super) fn default_partial_eq_ne<'tcx>(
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
pub(super) fn default_partial_ord<'tcx>(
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
pub(super) fn verify_provided_partial_ord_mir<'tcx>(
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
pub(super) fn collect_local_callee_identities<'tcx>(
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

pub(super) fn collect_operand_callee<'tcx>(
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
pub(super) fn collect_block_callees<'tcx>(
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
