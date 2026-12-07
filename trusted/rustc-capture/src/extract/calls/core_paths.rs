// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Authenticated sysroot `core`/`alloc` path recognition for call callees.

use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::DefId;

use crate::extract::generics::canonical_def_path;
use crate::ir::{IntTy, IntWidth};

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
pub(in crate::extract) fn is_unique_ptr_ty(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
    match *t.kind() {
        ty::Adt(adt, _) => matches!(
            core_or_alloc_def_path(tcx, adt.did()).as_deref(),
            Some("core::ptr::Unique" | "core::ptr::unique::Unique")
        ),
        _ => false,
    }
}

pub(in crate::extract) fn is_nonnull_ptr_ty(tcx: TyCtxt<'_>, t: ty::Ty<'_>) -> bool {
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
pub(in crate::extract) enum CoreRange {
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
pub(in crate::extract) fn core_range(tcx: TyCtxt<'_>, def: DefId) -> Option<CoreRange> {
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
pub(in crate::extract) fn is_core_option(tcx: TyCtxt<'_>, def: DefId) -> bool {
    !def.is_local()
        && Some(def.krate) == sysroot_core_crate(tcx)
        && tcx.is_lang_item(def, rustc_hir::LangItem::Option)
}

pub(in crate::extract) fn parse_core_num_impl_method(path: &str) -> Option<(IntTy, &str)> {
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

/// Extract a direct zero-sized sysroot `core` `FnDef` callee and its generic
/// args from a MIR `Call` `func` operand.
pub(in crate::extract) fn direct_core_call_callee<'tcx>(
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
