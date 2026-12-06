// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::ControlFlow;

use rustc_abi::{ExternAbi, Size};
use rustc_ast::Mutability;
use rustc_hir as hir;
use rustc_hir::LangItem;
use rustc_hir::attrs::{AttributeKind, InlineAttr};
use rustc_hir::def::{CtorKind, CtorOf, DefKind, Res};
use rustc_hir::intravisit;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir;
use rustc_middle::mir::interpret::{AllocId, AllocRange, GlobalAlloc, Scalar};
use rustc_middle::mir::visit::Visitor as MirVisitor;
use rustc_middle::traits::ImplSource;
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::trait_def::{ImplRestrictionKind, TraitSpecializationKind};
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv, VtblEntry};
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::{Symbol, sym};

use crate::{Failure, extract, ir, tripwires};

use super::isolation::{has_bound_ty_or_const, is_concrete_generic_args};

pub(super) fn callable(kind: DefKind) -> bool {
    matches!(kind, DefKind::Fn | DefKind::AssocFn)
}

// Census policy is independent of successful body translation. Rust calls
// `hir_body_owners` an iterator over "all body-owners in this crate". Every
// such owner is required, including closures and anonymous/inline constants.
// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/hir/map.rs#L362-L367
//
// Functions (including declarations), statics, named constants, datatype and
// trait/impl owners, and global assembly also require explicit admission even
// without a HIR body. The initial adapter rejects unsupported owners instead
// of silently dropping their contracts or layout obligations.
//
// Other definitions describe names, parameters, or components of these owners;
// absent a body they add no separate obligation in this adapter. In particular,
// `Ctor` "Refers to the struct or enum variant's constructor", while the type
// owner is separately required. Unused `AnonConst` entries can be "unused and
// incomplete", with queries that "ICE when using this `DefId`". Use the body
// inventory rather than demanding a body query from every definition.
// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/def.rs#L99-L205
//
// Keep this match exhaustive: a compiler upgrade must classify each new kind.
//
// `DefKind::ForeignMod` and `DefKind::ForeignTy` are unconditionally required
// even without child items or HIR bodies: an item-less
// `#[link(name = "...")] unsafe extern "C" {}` block embeds link-time
// native-library obligations into crate metadata, and foreign types introduce
// unmodeled FFI invariants.
//
// Externally visible `DefKind::Macro(..)` items (`#[macro_export]`,
// `pub macro`, or `pub use`-reexported macros) are required in whole-crate
// scope because they expand into downstream crates (where `rustc`'s
// `unsafe_code` lint exempts tokens originating from external macro spans).
// Crate-private helper `macro_rules!` remain non-required when bodyless
// because every crate-local expansion is already captured in caller MIR.
pub(super) fn required(tcx: TyCtxt<'_>, def: LocalDefId, kind: DefKind, has_body: bool) -> bool {
    match kind {
        DefKind::Fn
        | DefKind::AssocFn
        | DefKind::Static { .. }
        | DefKind::Const { .. }
        | DefKind::AssocConst { .. }
        | DefKind::Struct
        | DefKind::Enum
        | DefKind::Union
        | DefKind::Trait
        | DefKind::Impl { .. }
        | DefKind::GlobalAsm
        | DefKind::ForeignMod
        | DefKind::ForeignTy => true,
        DefKind::Macro(..) => {
            has_body
                || tcx.effective_visibilities(()).is_exported(def)
                || tcx.visibility(def).is_public()
        }
        DefKind::Mod
        | DefKind::Variant
        | DefKind::TyAlias
        | DefKind::TraitAlias
        | DefKind::AssocTy
        | DefKind::TyParam
        | DefKind::ConstParam
        | DefKind::Ctor(..)
        | DefKind::ExternCrate
        | DefKind::Use
        | DefKind::AnonConst
        | DefKind::InlineConst
        | DefKind::OpaqueTy
        | DefKind::Field
        | DefKind::LifetimeParam
        | DefKind::Closure
        | DefKind::SyntheticCoroutineBody => has_body,
    }
}

// Required does not mean supported. Whole-crate capture must admit every
// required owner, including owners with no runtime body:
// - Fieldless enums without explicit discriminant `AnonConst`s are admitted
//   via the type adapter.
// - Pure array-length, repeat-count, and discriminant `AnonConst`s,
//   non-generic pure-value `Const`/`AssocConst` items, safe `Trait`
//   declarations (plus their bodyless safe Rust-ABI `AssocFn` and
//   `AssocConst` items), and safe `Impl` blocks whose child items are
//   checked separately are admitted fail-closed below with no fabricated body.
// - Required `Macro` items stay refused: no scan of an exported
//   `macro_rules!` definition bounds its downstream expansions. Macro and
//   item names in the definition (`inner!`, `crate::g!`) resolve at the
//   call site, metavariables splice in caller tokens such as `unsafe` or a
//   macro path, and a construct that ends in definition tokens takes the
//   definition's span, for which the `unsafe_code` lint stays silent. When
//   two spans' contexts differ, `Span::to` "consider[s] the combined span
//   to be produced by the macro", and a lint whose span `in_external_macro`
//   attributes to an imported bang macro is dropped unless the lint sets
//   `report_in_external_macro`, which `UNSAFE_CODE` does not.
//   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L1142-L1165
//   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/hygiene.rs#L920-L938
//   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/lint.rs#L440-L475
//   https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_lint/src/builtin.rs#L192-L230
// - `Struct` owners whose type `extract::ty` admits (non-generic crate-local
//   structs without `Drop`, unsafe fields, interior mutability, unmodeled
//   representations, or fields outside the Profile v2 data fragment), and
//   their function-like constructors, are admitted with no fabricated body.
// - `InlineConst`, `Static`, `Union`, `ForeignMod`, `ForeignTy`,
//   `GlobalAsm`, and bodyless free `Fn` items remain explicit refusals in
//   whole-crate scope.
// - Callables with bodies are only candidates here: `collect` publishes one
//   only if `extract::body` translates it, refusing intrinsics, generics,
//   unsupported entry conditions, and unmodeled codegen attributes.

/// One attribute kind that a caller of [`check_non_callable_attrs`] has
/// validated (or shown to be inert) for its item, beyond the benign set that
/// every item admits.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ExtraAttr {
    None,
    /// `#[repr(..)]` on `Struct` constant types, whose `adt.repr()` options
    /// the caller validates separately.
    Repr,
    /// `#[inline]` on a bodyless trait method declaration. rustc's inline
    /// attribute parser lists that target as
    /// `Warn(Target::Method(MethodKind::Trait { body: false }))`, accepting
    /// the attribute there with a lint, while every body-bearing method
    /// target is `Allow`. The declaration has no body to codegen, and an
    /// implementing method inherits only `#[align]` and `#[track_caller]`
    /// from it, not inlining. Only the modes [`extract::codegen_attrs`]
    /// admits on bodies pass.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_attr_parsing/src/attributes/inline.rs#L15-L29
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L316-L317
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/codegen_attrs.rs#L355-L358
    Inline,
}

/// Mirror the inlining modes that [`extract::codegen_attrs`] admits on
/// callables with bodies. The match is exhaustive so that a new mode fails to
/// compile here instead of being admitted silently.
pub(super) fn inline_mode_admitted(inline: &InlineAttr) -> bool {
    match inline {
        InlineAttr::None | InlineAttr::Hint | InlineAttr::Always | InlineAttr::Never => true,
        InlineAttr::Force { .. } => false,
    }
}

/// Reject attributes on non-callable items whose semantic effect the scalar
/// model does not capture (`#[linkage]`, `#[no_mangle]`, `#[export_name]`,
/// `#[rustc_*]`, etc.). `extra` names one further attribute kind that the
/// caller has validated for this item (see [`ExtraAttr`]).
pub(super) fn check_non_callable_attrs(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    extra: ExtraAttr,
    context: &str,
) -> extract::Result<()> {
    for attr in tcx.hir_attrs(tcx.local_def_id_to_hir_id(def)) {
        match attr {
            hir::Attribute::Parsed(AttributeKind::Repr { .. }) if extra == ExtraAttr::Repr => {}
            hir::Attribute::Parsed(AttributeKind::Inline(inline, _))
                if extra == ExtraAttr::Inline && inline_mode_admitted(inline) => {}
            hir::Attribute::Parsed(kind) => match kind {
                AttributeKind::AutomaticallyDerived
                | AttributeKind::CfgAttrTrace
                | AttributeKind::CfgTrace(_)
                | AttributeKind::Deprecated { .. }
                | AttributeKind::Doc(_)
                | AttributeKind::DocComment { .. }
                | AttributeKind::DoNotRecommend
                | AttributeKind::MustUse { .. }
                | AttributeKind::OnConst { .. }
                | AttributeKind::OnMove { .. }
                | AttributeKind::OnUnimplemented { .. }
                | AttributeKind::OnUnknown { .. }
                | AttributeKind::OnUnmatchArgs { .. } => {}
                other => {
                    return Err(format!("{context}: unmodeled attribute {other:?} is unsupported"));
                }
            },
            hir::Attribute::Unparsed(item) => {
                let segments = item.path.segments.as_ref();
                let is_lint_attr = segments.len() == 1
                    && matches!(
                        segments[0],
                        sym::allow | sym::warn | sym::deny | sym::forbid | sym::expect
                    );
                let is_tool_attr =
                    segments.len() >= 2 && matches!(segments[0].as_str(), "clippy" | "rustfmt");
                if !is_lint_attr && !is_tool_attr {
                    return Err(format!(
                        "{context}: unmodeled attribute `{}` is unsupported",
                        item.path
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Admit only safe, ordinary Rust trait declarations (not `unsafe trait`,
/// `const trait`, `auto trait`, `#[marker]`, `#[fundamental]`, coinductive,
/// specialization, or `#[rustc_*]`-attributed traits).
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/trait_def.rs#L19-L84
pub(super) fn admit_safe_trait(tcx: TyCtxt<'_>, def: LocalDefId) -> extract::Result<()> {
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
        return Err("whole-crate obligation is unsupported: Trait (unsafe trait)".into());
    }
    if *constness != hir::Constness::NotConst {
        return Err("whole-crate obligation is unsupported: Trait (const trait)".into());
    }
    if *has_auto_impl {
        return Err("whole-crate obligation is unsupported: Trait (auto trait)".into());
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
        return Err(
            "whole-crate obligation is unsupported: Trait (unmodeled trait modifier)".into()
        );
    }
    check_non_callable_attrs(
        tcx,
        def,
        ExtraAttr::None,
        "whole-crate obligation is unsupported: Trait",
    )
}

/// Admit safe inherent or trait `Impl` blocks whose associated items are
/// separately checked by `collect` / `whole_crate_item`. Reject `unsafe impl`
/// (except builtin `#[derive(Clone, Copy)]`'s `core::clone::TrivialClone`
/// marker impl, where `rustc` checks `self.is_automatically_derived(def_id)`
/// and `RustcBuiltinMacro` on the derive expansion), negative/reservation
/// impls (`ImplPolarity::{Negative, Reservation}`), `default impl`, `const
/// impl`, and unmodeled attributes.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L288-L294
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/predicate.rs#L272-L284
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/deriving/clone.rs#L71-L92
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L2047-L2060
pub(super) fn admit_safe_impl(tcx: TyCtxt<'_>, def: LocalDefId, of_trait: bool) -> extract::Result<()> {
    let impl_ = tcx.hir_expect_item(def).expect_impl();
    if impl_.constness != hir::Constness::NotConst {
        return Err(format!(
            "whole-crate obligation is unsupported: Impl {{ of_trait: {of_trait} }} (const impl)"
        ));
    }
    if of_trait {
        let Some(hir_header) = impl_.of_trait else {
            return Err(
                "whole-crate obligation is unsupported: Impl { of_trait: true } (missing header)"
                    .into(),
            );
        };
        if !matches!(hir_header.defaultness, hir::Defaultness::Final) {
            return Err(
                "whole-crate obligation is unsupported: Impl { of_trait: true } (default impl)"
                    .into(),
            );
        }
        let ty::ImplTraitHeader { trait_ref, polarity, safety, constness } =
            tcx.impl_trait_header(def);
        if constness != hir::Constness::NotConst {
            return Err(
                "whole-crate obligation is unsupported: Impl { of_trait: true } (const impl)"
                    .into(),
            );
        }
        if !matches!(polarity, ty::ImplPolarity::Positive) {
            return Err(format!(
                "whole-crate obligation is unsupported: Impl {{ of_trait: true }} \
                 ({polarity} polarity)"
            ));
        }
        if safety != hir::Safety::Safe {
            let trait_def_id = trait_ref.instantiate_identity().skip_norm_wip().def_id;
            let is_builtin_trivial_clone = !trait_def_id.is_local()
                && tcx.is_lang_item(trait_def_id, LangItem::TrivialClone)
                && tcx.is_builtin_derived(def.to_def_id());
            if !is_builtin_trivial_clone {
                return Err(
                    "whole-crate obligation is unsupported: Impl { of_trait: true } (unsafe impl)"
                        .into(),
                );
            }
        }
    }
    check_non_callable_attrs(
        tcx,
        def,
        ExtraAttr::None,
        &format!("whole-crate obligation is unsupported: Impl {{ of_trait: {of_trait} }}"),
    )
}

/// Check that a non-generic `Const`/`AssocConst` type contains only pure
/// immutable value data (scalars, `Ordering`, tuples, arrays, local plain
/// structs, non-`usize` pure-value `core::ops::{Range, RangeTo, RangeFrom}<I>`
/// lowered to synthetic structs, or local/`core::result::Result` enums without
/// `Drop`, `UnsafeCell`, unsafe fields, heap handles, or unmodeled
/// representations/attributes).
pub(super) fn const_ty_is_pure_value<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    context: &str,
) -> extract::Result<()> {
    match *ty.kind() {
        ty::Bool | ty::Char | ty::Never | ty::Int(_) | ty::Uint(_) => Ok(()),
        ty::Tuple(elems) => {
            for elem in elems {
                const_ty_is_pure_value(tcx, elem, context)?;
            }
            Ok(())
        }
        ty::Array(elem, _) => const_ty_is_pure_value(tcx, elem, context),
        ty::Adt(adt, args)
            if args.is_empty() && tcx.is_lang_item(adt.did(), LangItem::OrderingEnum) =>
        {
            Ok(())
        }
        ty::Adt(adt, args)
            if args.len() == 1
                && adt.is_struct()
                && matches!(
                    extract::core_def_path(tcx, adt.did()).as_deref(),
                    Some("core::num::nonzero::NonZero" | "core::num::NonZero")
                ) =>
        {
            match args[0].as_type().map(|inner| inner.kind()) {
                Some(ty::Int(_) | ty::Uint(_)) => Ok(()),
                _ => Err(format!("{context}: unsupported NonZero constant element type {ty:?}")),
            }
        }
        ty::Adt(adt, args)
            if adt.is_enum()
                && ((adt.did().is_local() && args.is_empty())
                    || (args.len() == 2
                        && extract::core_def_path(tcx, adt.did()).as_deref()
                            == Some("core::result::Result"))) =>
        {
            if adt.has_dtor(tcx) {
                return Err(format!("{context}: Drop enum constant type {ty:?} is unsupported"));
            }
            let typing_env = TypingEnv::fully_monomorphized();
            if ty.has_unsafe_fields() || !ty.is_freeze(tcx, typing_env) {
                return Err(format!(
                    "{context}: interior-mutable or unsafe-field constant type {ty:?} is unsupported"
                ));
            }
            if let Some(local_def) = adt.did().as_local() {
                check_non_callable_attrs(tcx, local_def, ExtraAttr::Repr, context)?;
            }
            for variant in adt.variants() {
                for field in &variant.fields {
                    let field_ty = field.ty(tcx, args);
                    let normalized = tcx
                        .try_normalize_erasing_regions(typing_env, field_ty)
                        .map_err(|_| {
                            format!("{context}: unnormalizable field type {field_ty:?}")
                        })?;
                    if normalized.has_non_region_param()
                        || normalized.has_non_region_infer()
                        || normalized.references_error()
                    {
                        return Err(format!(
                            "{context}: generic or erroneous field type {normalized:?}"
                        ));
                    }
                    const_ty_is_pure_value(tcx, normalized, context)?;
                }
            }
            extract::ty(tcx, ty).map(|_| ())
        }
        ty::Adt(adt, args)
            if adt.is_struct()
                && ((adt.did().is_local() && args.is_empty())
                    || (args.len() == 1 && extract::is_core_range(tcx, adt.did()))) =>
        {
            if adt.has_dtor(tcx) {
                return Err(format!("{context}: Drop struct constant type {ty:?} is unsupported"));
            }
            if ty.has_unsafe_fields() || !ty.is_freeze(tcx, TypingEnv::fully_monomorphized()) {
                return Err(format!(
                    "{context}: interior-mutable or unsafe-field constant type {ty:?} is unsupported"
                ));
            }
            let repr = adt.repr();
            if repr.simd() || repr.scalable() || repr.packed() {
                return Err(format!("{context}: unmodeled repr on struct constant type {ty:?}"));
            }
            // Reject any `#[rustc_*]` or unmodeled attribute on crate-local
            // structs (allowing benign attributes plus `#[repr(..)]`, whose
            // fields are checked above).
            if let Some(local_def) = adt.did().as_local() {
                check_non_callable_attrs(tcx, local_def, ExtraAttr::Repr, context)?;
            }
            let typing_env = TypingEnv::fully_monomorphized();
            for field in &adt.non_enum_variant().fields {
                let field_ty = field.ty(tcx, args);
                let normalized = tcx
                    .try_normalize_erasing_regions(typing_env, field_ty)
                    .map_err(|_| format!("{context}: unnormalizable field type {field_ty:?}"))?;
                if normalized.has_non_region_param()
                    || normalized.has_non_region_infer()
                    || normalized.references_error()
                {
                    return Err(format!(
                        "{context}: generic or erroneous field type {normalized:?}"
                    ));
                }
                const_ty_is_pure_value(tcx, normalized, context)?;
            }
            if !adt.did().is_local() {
                // Only non-`usize` ranges lowered to layout-verified synthetic
                // structs are admitted as constants; `Range<usize>` stays on
                // `MirTy.range*` and fails closed.
                match extract::ty(tcx, ty)? {
                    ir::Ty::Struct(_) => {}
                    _ => return Err(format!("{context}: unsupported constant type {ty:?}")),
                }
            }
            Ok(())
        }
        _ => Err(format!("{context}: unsupported constant type {ty:?}")),
    }
}

pub(super) fn check_const_value_pure<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: ty::Ty<'tcx>,
    value: mir::ConstValue,
    context: &str,
) -> extract::Result<()> {
    let typing_env = TypingEnv::fully_monomorphized();
    match value {
        mir::ConstValue::ZeroSized => {
            let layout = tcx
                .layout_of(typing_env.as_query_input(ty))
                .map_err(|err| format!("{context}: failed to compute layout for {ty:?}: {err}"))?;
            if layout.is_zst() {
                Ok(())
            } else {
                Err(format!(
                    "{context}: zero-sized constant value disagrees with non-ZST type {ty:?}"
                ))
            }
        }
        mir::ConstValue::Scalar(scalar) => {
            if scalar.try_to_scalar_int().is_ok() {
                Ok(())
            } else {
                Err(format!("{context}: provenance-bearing scalar constant is unsupported"))
            }
        }
        mir::ConstValue::Indirect { alloc_id, offset: _ } => match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Memory(const_alloc) => {
                let alloc = const_alloc.inner();
                if alloc.mutability != Mutability::Not {
                    return Err(format!(
                        "{context}: mutable global allocations are unsupported in constants"
                    ));
                }
                let range = AllocRange { start: Size::ZERO, size: alloc.size() };
                if !alloc.provenance().range_empty(range, &tcx) {
                    return Err(format!(
                        "{context}: provenance-bearing constant allocation is unsupported"
                    ));
                }
                Ok(())
            }
            GlobalAlloc::Static(_)
            | GlobalAlloc::Function { .. }
            | GlobalAlloc::VTable(..)
            | GlobalAlloc::TypeId { .. } => {
                Err(format!("{context}: non-memory global allocation in constant is unsupported"))
            }
        },
        mir::ConstValue::Slice { .. } => {
            Err(format!("{context}: slice constant values are unsupported"))
        }
    }
}

pub(super) struct ConstHirSafetyVisitor<'tcx> {
    reject_calls_and_items: bool,
    typeck: Option<&'tcx ty::TypeckResults<'tcx>>,
}

impl<'v, 'tcx> intravisit::Visitor<'v> for ConstHirSafetyVisitor<'tcx> {
    type Result = ControlFlow<String>;

    fn visit_block(&mut self, b: &'v hir::Block<'v>) -> Self::Result {
        if matches!(b.rules, hir::BlockCheckMode::UnsafeBlock(_)) {
            return ControlFlow::Break("unsafe blocks are unsupported in constants".into());
        }
        intravisit::walk_block(self, b)
    }

    fn visit_stmt(&mut self, s: &'v hir::Stmt<'v>) -> Self::Result {
        if self.reject_calls_and_items && matches!(s.kind, hir::StmtKind::Item(_)) {
            return ControlFlow::Break(
                "nested items are unsupported in anonymous constants".into(),
            );
        }
        intravisit::walk_stmt(self, s)
    }

    fn visit_expr(&mut self, ex: &'v hir::Expr<'v>) -> Self::Result {
        match ex.kind {
            hir::ExprKind::InlineAsm(_) => {
                return ControlFlow::Break("inline assembly is unsupported in constants".into());
            }
            hir::ExprKind::Call(..) | hir::ExprKind::MethodCall(..)
                if self.reject_calls_and_items =>
            {
                return ControlFlow::Break(
                    "function and method calls are unsupported in anonymous constants".into(),
                );
            }
            hir::ExprKind::ConstBlock(_)
            | hir::ExprKind::Closure(_)
            | hir::ExprKind::AddrOf(..)
                if self.reject_calls_and_items =>
            {
                return ControlFlow::Break(
                    "const blocks, closures, and references are unsupported in anonymous constants"
                        .into(),
                );
            }
            hir::ExprKind::Path(ref qpath) if self.reject_calls_and_items => {
                if let Some(typeck) = self.typeck
                    && let Res::Def(_, did) = typeck.qpath_res(qpath, ex.hir_id)
                    && !did.is_local()
                {
                    return ControlFlow::Break(
                        "external definitions are unsupported in anonymous constants".into(),
                    );
                }
            }
            _ => {}
        }
        intravisit::walk_expr(self, ex)
    }

    fn visit_path(&mut self, path: &hir::Path<'v>, _id: hir::HirId) -> Self::Result {
        if self.reject_calls_and_items
            && let Res::Def(_, did) = path.res
            && !did.is_local()
        {
            return ControlFlow::Break(
                "external definitions are unsupported in anonymous constants".into(),
            );
        }
        intravisit::walk_path(self, path)
    }
}

pub(super) fn check_const_hir_safety(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    reject_calls_and_items: bool,
    context: &str,
) -> extract::Result<()> {
    let body = tcx.hir_body_owned_by(def);
    let typeck = reject_calls_and_items.then(|| tcx.typeck(tcx.typeck_root_def_id_local(def)));
    let mut visitor = ConstHirSafetyVisitor { reject_calls_and_items, typeck };
    if let ControlFlow::Break(reason) = intravisit::Visitor::visit_body(&mut visitor, body) {
        return Err(format!("{context}: {reason}"));
    }
    Ok(())
}

/// The most distinct instances of generic crate-local functions that capture
/// reaches through calls (transitive instantiation) before failing closed.
pub(super) const MAX_CALLED_INSTANCES: usize = 512;

/// The deepest chain of calls of generic crate-local functions, each
/// instantiated by its caller, that capture follows before failing closed.
pub(super) const MAX_INSTANTIATION_DEPTH: u32 = 32;

/// Maximum nesting depth for structural `Drop`/`Copy` type walks before
/// failing closed (bounds polymorphically recursive types in `after_analysis`).
pub(super) const MAX_STRUCTURAL_TY_WALK_DEPTH: usize = 32;

/// Maximum distinct types visited in a single structural `Drop`/`Copy` walk
/// before failing closed.
pub(super) const MAX_STRUCTURAL_TY_WALK_VISITED: usize = 4096;

/// Normalize an ADT field type for structural `Drop`/`Copy`/`Unsize` walks,
/// failing closed whenever concrete generic arguments fail to normalize
/// instead of silently leaving an unaudited `ty::Alias`.
pub(super) fn normalize_structural_field_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    adt_did: DefId,
    args: ty::GenericArgsRef<'tcx>,
    field: &ty::FieldDef,
    context: &str,
) -> extract::Result<ty::Ty<'tcx>> {
    let raw_field_ty = field.ty(tcx, args);
    match tcx.try_normalize_erasing_regions(typing_env, raw_field_ty) {
        Ok(norm) => Ok(norm),
        Err(_) if is_concrete_generic_args(args) => Err(format!(
            "{context}: failed to normalize concrete ADT field `{}` of `{}`",
            field.name,
            tcx.def_path_str(adt_did),
        )),
        Err(_) => Ok(tcx.erase_and_anonymize_regions(raw_field_ty.skip_norm_wip())),
    }
}

/// Resolved `--exclude-trait` state for `--scope crate` capture.
///
/// Holds both the resolved sysroot `core` trait `DefId`s and the full local
/// exclusion set (every admitted `Impl { of_trait: true }` for an excluded
/// trait plus every local definition nested beneath one via the parent chain).
#[derive(Default)]
pub(super) struct ExclusionIndex {
    pub(super) excluded_traits: HashMap<DefId, ir::ExcludedTrait>,
    pub(super) excluded_defs: HashMap<LocalDefId, ir::ExcludedTrait>,
}

/// Resolve each allowlisted `--exclude-trait` entry to its `DefId` in the
/// authenticated sysroot `core` crate via `tcx.diagnostic_items(core_krate)`
/// ("Returns the diagnostic items defined in a crate.") rather than by string-
/// matching paths.
///
/// The three allowlisted traits carry pinned `#[rustc_diagnostic_item]`
/// attributes in sysroot `core` (intervening attributes elided):
/// - `#[rustc_diagnostic_item = "Debug"]` ... `pub trait Debug: PointeeSized`
/// - `#[rustc_diagnostic_item = "Display"]` ...
///   `pub trait Display: PointeeSized`
/// - `#[rustc_diagnostic_item = "Error"]` ...
///   `pub trait Error: Debug + Display`
///
/// Pinning the lookup to `extract::sysroot_core_crate(tcx)` (the external
/// sysroot `core` defining `LangItem::Sized`) ensures no local crate or
/// shadowed module can spoof a diagnostic item.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L1051-L1053
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L1185-L1187
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/error.rs#L56-L59
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L2222-L2227
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/diagnostic_items.rs#L8-L13
pub(super) fn resolve_excluded_traits(
    tcx: TyCtxt<'_>,
    requested: &BTreeSet<ir::ExcludedTrait>,
) -> Result<HashMap<DefId, ir::ExcludedTrait>, Failure> {
    if requested.is_empty() {
        return Ok(HashMap::new());
    }
    let Some(core_krate) = extract::sysroot_core_crate(tcx) else {
        return Err(Failure::unsupported(
            "--exclude-trait requires the authenticated sysroot `core` crate",
        ));
    };
    let diag_items = tcx.diagnostic_items(core_krate);
    let mut resolved = HashMap::new();
    for &tr in requested {
        let diag_sym = match tr {
            ir::ExcludedTrait::Debug => sym::Debug,
            ir::ExcludedTrait::Display => sym::Display,
            ir::ExcludedTrait::Error => Symbol::intern("Error"),
        };
        let Some(&trait_did) = diag_items.name_to_id.get(&diag_sym) else {
            return Err(Failure::unsupported(format!(
                "excluded trait `{}` diagnostic item `{}` not found in sysroot core",
                tr.as_str(),
                diag_sym
            )));
        };
        if trait_did.is_local()
            || trait_did.krate != core_krate
            || tcx.def_kind(trait_did) != DefKind::Trait
        {
            return Err(Failure::unsupported(format!(
                "excluded trait `{}` resolved to unexpected definition `{}`",
                tr.as_str(),
                tcx.def_path_str(trait_did)
            )));
        }
        resolved.insert(trait_did, tr);
    }
    Ok(resolved)
}

/// Walk the local `DefId` parent chain via `tcx.opt_local_parent`
/// ("self.opt_parent(id.to_def_id()).map(DefId::expect_local)") to classify
/// every definition nested inside an excluded trait impl: assoc fns/consts/tys,
/// closures, and anon/inline consts in their bodies.
///
/// Short-circuits to `None` as soon as any ancestor on the path up to (but not
/// including) the excluded impl satisfies [`is_unexcludable_nested_def`], so
/// methods or items nested inside a coherence-global inner `impl` (or `static`,
/// `extern`, or exported macro) can never inherit exclusion from an enclosing
/// excluded trait impl.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L365-L367
pub(super) fn find_excluded_ancestor(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    excluded_impls: &HashMap<LocalDefId, ir::ExcludedTrait>,
) -> Option<ir::ExcludedTrait> {
    let mut cur = Some(def);
    while let Some(id) = cur {
        if let Some(&tr) = excluded_impls.get(&id) {
            return Some(tr);
        }
        if is_unexcludable_nested_def(tcx, id, tcx.def_kind(id)) {
            return None;
        }
        cur = tcx.opt_local_parent(id);
    }
    None
}

/// Reject crate-wide or link-time escape hatches nested inside an excluded
/// trait impl (`global_asm!`, `extern` blocks, nested `impl` blocks, `static`
/// items, exported macros, or
/// `#[no_mangle]`/`#[export_name]`/`#[link_section]`/`#[linkage]`), keeping
/// them and all of their descendants in the required census instead of silently
/// excluding them.
///
/// Excluded code is never extracted, so it must also be unable to act without
/// a call edge from verified code. An `unsafe fn`, or a body containing a
/// user-written `unsafe` block or inline assembly (which can, for example,
/// register an `.init_array` constructor that runs before `main`), is
/// therefore unexcludable as well (see [`body_has_user_unsafe_or_asm`]).
pub(super) fn is_unexcludable_nested_def(tcx: TyCtxt<'_>, def: LocalDefId, kind: DefKind) -> bool {
    match kind {
        DefKind::GlobalAsm
        | DefKind::ForeignMod
        | DefKind::ForeignTy
        | DefKind::Impl { .. }
        | DefKind::Static { .. } => true,
        DefKind::Macro(..) => {
            tcx.effective_visibilities(()).is_exported(def) || tcx.visibility(def).is_public()
        }
        DefKind::Fn | DefKind::AssocFn => {
            let attrs = tcx.codegen_fn_attrs(def);
            attrs.symbol_name.is_some()
                || attrs.link_section.is_some()
                || attrs.linkage.is_some()
                || attrs.import_linkage.is_some()
                || !attrs.foreign_item_symbol_aliases.is_empty()
                || attrs.flags.contains(CodegenFnAttrFlags::NO_MANGLE)
                || tcx.fn_sig(def).instantiate_identity().skip_binder().safety().is_unsafe()
                || body_has_user_unsafe_or_asm(tcx, def)
        }
        DefKind::Closure
        | DefKind::Const { .. }
        | DefKind::AssocConst { .. }
        | DefKind::AnonConst
        | DefKind::InlineConst => body_has_user_unsafe_or_asm(tcx, def),
        _ => false,
    }
}

/// Finds a user-written `unsafe` block or inline assembly (`asm!` or
/// `naked_asm!`) in one HIR body. Nested closures and inline or anonymous
/// constants own separate bodies and are checked as their own definitions.
///
/// Compiler-generated `unsafe` blocks are allowed: `format_args!` lowering and
/// derives emit them (`UnsafeSource::CompilerGenerated`), and source code
/// cannot produce that variant.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/hir.rs#L2257-L2266
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ast_lowering/src/format.rs#L511-L516
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/deriving/mod.rs#L101-L114
pub(super) struct UserUnsafeOrAsmVisitor;

impl<'v> intravisit::Visitor<'v> for UserUnsafeOrAsmVisitor {
    type Result = ControlFlow<()>;

    fn visit_block(&mut self, b: &'v hir::Block<'v>) -> Self::Result {
        if matches!(b.rules, hir::BlockCheckMode::UnsafeBlock(hir::UnsafeSource::UserProvided)) {
            return ControlFlow::Break(());
        }
        intravisit::walk_block(self, b)
    }

    fn visit_expr(&mut self, ex: &'v hir::Expr<'v>) -> Self::Result {
        if matches!(ex.kind, hir::ExprKind::InlineAsm(_)) {
            return ControlFlow::Break(());
        }
        intravisit::walk_expr(self, ex)
    }
}

/// Whether `def` owns a HIR body containing a user-written `unsafe` block or
/// inline assembly ([`UserUnsafeOrAsmVisitor`]).
pub(super) fn body_has_user_unsafe_or_asm(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    tcx.hir_maybe_body_owned_by(def).is_some_and(|body| {
        intravisit::Visitor::visit_body(&mut UserUnsafeOrAsmVisitor, body).is_break()
    })
}

/// Build the full exclusion index for `--scope crate`.
///
/// Every candidate `Impl { of_trait: true }` whose trait matches an excluded
/// diagnostic item must still pass [`admit_safe_impl`]; unsafe, negative,
/// default, or const impls and impls with unmodeled attributes stay outside the
/// exclusion set so whole-crate admission refuses them.
pub(super) fn build_exclusion_index(
    tcx: TyCtxt<'_>,
    requested: &BTreeSet<ir::ExcludedTrait>,
) -> Result<ExclusionIndex, Failure> {
    if requested.is_empty() {
        return Ok(ExclusionIndex::default());
    }
    let excluded_traits = resolve_excluded_traits(tcx, requested)?;
    let mut excluded_impls = HashMap::new();
    for def in tcx.iter_local_def_id() {
        if tcx.def_kind(def) != (DefKind::Impl { of_trait: true }) {
            continue;
        }
        let trait_did =
            tcx.impl_trait_header(def).trait_ref.instantiate_identity().skip_norm_wip().def_id;
        if let Some(&tr) = excluded_traits.get(&trait_did)
            && admit_safe_impl(tcx, def, true).is_ok()
        {
            excluded_impls.insert(def, tr);
        }
    }
    let mut excluded_defs = HashMap::new();
    for def in tcx.iter_local_def_id() {
        if let Some(tr) = find_excluded_ancestor(tcx, def, &excluded_impls) {
            excluded_defs.insert(def, tr);
        }
    }
    Ok(ExclusionIndex { excluded_traits, excluded_defs })
}

impl ExclusionIndex {
    pub(super) fn is_empty(&self) -> bool {
        self.excluded_traits.is_empty()
    }

    pub(super) fn excluded_for_local(&self, def: LocalDefId) -> Option<ir::ExcludedTrait> {
        self.excluded_defs.get(&def).copied()
    }

    pub(super) fn check_def_id(
        &self,
        tcx: TyCtxt<'_>,
        def_id: DefId,
        context: &str,
    ) -> extract::Result<()> {
        if let Some(local) = def_id.as_local()
            && let Some(&tr) = self.excluded_defs.get(&local)
        {
            return Err(format!(
                "{context} references excluded item `{}` (excluded by `{}`)",
                tcx.def_path_str(def_id),
                tr.as_str()
            ));
        }
        if let Some(&tr) = self.excluded_traits.get(&def_id) {
            return Err(format!(
                "{context} references excluded trait `{}`",
                tr.as_str()
            ));
        }
        Ok(())
    }

    /// Check whether a trait `principal_did` is itself excluded or has an
    /// excluded supertrait, using `rustc_trait_selection::traits::supertraits`
    /// ("elaborate(cx, [trait_ref.upcast(cx)]).filter_only_self()
    /// .filter_to_traits()").
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/elaborate.rs#L346-L351
    pub(super) fn check_trait_or_supertraits<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        principal_did: DefId,
        context: &str,
    ) -> extract::Result<()> {
        if let Some(&tr) = self.excluded_traits.get(&principal_did) {
            return Err(format!(
                "{context} references `dyn {}` (excluded trait)",
                tr.as_str()
            ));
        }
        for super_ref in rustc_trait_selection::traits::supertraits(
            tcx,
            ty::Binder::dummy(ty::TraitRef::identity(tcx, principal_did)),
        ) {
            let super_did = super_ref.def_id();
            if let Some(&tr) = self.excluded_traits.get(&super_did) {
                return Err(format!(
                    "{context} references `dyn {}`, whose supertrait `{}` is excluded",
                    tcx.def_path_str(principal_did),
                    tr.as_str()
                ));
            }
        }
        Ok(())
    }

    /// Check a `ty::FnDef` or `ty::Closure` type against the exclusion set.
    ///
    /// Resolves monomorphic trait/function items with `Instance::try_resolve`
    /// (`"Ok(Some(instance))"` or `Ok(None)`/`Err(ErrorGuaranteed)`), inspects
    /// `tcx.trait_of_assoc` ("If the given DefId is an associated item of a
    /// trait, returns the DefId of the trait; otherwise, returns None."),
    /// checks `tcx.codegen_select_candidate` so default methods inherited by an
    /// empty excluded trait impl (such as `core::error::Error::source`) fail
    /// closed when `Self` selects a local excluded impl, and for non-local
    /// `FnDef`s elaborates `tcx.predicates_of(def_id).instantiate(tcx, args)`
    /// via `rustc_trait_selection::traits::elaborate` so external callees with
    /// excluded-trait bounds (or supertrait bounds, e.g. `Result::unwrap`) fail
    /// closed before reaching excluded impls. The predicates of a non-local
    /// resolved instance are elaborated too, so a blanket impl bounded on an
    /// excluded trait fails closed.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L489-L505
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L1962-L1969
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L423-L425
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L1580-L1585
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/elaborate.rs#L84-L87
    pub(super) fn check_fn_ty<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        fn_ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        match *fn_ty.kind() {
            ty::FnDef(def_id, args) => {
                self.check_def_id(tcx, def_id, context)?;
                let excluded_assoc_trait = tcx
                    .trait_of_assoc(def_id)
                    .and_then(|trait_did| self.excluded_traits.get(&trait_did).map(|&tr| (trait_did, tr)));
                let is_concrete = !fn_ty.has_non_region_param()
                    && !fn_ty.has_non_region_infer()
                    && !fn_ty.references_error();
                if is_concrete {
                    match ty::Instance::try_resolve(tcx, typing_env, def_id, args) {
                        Ok(Some(instance)) => {
                            self.check_def_id(tcx, instance.def_id(), context)?;
                            // A non-local trait method can resolve to a
                            // blanket impl whose bounds name an excluded
                            // trait that `def_id`'s own predicates do not
                            // (e.g. `<E as ToString>::to_string` resolves
                            // through the `ToString` blanket impl for
                            // every `T: Display`), so elaborate the
                            // resolved item's predicates too.
                            if let ty::InstanceKind::Item(item_did) = instance.def
                                && item_did != def_id
                                && !item_did.is_local()
                            {
                                self.check_nonlocal_predicates(
                                    tcx,
                                    item_did,
                                    instance.args,
                                    context,
                                )?;
                            }
                        }
                        Ok(None) | Err(_) => {
                            if let Some((_, tr)) = excluded_assoc_trait {
                                return Err(format!(
                                    "{context} references unresolvable item `{}` of excluded trait `{}`",
                                    tcx.def_path_str(def_id),
                                    tr.as_str()
                                ));
                            }
                        }
                    }
                    if let Some((trait_did, _)) = excluded_assoc_trait {
                        let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, args);
                        match tcx.codegen_select_candidate(typing_env.as_query_input(trait_ref)) {
                            Ok(ImplSource::UserDefined(data)) => {
                                self.check_def_id(tcx, data.impl_def_id, context)?;
                            }
                            Ok(_) => {}
                            Err(_) => {
                                return Err(format!(
                                    "{context} failed to select impl for excluded trait item `{}`",
                                    tcx.def_path_str(def_id)
                                ));
                            }
                        }
                    }
                } else if let Some((_, tr)) = excluded_assoc_trait {
                    return Err(format!(
                        "{context} references polymorphic item `{}` of excluded trait `{}`",
                        tcx.def_path_str(def_id),
                        tr.as_str()
                    ));
                }
                if !def_id.is_local() {
                    self.check_nonlocal_predicates(tcx, def_id, args, context)?;
                }
                Ok(())
            }
            ty::Closure(def_id, _) => self.check_def_id(tcx, def_id, context),
            _ => Ok(()),
        }
    }

    /// Elaborate `tcx.predicates_of(def_id).instantiate(tcx, args)` (which
    /// includes the predicates of `def_id`'s parent impl or trait) for a
    /// non-local item and check every trait bound, and its supertraits,
    /// against the exclusion set.
    pub(super) fn check_nonlocal_predicates<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        args: ty::GenericArgsRef<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        let instantiated = tcx.predicates_of(def_id).instantiate(tcx, args);
        let clauses = instantiated
            .predicates
            .into_iter()
            .map(|pred| pred.skip_norm_wip());
        for clause in rustc_trait_selection::traits::elaborate(tcx, clauses) {
            if let ty::ClauseKind::Trait(trait_pred) = clause.kind().skip_binder() {
                self.check_trait_or_supertraits(
                    tcx,
                    trait_pred.def_id(),
                    &format!(
                        "{context} (non-local callee `{}` trait bound)",
                        tcx.def_path_str(def_id)
                    ),
                )?;
            }
        }
        Ok(())
    }

    /// Check all types nested in `ty` (via `ty.walk()`) for direct references
    /// to excluded `FnDef`s, `Closure`s, local ADTs nested in excluded impls,
    /// or `dyn <ExcludedTrait>` trait objects.
    pub(super) fn check_ty_mentions<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        for arg in ty.walk() {
            let Some(nested) = arg.as_type() else {
                continue;
            };
            match *nested.kind() {
                ty::FnDef(..) | ty::Closure(..) => {
                    self.check_fn_ty(tcx, typing_env, nested, context)?;
                }
                ty::Adt(adt, _) => {
                    self.check_def_id(tcx, adt.did(), context)?;
                }
                ty::Dynamic(preds, ..) => {
                    if let Some(principal_did) = preds.principal_def_id() {
                        self.check_trait_or_supertraits(tcx, principal_did, context)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Check a `PointerCoercion::Unsize` coercion (`source_ty -> target_ty`)
    /// for any `dyn` target naming an excluded trait (or a subtrait of one),
    /// and for any vtable method entry (`VtblEntry::Method(instance)`) in
    /// `tcx.vtable_entries` that resolves into `excluded_defs`.
    ///
    /// Upstream `vtable_entries` returns `&'tcx [VtblEntry<'tcx>]` covering
    /// "all methods of the trait, including those of its supertraits".
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L1559-L1562
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/vtable.rs#L13-L25
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1220-L1245
    pub(super) fn check_unsize_cast<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        source_ty: ty::Ty<'tcx>,
        target_ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        self.check_ty_mentions(tcx, typing_env, source_ty, context)?;
        self.check_ty_mentions(tcx, typing_env, target_ty, context)?;
        if source_ty.has_escaping_bound_vars()
            || target_ty.has_escaping_bound_vars()
            || has_bound_ty_or_const(source_ty.into())
            || has_bound_ty_or_const(target_ty.into())
        {
            return Err(format!(
                "{context}: bound type/const variables in Unsize cast `{source_ty}` -> \
                 `{target_ty}` cannot be audited against --exclude-trait"
            ));
        }
        if source_ty.has_non_region_param()
            || target_ty.has_non_region_param()
            || source_ty.has_non_region_infer()
            || target_ty.has_non_region_infer()
            || source_ty.references_error()
            || target_ty.references_error()
        {
            return Ok(());
        }
        let source_ty = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(source_ty))
            .map_err(|_| {
                format!("{context}: failed to normalize Unsize source type `{source_ty}`")
            })?;
        let target_ty = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(target_ty))
            .map_err(|_| {
                format!("{context}: failed to normalize Unsize target type `{target_ty}`")
            })?;
        self.check_ty_mentions(tcx, typing_env, source_ty, context)?;
        self.check_ty_mentions(tcx, typing_env, target_ty, context)?;
        let full_env = TypingEnv::fully_monomorphized();
        let mut pairs = vec![(
            tcx.erase_and_anonymize_regions(source_ty),
            tcx.erase_and_anonymize_regions(target_ty),
        )];
        let mut seen_pairs: HashSet<(ty::Ty<'tcx>, ty::Ty<'tcx>)> = HashSet::new();
        while let Some((src_tail, dst_tail)) = pairs.pop() {
            let src_tail = tcx
                .try_normalize_erasing_regions(full_env, ty::Unnormalized::new(src_tail))
                .map_err(|_| {
                    format!("{context}: failed to normalize Unsize tail source `{src_tail}`")
                })?;
            let dst_tail = tcx
                .try_normalize_erasing_regions(full_env, ty::Unnormalized::new(dst_tail))
                .map_err(|_| {
                    format!("{context}: failed to normalize Unsize tail target `{dst_tail}`")
                })?;
            if src_tail == dst_tail || !seen_pairs.insert((src_tail, dst_tail)) {
                continue;
            }
            if let ty::Dynamic(preds, ..) = *dst_tail.kind()
                && !src_tail.is_trait()
            {
                self.check_drop_ty(tcx, typing_env, src_tail, context)?;
                for pred in preds.iter() {
                    if let ty::ExistentialPredicate::AutoTrait(auto_did) = pred.skip_binder() {
                        self.check_trait_or_supertraits(tcx, auto_did, context)?;
                    }
                }
                if let Some(principal) = preds.principal() {
                    self.check_trait_or_supertraits(tcx, principal.def_id(), context)?;
                    let trait_ref = tcx.instantiate_bound_regions_with_erased(
                        principal.with_self_ty(tcx, src_tail),
                    );
                    self.check_vtable_entries(tcx, trait_ref, context)?;
                }
                continue;
            }
            match (src_tail.kind(), dst_tail.kind()) {
                (&ty::Ref(_, s, _), &ty::Ref(_, d, _) | &ty::RawPtr(d, _))
                | (&ty::RawPtr(s, _), &ty::RawPtr(d, _)) => {
                    pairs.push((s, d));
                }
                (&ty::Adt(src_adt, src_args), &ty::Adt(dst_adt, dst_args))
                    if src_adt == dst_adt
                        && src_adt.is_struct()
                        && !src_adt.is_phantom_data() =>
                {
                    let (next_s, next_d) =
                        tcx.struct_lockstep_tails_for_codegen(src_tail, dst_tail, full_env);
                    if (next_s, next_d) != (src_tail, dst_tail) {
                        pairs.push((
                            tcx.erase_and_anonymize_regions(next_s),
                            tcx.erase_and_anonymize_regions(next_d),
                        ));
                    } else {
                        for field in src_adt.all_fields() {
                            let fs = normalize_structural_field_ty(
                                tcx,
                                full_env,
                                src_adt.did(),
                                src_args,
                                field,
                                context,
                            )?;
                            let fd = normalize_structural_field_ty(
                                tcx,
                                full_env,
                                dst_adt.did(),
                                dst_args,
                                field,
                                context,
                            )?;
                            if fs != fd {
                                pairs.push((fs, fd));
                            }
                        }
                    }
                }
                _ => {
                    let (next_s, next_d) =
                        tcx.struct_lockstep_tails_for_codegen(src_tail, dst_tail, full_env);
                    if (next_s, next_d) != (src_tail, dst_tail) {
                        pairs.push((
                            tcx.erase_and_anonymize_regions(next_s),
                            tcx.erase_and_anonymize_regions(next_d),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn check_vtable_entries<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        root_trait_ref: ty::TraitRef<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        let mut worklist = vec![tcx.erase_and_anonymize_regions(root_trait_ref)];
        let mut seen = HashSet::new();
        while let Some(trait_ref) = worklist.pop() {
            let trait_ref = tcx
                .try_normalize_erasing_regions(
                    TypingEnv::fully_monomorphized(),
                    ty::Unnormalized::new(trait_ref),
                )
                .map_err(|_| format!("{context}: failed to normalize vtable trait `{trait_ref}`"))?;
            if trait_ref.args.has_non_region_param()
                || trait_ref.args.has_non_region_infer()
                || trait_ref.args.references_error()
            {
                continue;
            }
            if !seen.insert((trait_ref.def_id, trait_ref.args)) {
                continue;
            }
            self.check_trait_or_supertraits(tcx, trait_ref.def_id, context)?;
            for entry in tcx.vtable_entries(trait_ref) {
                match *entry {
                    VtblEntry::Method(instance) => {
                        self.check_def_id(tcx, instance.def_id(), context)?;
                    }
                    VtblEntry::TraitVPtr(super_ref) => {
                        worklist.push(tcx.erase_and_anonymize_regions(super_ref));
                    }
                    VtblEntry::MetadataDropInPlace
                    | VtblEntry::MetadataSize
                    | VtblEntry::MetadataAlign
                    | VtblEntry::Vacant => {}
                }
            }
        }
        Ok(())
    }

    pub(super) fn check_drop_ty<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        drop_ty: ty::Ty<'tcx>,
        context: &str,
    ) -> extract::Result<()> {
        self.check_ty_mentions(tcx, typing_env, drop_ty, context)?;
        for arg in drop_ty.walk() {
            if let Some(nested) = arg.as_type()
                && let ty::Adt(adt, _) = *nested.kind()
                && let Some(dtor) = adt.destructor(tcx)
            {
                self.check_def_id(tcx, dtor.did, context)?;
            }
        }
        let mut worklist = vec![(tcx.erase_and_anonymize_regions(drop_ty), 0usize)];
        let mut seen_tys: HashSet<ty::Ty<'tcx>> = HashSet::new();
        while let Some((cur_ty, depth)) = worklist.pop() {
            if !seen_tys.insert(cur_ty) {
                continue;
            }
            if depth >= MAX_STRUCTURAL_TY_WALK_DEPTH
                || seen_tys.len() > MAX_STRUCTURAL_TY_WALK_VISITED
            {
                return Err(format!(
                    "{context}: structural drop walk exceeded depth/type limit \
                     ({MAX_STRUCTURAL_TY_WALK_DEPTH}/{MAX_STRUCTURAL_TY_WALK_VISITED})"
                ));
            }
            let next_depth = depth + 1;
            if depth > 0 {
                self.check_ty_mentions(tcx, typing_env, cur_ty, context)?;
            }
            match *cur_ty.kind() {
                ty::Adt(adt, args) => {
                    let has_dtor = if let Some(dtor) = adt.destructor(tcx) {
                        self.check_def_id(tcx, dtor.did, context)?;
                        true
                    } else {
                        false
                    };
                    if has_dtor || adt.is_box() {
                        for inner in args.types() {
                            worklist.push((tcx.erase_and_anonymize_regions(inner), next_depth));
                        }
                    }
                    if !adt.is_box() && !adt.is_manually_drop() {
                        for field in adt.all_fields() {
                            let field_ty = normalize_structural_field_ty(
                                tcx,
                                typing_env,
                                adt.did(),
                                args,
                                field,
                                context,
                            )?;
                            worklist.push((field_ty, next_depth));
                        }
                    }
                }
                ty::Tuple(elems) => {
                    for elem in elems {
                        worklist.push((tcx.erase_and_anonymize_regions(elem), next_depth));
                    }
                }
                ty::Array(elem, _) | ty::Slice(elem) => {
                    worklist.push((tcx.erase_and_anonymize_regions(elem), next_depth));
                }
                ty::Closure(_, args) => {
                    worklist.push((
                        tcx.erase_and_anonymize_regions(args.as_closure().tupled_upvars_ty()),
                        next_depth,
                    ));
                }
                ty::Coroutine(_, args) => {
                    worklist.push((
                        tcx.erase_and_anonymize_regions(args.as_coroutine().tupled_upvars_ty()),
                        next_depth,
                    ));
                }
                ty::CoroutineClosure(_, args) => {
                    worklist.push((
                        tcx.erase_and_anonymize_regions(
                            args.as_coroutine_closure().tupled_upvars_ty(),
                        ),
                        next_depth,
                    ));
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn check_const_alloc<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        alloc_id: AllocId,
        seen: &mut BTreeSet<AllocId>,
        context: &str,
    ) -> extract::Result<()> {
        if !seen.insert(alloc_id) {
            return Ok(());
        }
        match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Static(def_id) => self.check_def_id(tcx, def_id, context),
            GlobalAlloc::Function { instance, .. } => {
                self.check_def_id(tcx, instance.def_id(), context)
            }
            GlobalAlloc::VTable(vtable_ty, dyn_ty) => {
                self.check_drop_ty(tcx, typing_env, vtable_ty, context)?;
                for pred in dyn_ty.iter() {
                    if let ty::ExistentialPredicate::AutoTrait(auto_did) = pred.skip_binder() {
                        self.check_trait_or_supertraits(tcx, auto_did, context)?;
                    }
                }
                if let Some(principal_did) = dyn_ty.principal_def_id() {
                    self.check_trait_or_supertraits(tcx, principal_did, context)?;
                }
                if let Some(principal) = dyn_ty.principal() {
                    let trait_ref = tcx.instantiate_bound_regions_with_erased(
                        principal.with_self_ty(tcx, vtable_ty),
                    );
                    self.check_vtable_entries(tcx, trait_ref, context)?;
                }
                Ok(())
            }
            GlobalAlloc::Memory(alloc) => {
                for &prov in alloc.inner().provenance().ptrs().values() {
                    self.check_const_alloc(tcx, typing_env, prov.alloc_id(), seen, context)?;
                }
                Ok(())
            }
            GlobalAlloc::TypeId { .. } => Ok(()),
        }
    }

    /// Check a MIR constant operand, including any promoted MIR body referenced
    /// by `Const::Unevaluated { promoted: Some(p), .. }` via `tcx.promoted_mir`
    /// ("This function returns all promoteds in the specified body.").
    /// `promoted_mir` steals only `tcx.mir_promoted(def).1`, never the main
    /// `Runtime(PostCleanup)` body.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L741-L750
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L821-L838
    pub(super) fn check_mir_const<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        constant: mir::Const<'tcx>,
        seen_promoted: &mut HashSet<(DefId, mir::Promoted)>,
        context: &str,
    ) -> extract::Result<()> {
        self.check_ty_mentions(tcx, typing_env, constant.ty(), context)?;
        match constant {
            mir::Const::Unevaluated(uv, _) => {
                self.check_def_id(tcx, uv.def, context)?;
                if let Some(promoted) = uv.promoted
                    && seen_promoted.insert((uv.def, promoted))
                {
                    let promoteds = tcx.promoted_mir(uv.def);
                    let Some(promoted_body) = promoteds.get(promoted) else {
                        return Err(format!(
                            "{context} references missing promoted `{promoted:?}` in `{}`",
                            tcx.def_path_str(uv.def)
                        ));
                    };
                    self.check_body_disjoint_inner(
                        tcx,
                        typing_env,
                        promoted_body,
                        seen_promoted,
                    )
                    .map_err(|reason| {
                        format!(
                            "{context} (promoted `{promoted:?}` of `{}`): {reason}",
                            tcx.def_path_str(uv.def)
                        )
                    })?;
                }
            }
            mir::Const::Val(val, _) => {
                let mut seen = BTreeSet::new();
                match val {
                    mir::ConstValue::Scalar(Scalar::Ptr(ptr, _)) => {
                        self.check_const_alloc(
                            tcx,
                            typing_env,
                            ptr.provenance.alloc_id(),
                            &mut seen,
                            context,
                        )?;
                    }
                    mir::ConstValue::Indirect { alloc_id, .. }
                    | mir::ConstValue::Slice { alloc_id, .. } => {
                        self.check_const_alloc(tcx, typing_env, alloc_id, &mut seen, context)?;
                    }
                    mir::ConstValue::ZeroSized | mir::ConstValue::Scalar(Scalar::Int(_)) => {}
                }
            }
            mir::Const::Ty(..) => {}
        }
        Ok(())
    }

    /// Inspect a `Runtime(PostCleanup)` or CTFE MIR body for any reference to
    /// an excluded trait or excluded local definition (direct calls, fn-item
    /// constants, `ReifyFnPointer`/`ClosureFnPointer`/`Unsize` coercions,
    /// `required_consts`, promoted bodies, local/constant types, and global
    /// allocations).
    pub(super) fn check_body_disjoint<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        body: &mir::Body<'tcx>,
    ) -> extract::Result<()> {
        if self.excluded_traits.is_empty() {
            return Ok(());
        }
        let mut seen_promoted = HashSet::new();
        self.check_body_disjoint_inner(tcx, typing_env, body, &mut seen_promoted)
    }

    pub(super) fn check_body_disjoint_inner<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        body: &mir::Body<'tcx>,
        seen_promoted: &mut HashSet<(DefId, mir::Promoted)>,
    ) -> extract::Result<()> {
        for decl in body.local_decls.iter() {
            self.check_ty_mentions(tcx, typing_env, decl.ty, "MIR local declaration")?;
        }
        if let Some(req_consts) = body.required_consts.as_deref() {
            for const_op in req_consts {
                self.check_mir_const(
                    tcx,
                    typing_env,
                    const_op.const_,
                    seen_promoted,
                    "MIR required_consts",
                )?;
            }
        }
        struct DisjointVisitor<'a, 'tcx> {
            index: &'a ExclusionIndex,
            tcx: TyCtxt<'tcx>,
            typing_env: TypingEnv<'tcx>,
            body: &'a mir::Body<'tcx>,
            seen_promoted: &'a mut HashSet<(DefId, mir::Promoted)>,
            violation: Option<String>,
        }
        impl<'tcx> DisjointVisitor<'_, 'tcx> {
            fn record(&mut self, res: extract::Result<()>) {
                if self.violation.is_none()
                    && let Err(msg) = res
                {
                    self.violation = Some(msg);
                }
            }
        }
        impl<'tcx> MirVisitor<'tcx> for DisjointVisitor<'_, 'tcx> {
            fn visit_terminator(
                &mut self,
                terminator: &mir::Terminator<'tcx>,
                location: mir::Location,
            ) {
                if self.violation.is_some() {
                    return;
                }
                match &terminator.kind {
                    mir::TerminatorKind::Call { func, .. }
                    | mir::TerminatorKind::TailCall { func, .. } => {
                        let fn_ty = func.ty(self.body, self.tcx);
                        let res = self.index.check_fn_ty(
                            self.tcx,
                            self.typing_env,
                            fn_ty,
                            "direct call",
                        );
                        self.record(res);
                        if let ty::FnDef(callee_did, callee_args) = *fn_ty.kind()
                            && matches!(
                                extract::core_def_path(self.tcx, callee_did).as_deref(),
                                Some("core::mem::drop" | "core::ptr::drop_in_place")
                            )
                        {
                            for drop_arg_ty in callee_args.types() {
                                let res = self.index.check_drop_ty(
                                    self.tcx,
                                    self.typing_env,
                                    drop_arg_ty,
                                    "direct drop call",
                                );
                                self.record(res);
                            }
                        }
                    }
                    mir::TerminatorKind::Drop { place, .. } => {
                        let drop_ty = place.ty(self.body, self.tcx).ty;
                        let res = self.index.check_drop_ty(
                            self.tcx,
                            self.typing_env,
                            drop_ty,
                            "drop terminator",
                        );
                        self.record(res);
                    }
                    mir::TerminatorKind::InlineAsm { operands, .. } => {
                        for op in operands {
                            if let mir::InlineAsmOperand::SymFn { value } = op {
                                let res = self.index.check_fn_ty(
                                    self.tcx,
                                    self.typing_env,
                                    value.const_.ty(),
                                    "inline asm sym fn",
                                );
                                self.record(res);
                            }
                        }
                    }
                    _ => {}
                }
                self.super_terminator(terminator, location);
            }

            fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
                if self.violation.is_some() {
                    return;
                }
                match rvalue {
                    mir::Rvalue::Cast(
                        mir::CastKind::PointerCoercion(PointerCoercion::Unsize, _),
                        operand,
                        target_ty,
                    ) => {
                        let source_ty = operand.ty(self.body, self.tcx);
                        let res = self.index.check_unsize_cast(
                            self.tcx,
                            self.typing_env,
                            source_ty,
                            *target_ty,
                            "Unsize coercion",
                        );
                        self.record(res);
                    }
                    mir::Rvalue::Cast(
                        mir::CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(_), _),
                        operand,
                        _,
                    ) => {
                        let fn_ty = operand.ty(self.body, self.tcx);
                        let res = self.index.check_fn_ty(
                            self.tcx,
                            self.typing_env,
                            fn_ty,
                            "reify-to-fn-ptr cast",
                        );
                        self.record(res);
                    }
                    mir::Rvalue::Cast(
                        mir::CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(_), _),
                        operand,
                        _,
                    ) => {
                        let closure_ty = operand.ty(self.body, self.tcx);
                        let res = self.index.check_fn_ty(
                            self.tcx,
                            self.typing_env,
                            closure_ty,
                            "closure-to-fn-ptr cast",
                        );
                        self.record(res);
                    }
                    _ => {}
                }
                self.super_rvalue(rvalue, location);
            }

            fn visit_const_operand(
                &mut self,
                constant: &mir::ConstOperand<'tcx>,
                location: mir::Location,
            ) {
                if self.violation.is_some() {
                    return;
                }
                let res = self.index.check_mir_const(
                    self.tcx,
                    self.typing_env,
                    constant.const_,
                    self.seen_promoted,
                    "MIR constant",
                );
                self.record(res);
                self.super_const_operand(constant, location);
            }
        }
        let mut visitor = DisjointVisitor {
            index: self,
            tcx,
            typing_env,
            body,
            seen_promoted,
            violation: None,
        };
        visitor.visit_body(body);
        if let Some(msg) = visitor.violation {
            return Err(msg);
        }
        Ok(())
    }

    /// Inspect `tcx.optimized_mir(def).mentioned_items` after all
    /// `Runtime(PostCleanup)` bodies have been extracted so `optimized_mir`
    /// never steals a body prematurely.
    ///
    /// `rustc_mir_transform::mentioned_items::MentionedItems` runs inside
    /// `inner_optimized_mir` ("Before doing anything, remember which items are
    /// being mentioned so that the set of items visited does not depend on the
    /// optimization level") and populates `Body::mentioned_items` with
    /// `MentionedItem::{Fn, Drop, UnsizeCast, Closure}`. Keep the match
    /// exhaustive and fail closed if `mentioned_items` is `None`.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L189-L202
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L273-L285
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/lib.rs#L802-L805
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/mentioned_items.rs#L35-L120
    ///
    /// For an `instance` of a generic `def`, each mentioned item is first
    /// instantiated with the instance's arguments, as `rustc`'s
    /// monomorphization collector does with `mentioned_items`, so the checks
    /// see the concrete types the instance runs with.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1355-L1362
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L691-L702
    pub(super) fn check_mentioned_items<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def: LocalDefId,
        instance: Option<ty::Instance<'tcx>>,
        typing_env: TypingEnv<'tcx>,
    ) -> extract::Result<()> {
        if self.excluded_traits.is_empty() {
            return Ok(());
        }
        let opt_body = tcx.optimized_mir(def.to_def_id());
        let Some(mentioned) = opt_body.mentioned_items.as_deref() else {
            return Err("MIR mentioned_items unavailable for exclusion disjointness check".into());
        };
        let concrete = |t: ty::Ty<'tcx>| -> extract::Result<ty::Ty<'tcx>> {
            match instance {
                None => Ok(t),
                Some(instance) => instance
                    .try_instantiate_mir_and_normalize_erasing_regions(
                        tcx,
                        typing_env,
                        ty::EarlyBinder::bind(t),
                    )
                    .map_err(|_| {
                        format!(
                            "failed to instantiate MIR mentioned item `{t}` for `{}`",
                            tcx.def_path_str_with_args(instance.def_id(), instance.args)
                        )
                    }),
            }
        };
        for item in mentioned {
            match item.node {
                mir::MentionedItem::Fn(fn_ty) => {
                    self.check_fn_ty(tcx, typing_env, concrete(fn_ty)?, "MIR mentioned_items::Fn")?;
                }
                mir::MentionedItem::Drop(drop_ty) => {
                    self.check_drop_ty(
                        tcx,
                        typing_env,
                        concrete(drop_ty)?,
                        "MIR mentioned_items::Drop",
                    )?;
                }
                mir::MentionedItem::UnsizeCast { source_ty, target_ty } => {
                    self.check_unsize_cast(
                        tcx,
                        typing_env,
                        concrete(source_ty)?,
                        concrete(target_ty)?,
                        "MIR mentioned_items::UnsizeCast",
                    )?;
                }
                mir::MentionedItem::Closure(closure_ty) => {
                    self.check_fn_ty(
                        tcx,
                        typing_env,
                        concrete(closure_ty)?,
                        "MIR mentioned_items::Closure",
                    )?;
                }
            }
        }
        Ok(())
    }
}

pub(super) fn admit_const_item(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    is_assoc: bool,
    is_type_const: bool,
    has_body: bool,
    exclusion_index: &ExclusionIndex,
    crate_facts: &tripwires::CrateFacts<'_>,
) -> extract::Result<()> {
    let kind_label = if is_assoc { "AssocConst" } else { "Const" };
    let context = format!(
        "whole-crate obligation is unsupported: {kind_label} {{ is_type_const: {is_type_const} }}"
    );
    if is_type_const {
        return Err(context);
    }
    check_non_callable_attrs(tcx, def, ExtraAttr::None, &context)?;
    if !has_body {
        if is_assoc && tcx.def_kind(tcx.local_parent(def)) == DefKind::Trait {
            return admit_safe_trait(tcx, tcx.local_parent(def));
        }
        return Err(format!("{context} (missing constant body)"));
    }
    if tcx.generics_of(def).count() != 0 {
        return Err(format!(
            "{context} (generic constants require quantified instantiation obligations)"
        ));
    }
    let raw_ty = tcx.type_of(def).instantiate_identity();
    let ty = tcx
        .try_normalize_erasing_regions(TypingEnv::fully_monomorphized(), raw_ty)
        .map_err(|_| format!("{context}: failed to normalize constant type"))?;
    if ty.has_non_region_param() || ty.has_non_region_infer() || ty.references_error() {
        return Err(format!("{context}: generic or erroneous constant type {ty:?}"));
    }
    const_ty_is_pure_value(tcx, ty, &context)?;
    check_const_hir_safety(tcx, def, false, &context)?;
    let ctfe_mir = tcx.mir_for_ctfe(def.to_def_id());
    if ctfe_mir.tainted_by_errors.is_some() {
        return Err(format!("{context}: constant MIR tainted by compiler errors"));
    }
    let def_path = extract::canonical_def_path(tcx, def);
    tripwires::check_mir_body(crate_facts, &def_path, ctfe_mir)?;
    exclusion_index
        .check_body_disjoint(tcx, TypingEnv::fully_monomorphized(), ctfe_mir)
        .map_err(|reason| format!("{context}: {reason}"))?;
    let val = tcx
        .const_eval_poly(def.to_def_id())
        .map_err(|err| format!("{context}: constant failed CTFE: {err:?}"))?;
    check_const_value_pure(tcx, ty, val, &context)
}

/// Admit pure scalar `AnonConst` items (literal/arithmetic array lengths,
/// repeat counts, and explicit enum discriminants) while rejecting `GCE`/`GCA`
/// const-generics, `unsafe` blocks, calls, nested items, external references,
/// and generic-dependent constants.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/collect/generics_of.rs#L97-L104
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/interpret/queries.rs#L15-L29
pub(super) fn admit_anon_const(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    has_body: bool,
    exclusion_index: &ExclusionIndex,
    crate_facts: &tripwires::CrateFacts<'_>,
) -> extract::Result<()> {
    let context = "whole-crate obligation is unsupported: AnonConst";
    if !has_body {
        return Err(format!("{context} (missing body)"));
    }
    if matches!(
        tcx.anon_const_kind(def.to_def_id()),
        ty::AnonConstKind::GCE | ty::AnonConstKind::GCA
    ) {
        return Err(format!("{context} (generic const expr/arg)"));
    }
    check_non_callable_attrs(tcx, def, ExtraAttr::None, context)?;
    check_const_hir_safety(tcx, def, true, context)?;
    let raw_ty = tcx.type_of(def).instantiate_identity();
    let ty = tcx
        .try_normalize_erasing_regions(TypingEnv::fully_monomorphized(), raw_ty)
        .map_err(|_| format!("{context}: failed to normalize type"))?;
    if !matches!(ty.kind(), ty::Int(_) | ty::Uint(_) | ty::Bool | ty::Char) {
        return Err(format!("{context}: unsupported scalar type {ty:?}"));
    }
    let ctfe_mir = tcx.mir_for_ctfe(def.to_def_id());
    if ctfe_mir.tainted_by_errors.is_some() {
        return Err(format!("{context}: MIR tainted by compiler errors"));
    }
    let def_path = extract::canonical_def_path(tcx, def);
    tripwires::check_mir_body(crate_facts, &def_path, ctfe_mir)?;
    exclusion_index
        .check_body_disjoint(tcx, TypingEnv::fully_monomorphized(), ctfe_mir)
        .map_err(|reason| format!("{context}: {reason}"))?;
    for block in ctfe_mir.basic_blocks.iter() {
        let Some(term) = &block.terminator else {
            return Err(format!("{context}: missing terminator in CTFE MIR"));
        };
        if matches!(
            term.kind,
            mir::TerminatorKind::Call { .. }
                | mir::TerminatorKind::TailCall { .. }
                | mir::TerminatorKind::Drop { .. }
                | mir::TerminatorKind::InlineAsm { .. }
                | mir::TerminatorKind::Yield { .. }
                | mir::TerminatorKind::CoroutineDrop
        ) {
            return Err(format!("{context}: unsupported CTFE MIR terminator {:?}", term.kind));
        }
    }
    let val = tcx
        .const_eval_poly(def.to_def_id())
        .map_err(|err| format!("{context}: failed CTFE: {err:?}"))?;
    if val.try_to_scalar_int().is_none() {
        return Err(format!("{context}: expected concrete scalar integer constant"));
    }
    Ok(())
}

/// Return `true` when `item` is an `#[anneal::assume_stub(...)]` tool
/// attribute.
pub(super) fn is_anneal_assume_stub_attr(item: &hir::AttrItem) -> bool {
    let segments = item.path.segments.as_ref();
    segments.len() == 2
        && segments[0].as_str() == "anneal"
        && segments[1].as_str() == "assume_stub"
}

/// Resolve `def` to its `HirId` without panicking on synthetic
/// `MaybeOwner::Phantom` definitions (such as RPIT opaque-type lifetime
/// parameters `{opaque#0}::'a`), mirroring `rustc_middle/src/hir/map.rs`
/// lines 107-113 and `rustc_middle/src/hir/mod.rs` lines 489-500
/// (`rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`).
pub(super) fn opt_local_hir_id(tcx: TyCtxt<'_>, def: LocalDefId) -> Option<hir::HirId> {
    match tcx.hir_crate(()).owner(tcx, def) {
        hir::MaybeOwner::Owner(_) => Some(hir::HirId::make_owner(def)),
        hir::MaybeOwner::NonOwner(hir_id) => Some(hir_id),
        hir::MaybeOwner::Phantom => None,
    }
}

/// Parse and validate any `#[anneal::assume_stub(reason = "...")]` HIR tool
/// attribute attached to `def`.
///
/// Fails closed on duplicate attributes, missing or non-parenthesized
/// arguments, wrong or extra keys, non-string values, or empty/whitespace-only
/// reasons.
pub(super) fn parse_assume_stub_attr(tcx: TyCtxt<'_>, def: LocalDefId) -> extract::Result<Option<String>> {
    let Some(hir_id) = opt_local_hir_id(tcx, def) else {
        return Ok(None);
    };
    let mut found: Option<String> = None;
    for attr in tcx.hir_attrs(hir_id) {
        let hir::Attribute::Unparsed(item) = attr else {
            continue;
        };
        if !is_anneal_assume_stub_attr(item) {
            continue;
        }
        if found.is_some() {
            return Err("duplicate `#[anneal::assume_stub(...)]` attribute is unsupported".into());
        }
        let hir::AttrArgs::Delimited(delim) = &item.args else {
            return Err(
                "`#[anneal::assume_stub]` requires a non-empty `reason = \"...\"` argument".into(),
            );
        };
        if delim.delim != rustc_ast::token::Delimiter::Parenthesis {
            return Err(
                "`#[anneal::assume_stub]` requires parenthesized `reason = \"...\"`".into(),
            );
        }
        let Some(items) = attr.meta_item_list() else {
            return Err(
                "`#[anneal::assume_stub]` requires a non-empty `reason = \"...\"` argument".into(),
            );
        };
        if items.len() != 1 {
            return Err(
                "`#[anneal::assume_stub]` expects exactly one `reason = \"...\"` argument".into(),
            );
        }
        let Some(meta) = items[0].meta_item() else {
            return Err(
                "`#[anneal::assume_stub]` requires a non-empty `reason = \"...\"` argument".into(),
            );
        };
        let is_reason_key = meta.path.segments.len() == 1
            && meta.path.segments[0].ident.name.as_str() == "reason";
        if !is_reason_key {
            return Err(
                "`#[anneal::assume_stub]` requires a `reason = \"...\"` key-value argument".into(),
            );
        }
        let Some(reason_sym) = meta.value_str() else {
            return Err(
                "`#[anneal::assume_stub]` requires a string literal `reason = \"...\"`".into(),
            );
        };
        let reason = reason_sym.as_str();
        if reason.trim().is_empty() {
            return Err(
                "`#[anneal::assume_stub]` requires a non-empty `reason = \"...\"`".into(),
            );
        }
        if reason.chars().any(|c| {
            c.is_control()
                || matches!(
                    c,
                    '\u{AD}'
                        | '\u{61C}'
                        | '\u{180E}'
                        | '\u{200B}'..='\u{200F}'
                        | '\u{2028}'..='\u{202E}'
                        | '\u{2060}'..='\u{206F}'
                        | '\u{FEFF}'
                )
        }) {
            return Err(
                "`#[anneal::assume_stub]` reason must not contain control or formatting characters"
                    .into(),
            );
        }
        found = Some(reason.to_owned());
    }
    Ok(found)
}

/// Validate HIR attributes on an explicitly stubbed `Fn`, `AssocFn`, or
/// `ForeignMod` `extern` function item.
///
/// Admits `#[anneal::assume_stub(reason = "...")]`, `#[target_feature(...)]`,
/// admitted `#[inline]` modes, `#[cold]`, `#[optimize(...)]`, and benign
/// doc/lint/clippy/rustfmt attributes; fails closed on any other unmodeled
/// attribute.
pub(super) fn check_stub_hir_attrs(tcx: TyCtxt<'_>, def: LocalDefId) -> extract::Result<()> {
    let Some(hir_id) = opt_local_hir_id(tcx, def) else {
        return Err("stubbed item has no HIR node".into());
    };
    for attr in tcx.hir_attrs(hir_id) {
        match attr {
            hir::Attribute::Parsed(AttributeKind::Inline(inline, _))
                if inline_mode_admitted(inline) => {}
            hir::Attribute::Parsed(kind) => match kind {
                AttributeKind::AutomaticallyDerived
                | AttributeKind::CfgAttrTrace
                | AttributeKind::CfgTrace(_)
                | AttributeKind::Cold
                | AttributeKind::Deprecated { .. }
                | AttributeKind::Doc(_)
                | AttributeKind::DocComment { .. }
                | AttributeKind::DoNotRecommend
                | AttributeKind::MustUse { .. }
                | AttributeKind::OnConst { .. }
                | AttributeKind::OnMove { .. }
                | AttributeKind::OnUnimplemented { .. }
                | AttributeKind::OnUnknown { .. }
                | AttributeKind::OnUnmatchArgs { .. }
                | AttributeKind::Optimize(_, _)
                | AttributeKind::TargetFeature { .. } => {}
                other => {
                    return Err(format!(
                        "stubbed item: unmodeled attribute {other:?} is unsupported"
                    ));
                }
            },
            hir::Attribute::Unparsed(item) => {
                if is_anneal_assume_stub_attr(item) {
                    continue;
                }
                let segments = item.path.segments.as_ref();
                let is_lint_attr = segments.len() == 1
                    && matches!(
                        segments[0],
                        sym::allow | sym::warn | sym::deny | sym::forbid | sym::expect
                    );
                let is_tool_attr =
                    segments.len() >= 2 && matches!(segments[0].as_str(), "clippy" | "rustfmt");
                if !is_lint_attr && !is_tool_attr {
                    return Err(format!(
                        "stubbed item: unmodeled attribute `{}` is unsupported",
                        item.path
                    ));
                }
            }
        }
    }
    Ok(())
}

/// Whether `def` is eligible to be stubbed as an external declaration:
/// a local `Fn` or `AssocFn` with a body, or a `ForeignMod` `extern` `Fn`
/// declaration (bodyless `Fn` whose parent is `DefKind::ForeignMod`).
pub(super) fn is_stubbable_item(tcx: TyCtxt<'_>, def: LocalDefId, kind: DefKind, has_body: bool) -> bool {
    match kind {
        DefKind::Fn | DefKind::AssocFn if has_body => true,
        DefKind::Fn if !has_body => {
            tcx.opt_local_parent(def).is_some_and(|parent| tcx.def_kind(parent) == DefKind::ForeignMod)
        }
        _ => false,
    }
}

/// Index of all explicitly stubbed local items (via `#[anneal::assume_stub]` or
/// `--assume-stub <def_path>`).
#[derive(Default)]
pub(super) struct StubIndex {
    pub(super) reasons: HashMap<LocalDefId, String>,
    pub(super) matched_paths: HashMap<LocalDefId, String>,
}

impl StubIndex {
    pub(super) fn is_stubbed(&self, def: LocalDefId) -> bool {
        self.reasons.contains_key(&def)
    }

    pub(super) fn reason(&self, def: LocalDefId) -> Option<&str> {
        self.reasons.get(&def).map(String::as_str)
    }

    pub(super) fn explicit_cli_path(&self, def: LocalDefId) -> Option<&str> {
        self.matched_paths.get(&def).map(String::as_str)
    }

    /// Return the path recorded in `configuration.assumed_stubs` and
    /// `manifest.census` for a stubbed item: the exact matched CLI
    /// `--assume-stub` selector (preserving unambiguous untrimmed visible-path
    /// parity with `cargo-anneal` and `anneal-spec-obligations`), the untrimmed
    /// visible path when an attribute-only `AssocFn` stub shares an `Impl` or
    /// `Trait` owner in `visible_owners`, or `extract::canonical_def_path`.
    pub(super) fn emitted_path_with_visible_owners(
        &self,
        tcx: TyCtxt<'_>,
        def: LocalDefId,
        visible_owners: &HashSet<LocalDefId>,
    ) -> String {
        if let Some(matched) = self.matched_paths.get(&def) {
            return matched.clone();
        }
        if matches!(tcx.def_kind(def), DefKind::AssocFn)
            && tcx.opt_local_parent(def).is_some_and(|p| visible_owners.contains(&p))
        {
            return extract::untrimmed_visible_def_path(tcx, def);
        }
        extract::canonical_def_path(tcx, def)
    }

    /// Return all stubbed item paths (sorted and deduplicated), covering both
    /// `--assume-stub` CLI arguments and
    /// `#[anneal::assume_stub(reason = "...")]` attributes.
    pub(super) fn sorted_paths_with_visible_owners(
        &self,
        tcx: TyCtxt<'_>,
        visible_owners: &HashSet<LocalDefId>,
    ) -> Vec<String> {
        let paths: BTreeSet<String> = self
            .reasons
            .keys()
            .map(|&def| self.emitted_path_with_visible_owners(tcx, def, visible_owners))
            .collect();
        paths.into_iter().collect()
    }

    /// Return `true` when `def` is a body-internal compiler-synthesized child
    /// (`Closure`, `AnonConst`, or `InlineConst`) nested strictly inside a
    /// stubbed function's skipped `hir::Body` expression (NOT in the function's
    /// signature, such as array-length `AnonConst`s in parameter/return types),
    /// without crossing any crate-wide or link-time escape hatch (`GlobalAsm`,
    /// `ForeignMod`, `ForeignTy`, `Impl`, `Static`, `Trait`, `Macro`, or
    /// another `Fn`/`AssocFn`).
    pub(super) fn is_body_internal_child(&self, tcx: TyCtxt<'_>, def: LocalDefId, kind: DefKind) -> bool {
        if !matches!(kind, DefKind::Closure | DefKind::AnonConst | DefKind::InlineConst) {
            return false;
        }
        let Some(def_hir_id) = opt_local_hir_id(tcx, def) else {
            return false;
        };
        let mut stub_parent = None;
        let mut cur = tcx.opt_local_parent(def);
        while let Some(parent) = cur {
            if self.is_stubbed(parent) {
                stub_parent = Some(parent);
                break;
            }
            match tcx.def_kind(parent) {
                DefKind::Closure | DefKind::AnonConst | DefKind::InlineConst => {
                    cur = tcx.opt_local_parent(parent);
                }
                _ => return false,
            }
        }
        let Some(parent) = stub_parent else {
            return false;
        };
        let Some(parent_hir_id) = opt_local_hir_id(tcx, parent) else {
            return false;
        };
        let Some(body_id) = tcx.hir_node(parent_hir_id).body_id() else {
            return false;
        };
        let body_val_id = tcx.hir_body(body_id).value.hir_id;
        let mut cur_hir = def_hir_id;
        while cur_hir != parent_hir_id {
            if cur_hir == body_val_id {
                return true;
            }
            let next = tcx.parent_hir_id(cur_hir);
            if next == cur_hir {
                return false;
            }
            cur_hir = next;
        }
        false
    }
}

pub(super) fn build_stub_index(
    tcx: TyCtxt<'_>,
    body_owners: &BTreeSet<u32>,
    cli_stubs: &BTreeSet<String>,
    exclusion_index: &ExclusionIndex,
) -> Result<StubIndex, Failure> {
    for stub in cli_stubs {
        if let Some(ext) = extract::shadowed_external_crate_prefix(tcx, stub) {
            return Err(Failure::unsupported(format!(
                "--assume-stub path `{stub}` is ambiguous: leading segment `{ext}` names an \
                 external crate"
            )));
        }
    }
    let mut index = StubIndex::default();
    let mut matched_cli = BTreeSet::new();
    let mut cli_ineligible: BTreeMap<String, Vec<(u32, DefKind)>> = BTreeMap::new();
    let mut collisions = CallableCollisionIndex::default();
    for stub in cli_stubs {
        collisions.mark_selector_checked(stub);
    }
    let mut errors = Vec::new();
    for def in tcx.iter_local_def_id() {
        let kind = tcx.def_kind(def);
        if kind == (DefKind::Impl { of_trait: true }) {
            collisions.record_trait_impl(tcx, def);
        }
        let canon = extract::canonical_def_path(tcx, def);
        let visible = extract::untrimmed_visible_def_path(tcx, def);
        if callable(kind) {
            collisions.record_def_with_paths(tcx, def, &canon, &visible);
        }
        let has_body = body_owners.contains(&def.local_def_index.as_u32());
        let eligible = is_stubbable_item(tcx, def, kind, has_body);
        let attr_reason = match parse_assume_stub_attr(tcx, def) {
            Ok(reason) => reason,
            Err(reason) => {
                errors.push(ir::Unsupported {
                    def_id: def.local_def_index.as_u32(),
                    path: canon,
                    reason,
                });
                continue;
            }
        };
        let matched_canon = cli_stubs.contains(&canon) && !matches!(kind, DefKind::Field);
        let matched_visible =
            visible != canon && cli_stubs.contains(&visible) && !matches!(kind, DefKind::Field);
        if matched_canon && matched_visible {
            return Err(Failure::unsupported(format!(
                "duplicate --assume-stub selector: `{canon}` and `{visible}` name the same \
                 definition"
            )));
        }
        let cli_matched_path = if matched_canon {
            Some(canon.as_str())
        } else if matched_visible {
            Some(visible.as_str())
        } else {
            None
        };
        if attr_reason.is_none() && cli_matched_path.is_none() {
            continue;
        }
        if !eligible {
            if attr_reason.is_some() {
                errors.push(ir::Unsupported {
                    def_id: def.local_def_index.as_u32(),
                    path: canon,
                    reason: format!(
                        "#[anneal::assume_stub] is supported only on `Fn`, `AssocFn` \
                         (with a body), and `ForeignMod` `extern` function items, not {kind:?}"
                    ),
                });
            } else if let Some(matched_path) = cli_matched_path {
                // Defer CLI mismatch errors until after the full local scan so
                // a type- or module-namespace sibling (`struct`, `enum`, `mod`)
                // sharing a canonical path with a value-namespace `fn` does
                // not block stubbing the function.
                cli_ineligible
                    .entry(matched_path.to_owned())
                    .or_default()
                    .push((def.local_def_index.as_u32(), kind));
            }
            continue;
        }
        if let Some(matched_path) = cli_matched_path {
            matched_cli.insert(matched_path.to_owned());
            index.matched_paths.insert(def, matched_path.to_owned());
        }
        collisions.mark_def_checked_with_paths(tcx, def, &canon, &visible, true);
        if let Some(tr) = exclusion_index.excluded_for_local(def) {
            errors.push(ir::Unsupported {
                def_id: def.local_def_index.as_u32(),
                path: canon,
                reason: format!(
                    "item cannot be both stubbed and excluded by --exclude-trait `{}`",
                    tr.as_str()
                ),
            });
            continue;
        }
        let reason = attr_reason.unwrap_or_else(|| "--assume-stub".to_owned());
        index.reasons.insert(def, reason);
    }
    collisions.check()?;
    collisions.check_shadowed_external_crates(tcx)?;
    for (path, entries) in cli_ineligible {
        if matched_cli.contains(&path) {
            continue;
        }
        for (def_id, kind) in entries {
            errors.push(ir::Unsupported {
                def_id,
                path: path.clone(),
                reason: format!(
                    "--assume-stub is supported only on `Fn`, `AssocFn` (with a body), \
                     and `ForeignMod` `extern` function items, not {kind:?}"
                ),
            });
        }
    }
    if !errors.is_empty() {
        return Err(Failure::unsupported_items(errors));
    }
    if &matched_cli != cli_stubs {
        let missing: Vec<&String> = cli_stubs.difference(&matched_cli).collect();
        return Err(Failure::unsupported(format!(
            "--assume-stub paths matched zero stubbable items: {missing:?}"
        )));
    }
    Ok(index)
}

pub(super) fn whole_crate_item(
    tcx: TyCtxt<'_>,
    def: LocalDefId,
    has_body: bool,
    exclusion_index: &ExclusionIndex,
    stub_index: &StubIndex,
    crate_facts: &tripwires::CrateFacts<'_>,
) -> extract::Result<()> {
    let kind = tcx.def_kind(def);
    if stub_index.is_stubbed(def) {
        return check_stub_hir_attrs(tcx, def);
    }
    if stub_index.is_body_internal_child(tcx, def, kind) {
        return Ok(());
    }
    match kind {
        DefKind::Fn | DefKind::AssocFn if has_body => Ok(()),
        DefKind::ForeignMod => {
            check_non_callable_attrs(
                tcx,
                def,
                ExtraAttr::None,
                "whole-crate obligation is unsupported: ForeignMod",
            )?;
            let hir::ItemKind::ForeignMod { items, .. } = tcx.hir_expect_item(def).kind else {
                return Err("whole-crate obligation is unsupported: ForeignMod".into());
            };
            if items.is_empty() {
                return Err("empty ForeignMod block is unsupported".into());
            }
            for item_ref in items {
                let child = item_ref.owner_id.def_id;
                if tcx.def_kind(child) != DefKind::Fn {
                    return Err(format!(
                        "ForeignMod item `{}` of kind {:?} is unsupported",
                        extract::canonical_def_path(tcx, child),
                        tcx.def_kind(child)
                    ));
                }
                if !stub_index.is_stubbed(child) {
                    return Err(format!(
                        "unstubbed ForeignMod extern function `{}` is unsupported \
                         (use #[anneal::assume_stub(reason = \"...\")] or --assume-stub)",
                        extract::canonical_def_path(tcx, child)
                    ));
                }
            }
            Ok(())
        }
        DefKind::AssocFn => {
            let parent = tcx.local_parent(def);
            if tcx.def_kind(parent) != DefKind::Trait {
                return Err("whole-crate obligation is unsupported: AssocFn".into());
            }
            admit_safe_trait(tcx, parent)?;
            if let Some(intrinsic) = tcx.intrinsic(def) {
                return Err(format!(
                    "intrinsic `{}` is unsupported in trait declaration",
                    intrinsic.name
                ));
            }
            let sig = tcx.fn_sig(def).instantiate_identity().skip_binder();
            if sig.safety().is_unsafe() {
                return Err("unsafe trait method declarations are unsupported".into());
            }
            if sig.abi() != ExternAbi::Rust || sig.c_variadic() {
                return Err("only non-variadic Rust ABI functions are admitted".into());
            }
            extract::codegen_attrs(tcx, def)?;
            check_non_callable_attrs(
                tcx,
                def,
                ExtraAttr::Inline,
                "whole-crate obligation is unsupported: AssocFn",
            )
        }
        DefKind::Trait => admit_safe_trait(tcx, def),
        DefKind::Impl { of_trait } => admit_safe_impl(tcx, def, of_trait),
        DefKind::Const { is_type_const } => {
            admit_const_item(tcx, def, false, is_type_const, has_body, exclusion_index, crate_facts)
        }
        DefKind::AssocConst { is_type_const } => {
            admit_const_item(tcx, def, true, is_type_const, has_body, exclusion_index, crate_facts)
        }
        DefKind::AnonConst => admit_anon_const(tcx, def, has_body, exclusion_index, crate_facts),
        // `instantiate_identity` "Makes the identity replacement
        // `T0 => T0, ..., TN => TN`", so a generic enum keeps its own
        // parameters and `extract::ty` refuses it. The enum's own type has no
        // projection for normalization to resolve.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/binder.rs#L665-L673
        DefKind::Enum => {
            extract::ty(tcx, tcx.type_of(def).instantiate_identity().skip_norm_wip()).map(|_| ())
        }
        // As for `Enum`, `instantiate_identity` keeps a generic struct's own
        // parameters, so `extract::ty` refuses it, as it refuses structs
        // with `Drop`, unsafe or interior-mutable fields, unmodeled
        // representations, and unsupported (including recursive) fields.
        DefKind::Struct => {
            check_non_callable_attrs(
                tcx,
                def,
                ExtraAttr::Repr,
                "whole-crate obligation is unsupported: Struct",
            )?;
            extract::ty(tcx, tcx.type_of(def).instantiate_identity().skip_norm_wip()).map(|_| ())
        }
        // `Ctor` "Refers to the struct or enum variant's constructor"; a
        // function-like struct constructor builds exactly the struct's
        // aggregate, so it is admitted with its struct.
        // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/def.rs#L99-L205
        DefKind::Ctor(CtorOf::Struct, CtorKind::Fn) => {
            let parent = tcx.local_parent(def);
            if tcx.def_kind(parent) != DefKind::Struct {
                return Err("whole-crate obligation is unsupported: Ctor".into());
            }
            whole_crate_item(tcx, parent, false, exclusion_index, stub_index, crate_facts)
        }
        other => Err(format!("whole-crate obligation is unsupported: {other:?}")),
    }
}

/// Verify that every emitted or whole-crate-admitted nominal `kind` id
/// (`EnumTy.id` or `StructLayout.id`) maps to a unique local definition of
/// that kind in the compiled crate.
pub(super) fn check_admitted_nominal_collisions(
    tcx: TyCtxt<'_>,
    kind: &str,
    all_local_defs: &BTreeMap<u32, Vec<LocalDefId>>,
    admitted_ids: &BTreeSet<u32>,
) -> Result<(), Failure> {
    for &id in admitted_ids {
        let Some(defs) = all_local_defs.get(&id) else {
            return Err(Failure::tool(format!(
                "captured {kind} id {id} has no matching local {kind} definition"
            )));
        };
        if defs.len() > 1 {
            return Err(Failure::unsupported(format!(
                "{kind} identity collision: {} and {} share id {id}",
                tcx.def_path_str(defs[0]),
                tcx.def_path_str(defs[1]),
            )));
        }
    }
    Ok(())
}

/// Return all implemented trait `DefId`s for local trait `impl` blocks
/// enclosing `def` at any ancestor depth (covering both direct `AssocFn`
/// methods and nested `DefKind::Fn` helpers defined inside impl methods).
pub(super) fn enclosing_impl_traits(tcx: TyCtxt<'_>, def: LocalDefId) -> Vec<DefId> {
    let mut traits = Vec::new();
    let mut cur = Some(def);
    while let Some(anc) = cur {
        if tcx.def_kind(anc) == (DefKind::Impl { of_trait: true }) {
            let trait_did =
                tcx.impl_trait_header(anc).trait_ref.instantiate_identity().skip_norm_wip().def_id;
            traits.push(trait_did);
        }
        cur = tcx.opt_local_parent(anc);
    }
    traits
}

/// Fail closed whenever any checked canonical path maps to more than one
/// distinct local callable definition (`DefKind::Fn` or `DefKind::AssocFn`).
// FIXME: Interim band-aid guarding against canonical path-printing collisions
// (for example, crate-local modules shadowing an external sysroot trait path
// once visible-reexport aliasing is disabled, or alpha-renamed generic and
// lifetime impl parameters) until capture migrates to crate-qualified
// structural `DefId` identities.
pub(super) fn check_callable_path_collisions(
    all_callable_paths: &BTreeMap<String, BTreeSet<u32>>,
    checked_paths: &BTreeSet<String>,
) -> Result<(), Failure> {
    for path in checked_paths {
        if let Some(defs) = all_callable_paths.get(path)
            && defs.len() > 1
        {
            let ids: Vec<u32> = defs.iter().copied().collect();
            return Err(Failure::unsupported(format!(
                "canonical path collision: distinct local callable definitions {ids:?} share \
                 canonical path `{path}`"
            )));
        }
    }
    Ok(())
}

/// Fail closed whenever any checked trait-impl callable implements a trait
/// whose canonical path collides with a distinct trait implemented elsewhere
/// in the crate (for example `::core::cmp::PartialEq` vs local
/// `crate::core::cmp::PartialEq`, even when one impl is generic and the other
/// is concrete).
// FIXME: Interim band-aid guarding against distinct traits sharing a canonical
// path across generic and concrete local impls until capture migrates to
// crate-qualified structural `DefId` identities.
pub(super) fn check_trait_path_collisions(
    all_trait_paths: &BTreeMap<String, BTreeSet<(u32, u32)>>,
    checked_trait_paths: &BTreeSet<String>,
) -> Result<(), Failure> {
    for path in checked_trait_paths {
        if let Some(traits) = all_trait_paths.get(path)
            && traits.len() > 1
        {
            return Err(Failure::unsupported(format!(
                "canonical path collision: distinct traits share canonical path `{path}`"
            )));
        }
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct CallableCollisionIndex {
    pub(super) callable_paths: BTreeMap<String, BTreeSet<u32>>,
    pub(super) alpha_callable_paths: BTreeMap<String, BTreeSet<u32>>,
    pub(super) impl_trait_paths: BTreeMap<String, BTreeSet<(u32, u32)>>,
    pub(super) checked_paths: BTreeSet<String>,
    pub(super) checked_alpha_paths: BTreeSet<String>,
    pub(super) checked_trait_paths: BTreeSet<String>,
    pub(super) checked_explicit_defs: BTreeMap<u32, LocalDefId>,
    pub(super) checked_impl_header_defs: BTreeMap<u32, LocalDefId>,
}

impl CallableCollisionIndex {
    pub(super) fn mark_selector_checked(&mut self, selector: &str) {
        self.checked_paths.insert(selector.to_owned());
    }

    pub(super) fn record_trait_did(&mut self, tcx: TyCtxt<'_>, trait_did: DefId) {
        let key = (trait_did.krate.as_u32(), trait_did.index.as_u32());
        let canon = extract::canonical_def_path(tcx, trait_did);
        let visible = extract::untrimmed_visible_def_path(tcx, trait_did);
        self.impl_trait_paths.entry(canon.clone()).or_default().insert(key);
        if visible != canon {
            self.impl_trait_paths.entry(visible).or_default().insert(key);
        }
    }

    pub(super) fn record_trait_impl(&mut self, tcx: TyCtxt<'_>, impl_def: LocalDefId) {
        if tcx.def_kind(impl_def) == (DefKind::Impl { of_trait: true }) {
            let trait_did = tcx
                .impl_trait_header(impl_def)
                .trait_ref
                .instantiate_identity()
                .skip_norm_wip()
                .def_id;
            self.record_trait_did(tcx, trait_did);
        }
    }

    pub(super) fn record_def_with_paths(
        &mut self,
        tcx: TyCtxt<'_>,
        def: LocalDefId,
        canon: &str,
        visible: &str,
    ) {
        let key = def.local_def_index.as_u32();
        self.callable_paths.entry(canon.to_owned()).or_default().insert(key);
        if visible != canon {
            self.callable_paths.entry(visible.to_owned()).or_default().insert(key);
        }
        let (alpha_canon, alpha_visible) = extract::alpha_normalized_def_paths(tcx, def);
        self.alpha_callable_paths.entry(alpha_canon.clone()).or_default().insert(key);
        if alpha_visible != alpha_canon {
            self.alpha_callable_paths.entry(alpha_visible).or_default().insert(key);
        }
        for trait_did in enclosing_impl_traits(tcx, def) {
            self.record_trait_did(tcx, trait_did);
        }
    }

    pub(super) fn mark_def_checked_with_paths(
        &mut self,
        tcx: TyCtxt<'_>,
        def: LocalDefId,
        canon: &str,
        visible: &str,
        is_explicit_target: bool,
    ) {
        self.checked_paths.insert(canon.to_owned());
        if visible != canon {
            self.checked_paths.insert(visible.to_owned());
        }
        let (alpha_canon, alpha_visible) = extract::alpha_normalized_def_paths(tcx, def);
        self.checked_alpha_paths.insert(alpha_canon.clone());
        if alpha_visible != alpha_canon {
            self.checked_alpha_paths.insert(alpha_visible);
        }
        for trait_did in enclosing_impl_traits(tcx, def) {
            let trait_canon = extract::canonical_def_path(tcx, trait_did);
            let trait_visible = extract::untrimmed_visible_def_path(tcx, trait_did);
            self.checked_trait_paths.insert(trait_canon.clone());
            if trait_visible != trait_canon {
                self.checked_trait_paths.insert(trait_visible);
            }
        }
        let key = def.local_def_index.as_u32();
        if is_explicit_target {
            self.checked_explicit_defs.insert(key, def);
        }
        self.checked_impl_header_defs.insert(key, def);
    }

    pub(super) fn mark_impl_checked(&mut self, tcx: TyCtxt<'_>, impl_def: LocalDefId) {
        if let DefKind::Impl { of_trait } = tcx.def_kind(impl_def) {
            if of_trait {
                let trait_did = tcx
                    .impl_trait_header(impl_def)
                    .trait_ref
                    .instantiate_identity()
                    .skip_norm_wip()
                    .def_id;
                let trait_canon = extract::canonical_def_path(tcx, trait_did);
                let trait_visible = extract::untrimmed_visible_def_path(tcx, trait_did);
                self.checked_trait_paths.insert(trait_canon.clone());
                if trait_visible != trait_canon {
                    self.checked_trait_paths.insert(trait_visible);
                }
            }
            self.checked_impl_header_defs.insert(impl_def.local_def_index.as_u32(), impl_def);
        }
    }

    pub(super) fn record_and_mark_callee(&mut self, tcx: TyCtxt<'_>, def: LocalDefId) {
        let canon = extract::canonical_def_path(tcx, def);
        let visible = extract::untrimmed_visible_def_path(tcx, def);
        let kind = tcx.def_kind(def);
        if callable(kind) {
            self.record_def_with_paths(tcx, def, &canon, &visible);
        }
        self.mark_def_checked_with_paths(tcx, def, &canon, &visible, true);
    }

    pub(super) fn record_and_mark_instance(&mut self, tcx: TyCtxt<'_>, def: LocalDefId, inst_path: &str) {
        let canon = extract::canonical_def_path(tcx, def);
        let visible = extract::untrimmed_visible_def_path(tcx, def);
        if callable(tcx.def_kind(def)) {
            self.record_def_with_paths(tcx, def, &canon, &visible);
        }
        self.mark_def_checked_with_paths(tcx, def, &canon, &visible, true);
        let key = def.local_def_index.as_u32();
        self.callable_paths.entry(inst_path.to_owned()).or_default().insert(key);
        self.checked_paths.insert(inst_path.to_owned());
        // Match concrete and lifetime-erased local impls (`impl_fn::...`) and
        // same-owner callables against the monomorphized `inst_path`, without
        // collapsing trait declarations with blanket impls.
        let owner_tag = extract::alpha_callable_owner_tag(tcx, def);
        let own_key = format!("{owner_tag}::{inst_path}");
        self.alpha_callable_paths.entry(own_key.clone()).or_default().insert(key);
        self.checked_alpha_paths.insert(own_key);
        if inst_path.starts_with('<') && owner_tag != "impl_fn" {
            let impl_key = format!("impl_fn::{inst_path}");
            self.alpha_callable_paths.entry(impl_key.clone()).or_default().insert(key);
            self.checked_alpha_paths.insert(impl_key);
        }
    }

    pub(super) fn check(&self) -> Result<(), Failure> {
        check_callable_path_collisions(&self.callable_paths, &self.checked_paths)?;
        check_callable_path_collisions(&self.alpha_callable_paths, &self.checked_alpha_paths)?;
        check_trait_path_collisions(&self.impl_trait_paths, &self.checked_trait_paths)
    }

    pub(super) fn check_shadowed_external_crates(&self, tcx: TyCtxt<'_>) -> Result<(), Failure> {
        for &def in self.checked_explicit_defs.values() {
            if let Some(ext) = extract::local_def_shadowed_external_crate(tcx, def) {
                return Err(Failure::unsupported(format!(
                    "external crate shadowing: local callable `{}` resides under crate-local \
                     item or module `{ext}` shadowing an external crate",
                    extract::canonical_def_path(tcx, def)
                )));
            }
        }
        for &def in self.checked_impl_header_defs.values() {
            if let Some((ext, shadowed)) = extract::find_shadowed_impl_header_component(tcx, def) {
                return Err(Failure::unsupported(format!(
                    "external crate shadowing: impl item `{}` references crate-local \
                     `{shadowed}` shadowing external crate `{ext}`",
                    extract::canonical_def_path(tcx, def)
                )));
            }
        }
        Ok(())
    }
}
