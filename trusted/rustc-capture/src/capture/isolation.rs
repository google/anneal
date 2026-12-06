// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::ops::ControlFlow;

use rustc_hir as hir;
use rustc_hir::attrs::AttributeKind;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::intravisit;
use rustc_infer::infer::TyCtxtInferExt;
use rustc_infer::traits::{Obligation, ObligationCause};
use rustc_middle::mir;
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar};
use rustc_middle::mir::visit::Visitor as MirVisitor;
use rustc_middle::traits::ImplSource;
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{
    self, TyCtxt, TypeFoldable, TypeFolder, TypeSuperFoldable, TypeVisitableExt, TypingEnv,
    VtblEntry,
};
use rustc_span::Span;
use rustc_span::def_id::{CRATE_DEF_ID, CrateNum, DefId, LocalDefId};
use rustc_span::hygiene::{ExpnId, ExpnKind};
use rustc_trait_selection::traits::{ObligationCtxt, SelectionContext};

use crate::{Failure, ctfe, extract};

use super::scope::{
    MAX_STRUCTURAL_TY_WALK_DEPTH, MAX_STRUCTURAL_TY_WALK_VISITED, normalize_structural_field_ty,
    opt_local_hir_id,
};
/// Per-walk visited sets for [`SelectedIsolationCheck`]. Keeping non-const
/// and const-eval visited sets separate ensures a definition first seen in a
/// non-const context is still re-walked for `const fn` callees if later
/// reached from a constant-evaluation context.
#[derive(Default)]
pub(super) struct IsolationVisitState<'tcx> {
    visited_non_const: BTreeSet<u32>,
    visited_const_eval: BTreeSet<u32>,
    visited_headers: BTreeSet<u32>,
    visited_fn_sigs: BTreeSet<u32>,
    visited_trait_assoc_consts: BTreeSet<u32>,
    visited_trait_assoc_item_bounds: HashSet<DefId>,
    visited_poly_obligations: HashSet<(LocalDefId, DefId, ty::GenericArgsRef<'tcx>)>,
    visited_poly_tys: HashSet<(LocalDefId, ty::Ty<'tcx>)>,
    visited_fn_sig_insts: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_trait_refs: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_pred_insts: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_aliases: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_assoc_impls: HashMap<(DefId, ty::GenericArgsRef<'tcx>), bool>,
    visited_adt_fields: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_callable_traits: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_existential_projs: HashSet<(DefId, ty::GenericArgsRef<'tcx>, ty::Term<'tcx>)>,
    visited_dyn_tys: HashSet<ty::Ty<'tcx>>,
    active_adt_fields: Vec<DefId>,
    pub(super) uninstantiated_poly_ctfe_locals: std::collections::BTreeMap<u32, LocalDefId>,
    pub(super) reached_ctfe_instances: Vec<ty::Instance<'tcx>>,
    pub(super) reached_aux_instances: Vec<ty::Instance<'tcx>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum MirAuditMode {
    /// Selected or directly extracted runtime MIR body.
    Selected,
    /// CTFE MIR body (`mir_for_ctfe` or its promoteds).
    Ctfe,
    /// Auxiliary non-extracted runtime callable (diverging helper, vtable
    /// method, reified fn pointer, `Drop::drop`, or external generic callback).
    Auxiliary,
}

/// True when `inst` may reach local code, destructors, or trait impls and
/// must be enqueued into `IsolationVisitState::reached_aux_instances`.
///
/// Compiler-generated shims (`FnPtrShim`, `CloneShim`, `VTableShim`,
/// `ClosureOnceShim`, `DropGlue`, etc.) carry non-local `core` `DefId`s while
/// dispatching to local functions, closures, `Clone` impls, or `Drop`
/// destructors, so enqueueing must not gate solely on
/// `inst.def_id().is_local()`.
pub(super) fn should_enqueue_aux_instance(tcx: TyCtxt<'_>, inst: ty::Instance<'_>) -> bool {
    match inst.def {
        ty::InstanceKind::Item(def_id) => {
            def_id.is_local()
                || matches!(
                    extract::core_def_path(tcx, def_id).as_deref(),
                    Some("core::mem::drop" | "core::ptr::drop_in_place")
                )
        }
        ty::InstanceKind::VTableShim(_)
        | ty::InstanceKind::ReifyShim(..)
        | ty::InstanceKind::FnPtrShim(..)
        | ty::InstanceKind::ClosureOnceShim { .. }
        | ty::InstanceKind::ConstructCoroutineInClosureShim { .. }
        | ty::InstanceKind::DropGlue(_, Some(_))
        | ty::InstanceKind::CloneShim(..)
        | ty::InstanceKind::ThreadLocalShim(_)
        | ty::InstanceKind::FutureDropPollShim(..)
        | ty::InstanceKind::AsyncDropGlueCtorShim(..)
        | ty::InstanceKind::AsyncDropGlue(..) => true,
        ty::InstanceKind::DropGlue(_, None)
        | ty::InstanceKind::FnPtrAddrShim(..)
        | ty::InstanceKind::Intrinsic(_)
        | ty::InstanceKind::Virtual(..) => false,
    }
}

fn is_const_or_static_def(tcx: TyCtxt<'_>, def: LocalDefId) -> bool {
    matches!(
        tcx.def_kind(def),
        DefKind::Const { .. }
            | DefKind::AssocConst { .. }
            | DefKind::AnonConst
            | DefKind::InlineConst
            | DefKind::Static { .. }
    )
}

pub(super) fn has_bound_ty_or_const<'tcx>(arg: ty::GenericArg<'tcx>) -> bool {
    arg.walk().any(|nested| {
        matches!(nested.as_type().map(|t| t.kind()), Some(ty::Bound(..)))
            || matches!(nested.as_const().map(|c| c.kind()), Some(ty::ConstKind::Bound(..)))
    })
}

/// Replace every escaping bound region (`RegionKind::ReBound` whose De Bruijn
/// index meets or exceeds the enclosing binder depth) with `re_erased` and
/// erase/anonymize remaining regions, while keeping properly-bound inner
/// binders and bound types/consts intact so callers preserve fail-closed
/// `has_bound_ty_or_const` checks and inner HRTB trait matching.
fn erase_bound_regions<'tcx, T: TypeFoldable<TyCtxt<'tcx>>>(tcx: TyCtxt<'tcx>, value: T) -> T {
    struct EscapingBoundRegionEraser<'tcx> {
        tcx: TyCtxt<'tcx>,
        current_index: ty::DebruijnIndex,
    }
    impl<'tcx> TypeFolder<TyCtxt<'tcx>> for EscapingBoundRegionEraser<'tcx> {
        fn cx(&self) -> TyCtxt<'tcx> {
            self.tcx
        }
        fn fold_binder<U: TypeFoldable<TyCtxt<'tcx>>>(
            &mut self,
            t: ty::Binder<'tcx, U>,
        ) -> ty::Binder<'tcx, U> {
            self.current_index.shift_in(1);
            let res = t.super_fold_with(self);
            self.current_index.shift_out(1);
            res
        }
        fn fold_region(&mut self, r: ty::Region<'tcx>) -> ty::Region<'tcx> {
            match r.kind() {
                ty::RegionKind::ReBound(ty::BoundVarIndexKind::Bound(debruijn), _)
                    if debruijn >= self.current_index =>
                {
                    self.tcx.lifetimes.re_erased
                }
                ty::RegionKind::ReBound(ty::BoundVarIndexKind::Canonical, _) => {
                    self.tcx.lifetimes.re_erased
                }
                _ => r,
            }
        }
    }
    let mut eraser = EscapingBoundRegionEraser { tcx, current_index: ty::INNERMOST };
    tcx.erase_and_anonymize_regions(value.fold_with(&mut eraser))
}

/// Substitute concrete projection types (after region erasure) across every
/// position of `value`, including non-`Self` trait arguments (such as
/// `PartialEq<Self::Out>`), compound types (such as `(Self::Out,): Helper`),
/// and nested projections.
fn replace_projections<'tcx, T: TypeFoldable<TyCtxt<'tcx>>>(
    tcx: TyCtxt<'tcx>,
    value: T,
    replacements: &[(ty::Ty<'tcx>, ty::Ty<'tcx>)],
) -> T {
    if replacements.is_empty() {
        return value;
    }
    struct ProjectionReplacer<'tcx, 'a> {
        tcx: TyCtxt<'tcx>,
        replacements: &'a [(ty::Ty<'tcx>, ty::Ty<'tcx>)],
    }
    impl<'tcx> TypeFolder<TyCtxt<'tcx>> for ProjectionReplacer<'tcx, '_> {
        fn cx(&self) -> TyCtxt<'tcx> {
            self.tcx
        }
        fn fold_ty(&mut self, t: ty::Ty<'tcx>) -> ty::Ty<'tcx> {
            let t_erased = erase_bound_regions(self.tcx, t);
            if let Some(&(_, to)) = self.replacements.iter().find(|&&(from, _)| from == t_erased) {
                return to;
            }
            let folded = t.super_fold_with(self);
            if folded != t {
                let folded_erased = erase_bound_regions(self.tcx, folded);
                if let Some(&(_, to)) =
                    self.replacements.iter().find(|&&(from, _)| from == folded_erased)
                {
                    return to;
                }
            }
            folded
        }
    }
    let mut replacer = ProjectionReplacer { tcx, replacements };
    value.fold_with(&mut replacer)
}

pub(super) fn is_concrete_generic_args<'tcx>(args: ty::GenericArgsRef<'tcx>) -> bool {
    !args.has_non_region_param()
        && !args.has_non_region_infer()
        && !args.has_escaping_bound_vars()
        && !args.references_error()
        && !args.iter().any(has_bound_ty_or_const)
}

/// Extract the outer ADT `DefId` from a simple HIR `qself` type path (e.g.
/// `MyStruct`, `MyStruct<u32>`, a local `type` alias to an ADT, or `Self`
/// inside an `impl`) so unresolved signature-position `AssocTy` lookups do not
/// scan unrelated impls of other concrete types. Returns `None` for generic
/// type parameters (`DefKind::TyParam`), associated types, and other non-ADTs.
fn hir_ty_simple_adt_def_id(tcx: TyCtxt<'_>, ty: &hir::Ty<'_>) -> Option<DefId> {
    if let hir::TyKind::Path(hir::QPath::Resolved(None, path)) = ty.kind {
        match path.res {
            Res::SelfTyAlias { alias_to, .. } => {
                if let ty::Adt(adt, _) =
                    *tcx.type_of(alias_to).instantiate_identity().skip_norm_wip().kind()
                {
                    return Some(adt.did());
                }
            }
            Res::Def(DefKind::TyAlias, alias_did) => {
                if let ty::Adt(adt, _) =
                    *tcx.type_of(alias_did).instantiate_identity().skip_norm_wip().kind()
                {
                    return Some(adt.did());
                }
            }
            Res::Def(DefKind::Struct | DefKind::Enum | DefKind::Union, did) => {
                return Some(did);
            }
            _ => {}
        }
    }
    None
}

/// True when `impl_def`'s `Self` type could match a concrete `self_did` (either
/// the same outer ADT or a generic/type-param/projection blanket impl).
/// Returns `true` without calling `tcx.type_of` if `impl_def` is not an `Impl`.
fn impl_self_ty_may_match(tcx: TyCtxt<'_>, impl_def: LocalDefId, self_did: DefId) -> bool {
    if !matches!(tcx.def_kind(impl_def), DefKind::Impl { .. }) {
        return true;
    }
    match *tcx.type_of(impl_def).instantiate_identity().skip_norm_wip().kind() {
        ty::Adt(adt, _) => adt.did() == self_did,
        ty::Param(_) | ty::Alias(..) => true,
        _ => false,
    }
}

/// True when two non-dummy source spans intersect as half-open byte ranges
/// `[lo, hi)` (or share a point for zero-width spans), catching both eager
/// macros enclosing a pruned call and pass-through macros wrapping caller
/// tokens without triggering on adjacent non-overlapping siblings.
fn spans_overlap(a: Span, b: Span) -> bool {
    if a.is_dummy() || b.is_dummy() || a.lo() > a.hi() || b.lo() > b.hi() {
        return false;
    }
    if a.lo() == a.hi() && b.lo() == b.hi() {
        return a.lo() == b.lo();
    }
    if a.lo() == a.hi() {
        return b.lo() <= a.lo() && a.lo() < b.hi();
    }
    if b.lo() == b.hi() {
        return a.lo() <= b.lo() && b.lo() < a.hi();
    }
    a.lo() < b.hi() && b.lo() < a.hi()
}

/// Fail-closed isolation checker enforcing that captured `SelectedUnit` bodies,
/// monomorphizations, HIR trees, spans/macros, MIR, and mentioned items never
/// reference any pruned `--extern` crate or (when `native_libraries` is
/// non-empty) any crate-local `ForeignMod` declaration.
///
/// Macro expansion backtraces walk `ExpnData` fields (`macro_def_id`,
/// `call_site`, `def_site`) via [`super::driver::collect_local_expn_ids`],
/// and MIR/trait/drop/vtable checks rely on pinned compiler invariants for
/// `Instance::try_resolve`, `predicates_of` elaboration, `supertraits`, and
/// `vtable_entries`:
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/hygiene.rs#L151-L154
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L489-L505
pub(super) struct SelectedIsolationCheck {
    pruned_cnums: BTreeSet<CrateNum>,
    declared_extern_names: BTreeSet<String>,
    pub(super) forbid_foreign_mod_refs: bool,
    /// Expansion IDs that directly, transitively, or via an eager/pass-through
    /// expansion (e.g. `concat!(dep::str_macro!())` or `dep::id!(...)`) depend
    /// on a pruned `--extern` crate.
    tainted_expns: HashMap<ExpnId, (CrateNum, String)>,
    /// Unexpanded source spans of every pruned-extern macro invocation in the
    /// crate, used to catch eager built-in macros and pass-through macros that
    /// erase or omit the pruned-extern `ExpnId` on emitted tokens.
    pruned_expn_source_spans: Vec<(Span, CrateNum, String)>,
}

fn find_pruned_in_span_expns(
    tcx: TyCtxt<'_>,
    root_span: Span,
    pruned_cnums: &BTreeSet<CrateNum>,
    memo: &mut HashMap<ExpnId, Option<(CrateNum, String)>>,
    visiting: &mut HashSet<ExpnId>,
) -> Option<(CrateNum, String)> {
    if !root_span.from_expansion() {
        return None;
    }
    let expn_id = root_span.ctxt().outer_expn();
    find_pruned_in_expn(tcx, expn_id, pruned_cnums, memo, visiting)
}

fn find_pruned_in_expn(
    tcx: TyCtxt<'_>,
    expn_id: ExpnId,
    pruned_cnums: &BTreeSet<CrateNum>,
    memo: &mut HashMap<ExpnId, Option<(CrateNum, String)>>,
    visiting: &mut HashSet<ExpnId>,
) -> Option<(CrateNum, String)> {
    if let Some(cached) = memo.get(&expn_id) {
        return cached.clone();
    }
    if !visiting.insert(expn_id) {
        return None;
    }
    let expn = expn_id.expn_data();
    let mut found = None;
    if let Some(macro_def) = expn.macro_def_id {
        if pruned_cnums.contains(&macro_def.krate) {
            found = Some((macro_def.krate, tcx.def_path_str(macro_def)));
        } else {
            found = find_pruned_in_span_expns(
                tcx,
                tcx.def_span(macro_def),
                pruned_cnums,
                memo,
                visiting,
            );
        }
    }
    if found.is_none() {
        found = find_pruned_in_span_expns(tcx, expn.def_site, pruned_cnums, memo, visiting);
    }
    if found.is_none() {
        found = find_pruned_in_span_expns(tcx, expn.call_site, pruned_cnums, memo, visiting);
    }
    visiting.remove(&expn_id);
    memo.insert(expn_id, found.clone());
    found
}

/// Check whether a `ModChild::reexport_chain` traverses any pruned `--extern`
/// crate directly or via local `use` / `extern crate` items.
fn find_pruned_in_reexport_ids(
    tcx: TyCtxt<'_>,
    reexport_ids: impl IntoIterator<Item = DefId>,
    pruned_cnums: &BTreeSet<CrateNum>,
    visited_local_imports: &mut HashSet<LocalDefId>,
) -> Option<(CrateNum, String)> {
    for did in reexport_ids {
        if pruned_cnums.contains(&did.krate) {
            return Some((did.krate, tcx.def_path_str(did)));
        }
        if let Some(local_did) = did.as_local()
            && let Some(hit) =
                find_pruned_in_local_import(tcx, local_did, pruned_cnums, visited_local_imports)
        {
            return Some(hit);
        }
    }
    None
}

/// Check whether a local `use` or `extern crate` item traverses a pruned
/// `--extern` crate (either directly on one of its path segments / target
/// resolutions, or via a local module's `reexport_chain`).
fn find_pruned_in_local_import(
    tcx: TyCtxt<'_>,
    import_def: LocalDefId,
    pruned_cnums: &BTreeSet<CrateNum>,
    visited_local_imports: &mut HashSet<LocalDefId>,
) -> Option<(CrateNum, String)> {
    if !visited_local_imports.insert(import_def) {
        return None;
    }
    match tcx.def_kind(import_def) {
        DefKind::ExternCrate => {
            if let Some(cnum) = tcx.extern_mod_stmt_cnum(import_def)
                && pruned_cnums.contains(&cnum)
            {
                return Some((cnum, tcx.def_path_str(import_def.to_def_id())));
            }
        }
        DefKind::Use => {
            if let Some(hid) = opt_local_hir_id(tcx, import_def)
                && let hir::Node::Item(hir::Item {
                    kind: hir::ItemKind::Use(use_path, _), ..
                }) = tcx.hir_node(hid)
            {
                for seg in use_path.segments {
                    if let Some(seg_did) = seg.res.opt_def_id()
                        && pruned_cnums.contains(&seg_did.krate)
                    {
                        return Some((seg_did.krate, tcx.def_path_str(seg_did)));
                    }
                }
                for res in [use_path.res.type_ns, use_path.res.value_ns, use_path.res.macro_ns]
                    .into_iter()
                    .flatten()
                {
                    if let Some(target_did) = res.opt_def_id()
                        && pruned_cnums.contains(&target_did.krate)
                    {
                        return Some((target_did.krate, tcx.def_path_str(target_did)));
                    }
                }
                // Check `segments[0]` in the enclosing module (and crate root
                // for `extern crate` aliases) so chained imports through a
                // pruned re-export of a sysroot module (e.g.
                // `use dep::dep_core as c; use c::matches as m;`) are caught.
                if let Some(seg0) = use_path.segments.first() {
                    let seg0_name = seg0.ident.name;
                    if seg0_name != rustc_span::symbol::kw::PathRoot
                        && seg0_name != rustc_span::symbol::kw::Crate
                        && seg0_name != rustc_span::symbol::kw::SelfLower
                        && seg0_name != rustc_span::symbol::kw::Super
                    {
                        let parent_mod = tcx.parent_module_from_def_id(import_def).to_local_def_id();
                        let mut mods_to_check = vec![parent_mod];
                        if parent_mod != CRATE_DEF_ID {
                            mods_to_check.push(CRATE_DEF_ID);
                        }
                        for mod_def in mods_to_check {
                            for child in tcx.module_children_local(mod_def) {
                                if child.ident.name != seg0_name {
                                    continue;
                                }
                                if let Some(child_did) = child.res.opt_def_id()
                                    && pruned_cnums.contains(&child_did.krate)
                                {
                                    return Some((child_did.krate, tcx.def_path_str(child_did)));
                                }
                                if let Some(hit) = find_pruned_in_reexport_ids(
                                    tcx,
                                    child.reexport_chain.iter().filter_map(|r| r.id()),
                                    pruned_cnums,
                                    visited_local_imports,
                                ) {
                                    return Some(hit);
                                }
                            }
                        }
                    }
                }
                // Check chained local module re-exports referenced by the
                // `use` path (e.g. `use local_re::dep_core::matches;`).
                for idx in 1..use_path.segments.len() {
                    let Some(prev_did) = use_path.segments[idx - 1].res.opt_def_id() else {
                        continue;
                    };
                    let Some(prev_local) = prev_did.as_local() else {
                        continue;
                    };
                    if tcx.def_kind(prev_local) != DefKind::Mod {
                        continue;
                    }
                    let seg = &use_path.segments[idx];
                    for child in tcx.module_children_local(prev_local) {
                        if child.ident.name != seg.ident.name {
                            continue;
                        }
                        if let Some(child_did) = child.res.opt_def_id()
                            && pruned_cnums.contains(&child_did.krate)
                        {
                            return Some((child_did.krate, tcx.def_path_str(child_did)));
                        }
                        if let Some(hit) = find_pruned_in_reexport_ids(
                            tcx,
                            child.reexport_chain.iter().filter_map(|r| r.id()),
                            pruned_cnums,
                            visited_local_imports,
                        ) {
                            return Some(hit);
                        }
                    }
                }
            }
        }
        _ => {}
    }
    None
}

/// Return candidate local starting modules for resolving a macro invocation
/// path for `expn_id`, along with whether `$crate` refers to the local crate
/// and all `source_callsite()` spans along the `expn.parent` chain (so
/// invocations inside `include!`-expanded fragments still resolve enclosing
/// submodules and block-scoped items).
///
/// When `expn_id`'s direct `call_site` is immediately expanded from a
/// non-local (sysroot) macro definition (`parent_module` in `core`/`std`),
/// returns empty candidates and `local_dollar_crate = false` so internal
/// sysroot macro calls do not falsely resolve against unrelated local-module
/// imports. Otherwise returns any local macro definition-site `parent_module`s
/// encountered along the expansion chain plus the innermost matching source
/// module(s) from `mod_spans`, stepping through `expn.parent` (e.g.
/// `include!("sub.rs")`) whenever a fragment span falls outside all local
/// `mod_spans`.
fn enclosing_mods_for_expn(
    expn_id: ExpnId,
    mod_spans: &[(LocalDefId, Span, bool)],
) -> (Vec<LocalDefId>, bool, Vec<Span>) {
    let mut mods = Vec::new();
    let mut call_src_spans = Vec::new();
    let mut seen_expns = HashSet::new();
    let mut cur_expn = expn_id;
    let mut first_expn = true;
    let mut matched_any_mod_span = false;
    while cur_expn != ExpnId::root() && seen_expns.insert(cur_expn) {
        let expn_data = cur_expn.expn_data();
        let mut cur = expn_data.call_site;
        let call_src = cur.source_callsite();
        if !call_src.is_dummy() && !call_src_spans.contains(&call_src) {
            call_src_spans.push(call_src);
        }
        let mut seen_call = HashSet::new();
        let mut first_call = first_expn;
        while cur.from_expansion() {
            let outer = cur.ctxt().outer_expn();
            if !seen_call.insert(outer) {
                break;
            }
            let origin = outer.expn_data();
            if let Some(mod_id) = origin.parent_module {
                if let Some(local_mod) = mod_id.as_local() {
                    if !mods.contains(&local_mod) {
                        mods.push(local_mod);
                    }
                } else if first_call {
                    return (Vec::new(), false, Vec::new());
                }
            }
            first_call = false;
            cur = origin.call_site;
        }
        // Only search `mod_spans` for the innermost call-site span that falls
        // within a known local module (so an included fragment containing its
        // own `mod inner` does not falsely pull in outer `mod` scopes, while a
        // bare `include!("sub.rs")` inside `mod m` steps up via `expn.parent`
        // to `include!`'s call site inside `m`).
        if !matched_any_mod_span && !cur.is_dummy() {
            // Collect all minimal-length non-expanded modules containing `cur`
            // (unique for normal source modules, multiple if `include!`-style
            // files ever share a span) plus every macro-expanded module whose
            // `source_callsite()` span contains `cur`. This ensures sibling or
            // nested modules expanded from the same macro/include invocation
            // are all audited rather than overwriting one another.
            let mut min_non_expanded_len: Option<u32> = None;
            let mut non_expanded_matches: Vec<LocalDefId> = Vec::new();
            let mut expanded_matches: Vec<LocalDefId> = Vec::new();
            for &(mod_def, mod_span, is_expanded) in mod_spans {
                if mod_span.is_dummy() || mod_span.lo() > cur.lo() || cur.hi() > mod_span.hi() {
                    continue;
                }
                if is_expanded {
                    expanded_matches.push(mod_def);
                } else {
                    let len = mod_span.hi().0.saturating_sub(mod_span.lo().0);
                    match min_non_expanded_len {
                        None => {
                            min_non_expanded_len = Some(len);
                            non_expanded_matches.clear();
                            non_expanded_matches.push(mod_def);
                        }
                        Some(best_len) if len < best_len => {
                            min_non_expanded_len = Some(len);
                            non_expanded_matches.clear();
                            non_expanded_matches.push(mod_def);
                        }
                        Some(best_len) if len == best_len => {
                            non_expanded_matches.push(mod_def);
                        }
                        Some(_) => {}
                    }
                }
            }
            if !non_expanded_matches.is_empty() || !expanded_matches.is_empty() {
                matched_any_mod_span = true;
                for m in non_expanded_matches.into_iter().chain(expanded_matches) {
                    if !mods.contains(&m) {
                        mods.push(m);
                    }
                }
            }
        }
        first_expn = false;
        cur_expn = expn_data.parent;
    }
    if !matched_any_mod_span && !mods.contains(&CRATE_DEF_ID) {
        mods.push(CRATE_DEF_ID);
    }
    (mods, true, call_src_spans)
}

fn lookup_pruned_extern_prelude_name(
    tcx: TyCtxt<'_>,
    name: &str,
    pruned_cnums: &BTreeSet<CrateNum>,
    declared_extern_cnums: &BTreeMap<String, CrateNum>,
) -> Option<CrateNum> {
    if let Some(&cnum) = declared_extern_cnums.get(name) {
        return Some(cnum);
    }
    for child in tcx.module_children_local(CRATE_DEF_ID) {
        if child.ident.as_str() == name
            && let Some(did) = child.res.opt_def_id()
            && pruned_cnums.contains(&did.krate)
        {
            return Some(did.krate);
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn walk_local_mod_macro_path(
    tcx: TyCtxt<'_>,
    mut cur_mod: LocalDefId,
    segs: &[&str],
    macro_def_id: Option<DefId>,
    raw: &str,
    pruned_cnums: &BTreeSet<CrateNum>,
    declared_extern_cnums: &BTreeMap<String, CrateNum>,
    allow_extern_prelude: bool,
) -> Option<(CrateNum, String)> {
    let mut idx = 0usize;
    while idx < segs.len() {
        let seg = segs[idx];
        let is_last = idx + 1 == segs.len();
        if is_last {
            for child in tcx.module_children_local(cur_mod) {
                if child.ident.as_str() != seg {
                    continue;
                }
                let matches_macro = match (macro_def_id, child.res.opt_def_id()) {
                    (Some(target_did), Some(child_did)) => {
                        child_did == target_did || pruned_cnums.contains(&child_did.krate)
                    }
                    (None, _) => matches!(child.res, Res::Def(DefKind::Macro(_), _)),
                    (Some(_), None) => false,
                };
                if !matches_macro {
                    continue;
                }
                if let Some(child_did) = child.res.opt_def_id()
                    && pruned_cnums.contains(&child_did.krate)
                {
                    return Some((child_did.krate, format!("re-exported macro path `{raw}`")));
                }
                let mut visited = HashSet::new();
                if let Some((cnum, via)) = find_pruned_in_reexport_ids(
                    tcx,
                    child.reexport_chain.iter().filter_map(|r| r.id()),
                    pruned_cnums,
                    &mut visited,
                ) {
                    return Some((cnum, format!("re-exported macro path `{raw}` via {via}")));
                }
            }
            break;
        }
        let mut next_mod: Option<LocalDefId> = None;
        for child in tcx.module_children_local(cur_mod) {
            if child.ident.as_str() != seg {
                continue;
            }
            if !matches!(child.res, Res::Def(DefKind::Mod, _)) {
                continue;
            }
            if let Some(child_did) = child.res.opt_def_id() {
                if pruned_cnums.contains(&child_did.krate) {
                    return Some((child_did.krate, format!("re-exported macro path `{raw}`")));
                }
                let mut visited = HashSet::new();
                if let Some((cnum, via)) = find_pruned_in_reexport_ids(
                    tcx,
                    child.reexport_chain.iter().filter_map(|r| r.id()),
                    pruned_cnums,
                    &mut visited,
                ) {
                    return Some((cnum, format!("re-exported macro path `{raw}` via {via}")));
                }
                if let Some(local_mod) = child_did.as_local() {
                    next_mod = Some(local_mod);
                }
            }
        }
        if let Some(nm) = next_mod {
            cur_mod = nm;
            idx += 1;
            continue;
        }
        if allow_extern_prelude && idx == 0 {
            if let Some(cnum) =
                lookup_pruned_extern_prelude_name(tcx, seg, pruned_cnums, declared_extern_cnums)
            {
                return Some((cnum, format!("re-exported macro path `{raw}`")));
            }
            // Crate-root `extern crate self as <alias>;` or
            // `extern crate self;` enters the extern prelude, so submodules
            // can invoke `<alias>::...` without a leading `::`.
            let local_crate_root = CRATE_DEF_ID.to_def_id();
            if tcx.module_children_local(CRATE_DEF_ID).iter().any(|child| {
                child.ident.as_str() == seg
                    && matches!(child.res, Res::Def(DefKind::Mod, did) if did == local_crate_root)
            }) {
                cur_mod = CRATE_DEF_ID;
                idx += 1;
                continue;
            }
        }
        break;
    }
    None
}

/// Detect macro or builtin `#[derive(...)]` invocations whose resolved
/// `macro_def_id` lies in sysroot (`core`/`std`/`alloc`), yet whose invoked
/// path (recorded in `ExpnKind::Macro(_, path)` via `fast_print_path`)
/// traversed a pruned `--extern` crate (e.g., `dep::dep_matches!(...)`,
/// `#[derive(dep::DepClone, dep::DepCopy)]`, or `use dep::dep_matches as m;`).
fn find_pruned_in_macro_invocation_path(
    tcx: TyCtxt<'_>,
    expn_id: ExpnId,
    pruned_cnums: &BTreeSet<CrateNum>,
    declared_extern_cnums: &BTreeMap<String, CrateNum>,
    mod_spans: &[(LocalDefId, Span, bool)],
    block_scoped_imports: &[(Span, LocalDefId)],
) -> Option<(CrateNum, String)> {
    let expn = expn_id.expn_data();
    let ExpnKind::Macro(_macro_kind, descr) = expn.kind else {
        return None;
    };
    let raw = descr.as_str();
    let (is_global, rest) = match raw.strip_prefix("::") {
        Some(r) => (true, r),
        None => (false, raw),
    };
    let segs: Vec<&str> = rest.split("::").filter(|s| !s.is_empty()).collect();
    if segs.is_empty() {
        return None;
    }
    if is_global {
        if let Some(cnum) =
            lookup_pruned_extern_prelude_name(tcx, segs[0], pruned_cnums, declared_extern_cnums)
        {
            return Some((cnum, format!("re-exported macro path `{raw}`")));
        }
        // Leading-`::` paths can also re-enter the local crate through
        // `extern crate self as <alias>;` (or `extern crate self;`), whose
        // `CRATE_DEF_ID` child resolves to `DefId(LOCAL_CRATE, 0)`. In Edition
        // 2015, leading-`::` paths resolve directly from the crate root.
        if tcx.sess.edition().is_rust_2015() {
            return walk_local_mod_macro_path(
                tcx,
                CRATE_DEF_ID,
                &segs,
                expn.macro_def_id,
                raw,
                pruned_cnums,
                declared_extern_cnums,
                false,
            );
        }
        if segs.len() > 1 {
            let local_crate_root = CRATE_DEF_ID.to_def_id();
            for child in tcx.module_children_local(CRATE_DEF_ID) {
                if child.ident.as_str() != segs[0] {
                    continue;
                }
                if matches!(child.res, Res::Def(DefKind::Mod, did) if did == local_crate_root)
                    && let Some(hit) = walk_local_mod_macro_path(
                        tcx,
                        CRATE_DEF_ID,
                        &segs[1..],
                        expn.macro_def_id,
                        raw,
                        pruned_cnums,
                        declared_extern_cnums,
                        false,
                    )
                {
                    return Some(hit);
                }
            }
        }
        return None;
    }
    let (candidate_mods, local_dollar_crate, call_src_spans) =
        enclosing_mods_for_expn(expn_id, mod_spans);
    if candidate_mods.is_empty() {
        return None;
    }
    // Check block-scoped `use`, `extern crate`, and `mod` statements enclosing
    // any `source_callsite()` along `expn.parent` (including calls expanded
    // through a local `macro_rules!` helper or `include!`-expanded fragment
    // inside a `fn` or `const` block).
    for &call_src in &call_src_spans {
        if call_src.is_dummy() {
            continue;
        }
        for &(parent_span, imp_def) in block_scoped_imports {
            if parent_span.is_dummy()
                || parent_span.lo() > call_src.lo()
                || call_src.hi() > parent_span.hi()
            {
                continue;
            }
            let Some(hid) = opt_local_hir_id(tcx, imp_def) else {
                continue;
            };
            match tcx.hir_node(hid) {
                hir::Node::Item(hir::Item {
                    kind: hir::ItemKind::Mod(mod_ident, _), ..
                }) => {
                    if mod_ident.as_str() == segs[0]
                        && segs.len() > 1
                        && let Some(hit) = walk_local_mod_macro_path(
                            tcx,
                            imp_def,
                            &segs[1..],
                            expn.macro_def_id,
                            raw,
                            pruned_cnums,
                            declared_extern_cnums,
                            false,
                        )
                    {
                        return Some(hit);
                    }
                }
                hir::Node::Item(hir::Item {
                    kind: hir::ItemKind::ExternCrate(_, ident), ..
                }) => {
                    if ident.as_str() == segs[0] {
                        match tcx.extern_mod_stmt_cnum(imp_def) {
                            Some(cnum) if pruned_cnums.contains(&cnum) => {
                                return Some((cnum, format!("re-exported macro path `{raw}`")));
                            }
                            None | Some(rustc_hir::def_id::LOCAL_CRATE) if segs.len() > 1 => {
                                if let Some(hit) = walk_local_mod_macro_path(
                                    tcx,
                                    CRATE_DEF_ID,
                                    &segs[1..],
                                    expn.macro_def_id,
                                    raw,
                                    pruned_cnums,
                                    declared_extern_cnums,
                                    false,
                                ) {
                                    return Some(hit);
                                }
                            }
                            _ => {}
                        }
                    }
                }
                hir::Node::Item(hir::Item {
                    kind: hir::ItemKind::Use(use_path, use_kind), ..
                }) => {
                    let binds_seg0 = match use_kind {
                        hir::UseKind::Single(ident) => ident.as_str() == segs[0],
                        hir::UseKind::Glob => use_path
                            .res
                            .type_ns
                            .and_then(|r| r.opt_def_id())
                            .is_some_and(|mod_did| {
                                if let Some(local_mod) = mod_did.as_local() {
                                    tcx.module_children_local(local_mod)
                                        .iter()
                                        .any(|c| c.ident.as_str() == segs[0])
                                } else {
                                    tcx.module_children(mod_did)
                                        .iter()
                                        .any(|c| c.ident.as_str() == segs[0])
                                }
                            }),
                        hir::UseKind::ListStem => false,
                    };
                    if binds_seg0 {
                        let mut visited = HashSet::new();
                        if let Some((cnum, via)) =
                            find_pruned_in_local_import(tcx, imp_def, pruned_cnums, &mut visited)
                        {
                            return Some((
                                cnum,
                                format!("re-exported macro path `{raw}` via {via}"),
                            ));
                        }
                        if let Some(mod_did) =
                            use_path.res.type_ns.and_then(|r| r.opt_def_id())
                            && let Some(local_mod) = mod_did.as_local()
                            && tcx.def_kind(local_mod) == DefKind::Mod
                        {
                            let tail = match use_kind {
                                hir::UseKind::Single(_) if segs.len() > 1 => Some(&segs[1..]),
                                hir::UseKind::Glob => Some(&segs[..]),
                                _ => None,
                            };
                            if let Some(tail) = tail
                                && let Some(hit) = walk_local_mod_macro_path(
                                    tcx,
                                    local_mod,
                                    tail,
                                    expn.macro_def_id,
                                    raw,
                                    pruned_cnums,
                                    declared_extern_cnums,
                                    false,
                                )
                            {
                                return Some(hit);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    for start_mod in candidate_mods {
        let (cur_mod, idx, allow_extern_prelude) = match segs[0] {
            "crate" => (CRATE_DEF_ID, 1usize, false),
            "$crate" if local_dollar_crate => (CRATE_DEF_ID, 1usize, false),
            "$crate" => continue,
            "self" => (start_mod, 1usize, false),
            "super" => {
                let mut m = start_mod;
                let mut i = 0usize;
                while i < segs.len() && segs[i] == "super" {
                    if m != CRATE_DEF_ID {
                        m = tcx.parent_module_from_def_id(m).to_local_def_id();
                    }
                    i += 1;
                }
                (m, i, false)
            }
            _ => (start_mod, 0usize, true),
        };
        if let Some(hit) = walk_local_mod_macro_path(
            tcx,
            cur_mod,
            &segs[idx..],
            expn.macro_def_id,
            raw,
            pruned_cnums,
            declared_extern_cnums,
            allow_extern_prelude,
        ) {
            return Some(hit);
        }
    }
    None
}

impl SelectedIsolationCheck {
    pub(super) fn new(
        tcx: TyCtxt<'_>,
        pruned_cnums: BTreeSet<CrateNum>,
        declared_extern_names: BTreeSet<String>,
        declared_extern_cnums: BTreeMap<String, CrateNum>,
        forbid_foreign_mod_refs: bool,
    ) -> Result<Self, Failure> {
        let mut tainted_expns: HashMap<ExpnId, (CrateNum, String)> = HashMap::new();
        let mut pruned_expn_source_spans: Vec<(Span, CrateNum, String)> = Vec::new();
        if !pruned_cnums.is_empty() {
            let local_expns = super::driver::collect_local_expn_ids(tcx)?;
            let mut mod_spans: Vec<(LocalDefId, Span, bool)> = Vec::new();
            if let hir::Node::Crate(root_mod) = tcx.hir_node(hir::CRATE_HIR_ID) {
                mod_spans.push((
                    CRATE_DEF_ID,
                    root_mod.spans.inner_span.source_callsite(),
                    root_mod.spans.inner_span.from_expansion(),
                ));
            }
            let mut block_scoped_imports: Vec<(Span, LocalDefId)> = Vec::new();
            for local_def in tcx.hir_crate_items(()).definitions() {
                match tcx.def_kind(local_def) {
                    DefKind::Mod => {
                        if let Some(hid) = opt_local_hir_id(tcx, local_def)
                            && let hir::Node::Item(hir::Item {
                                kind: hir::ItemKind::Mod(_, m), ..
                            }) = tcx.hir_node(hid)
                        {
                            mod_spans.push((
                                local_def,
                                m.spans.inner_span.source_callsite(),
                                m.spans.inner_span.from_expansion(),
                            ));
                        }
                        if let Some(parent) = tcx.opt_local_parent(local_def)
                            && tcx.def_kind(parent) != DefKind::Mod
                        {
                            let parent_span = opt_local_hir_id(tcx, parent)
                                .map_or_else(
                                    || tcx.def_span(parent),
                                    |phid| tcx.hir_span_with_body(phid),
                                )
                                .source_callsite();
                            block_scoped_imports.push((parent_span, local_def));
                        }
                    }
                    DefKind::Use | DefKind::ExternCrate => {
                        if let Some(parent) = tcx.opt_local_parent(local_def)
                            && tcx.def_kind(parent) != DefKind::Mod
                        {
                            // Use `hir_span_with_body` so function/const/static
                            // parents cover their full `{ ... }` body rather
                            // than only their signature span.
                            let parent_span = opt_local_hir_id(tcx, parent)
                                .map_or_else(
                                    || tcx.def_span(parent),
                                    |phid| tcx.hir_span_with_body(phid),
                                )
                                .source_callsite();
                            block_scoped_imports.push((parent_span, local_def));
                        }
                    }
                    _ => {}
                }
            }
            let mut seen_source_spans = HashSet::new();
            fn record_tainted(
                expn_id: ExpnId,
                cnum: CrateNum,
                path: String,
                tainted_expns: &mut HashMap<ExpnId, (CrateNum, String)>,
                pruned_expn_source_spans: &mut Vec<(Span, CrateNum, String)>,
                seen_source_spans: &mut HashSet<(rustc_span::BytePos, rustc_span::BytePos)>,
            ) {
                tainted_expns.entry(expn_id).or_insert_with(|| (cnum, path.clone()));
                let expn = expn_id.expn_data();
                // Propagate taint upward to any enclosing macro expansion
                // (e.g. eager built-ins like `concat!(dep::str_macro!())`)
                // and record the root source callsite span.
                let mut cur = expn.call_site;
                let mut seen_up = HashSet::new();
                while cur.from_expansion() {
                    let parent_id = cur.ctxt().outer_expn();
                    if !seen_up.insert(parent_id) {
                        break;
                    }
                    tainted_expns.entry(parent_id).or_insert_with(|| (cnum, path.clone()));
                    cur = parent_id.expn_data().call_site;
                }
                let src = expn.call_site.source_callsite();
                if !src.is_dummy() && seen_source_spans.insert((src.lo(), src.hi())) {
                    pruned_expn_source_spans.push((src, cnum, path));
                }
            }
            let mut memo: HashMap<ExpnId, Option<(CrateNum, String)>> = HashMap::new();
            let mut visiting: HashSet<ExpnId> = HashSet::new();
            for &local_id in &local_expns {
                let expn_id = local_id.to_expn_id();
                let hit =
                    find_pruned_in_expn(tcx, expn_id, &pruned_cnums, &mut memo, &mut visiting)
                        .or_else(|| {
                            find_pruned_in_macro_invocation_path(
                                tcx,
                                expn_id,
                                &pruned_cnums,
                                &declared_extern_cnums,
                                &mod_spans,
                                &block_scoped_imports,
                            )
                        });
                if let Some((cnum, path)) = hit {
                    record_tainted(
                        expn_id,
                        cnum,
                        path,
                        &mut tainted_expns,
                        &mut pruned_expn_source_spans,
                        &mut seen_source_spans,
                    );
                }
            }
            // Fixed-point propagation for pass-through/selector macros that
            // emit caller tokens (including local `macro_rules!` definitions)
            // with unexpanded caller spans falling inside a pruned macro's
            // source span.
            loop {
                let mut changed = false;
                for &local_id in &local_expns {
                    let expn_id = local_id.to_expn_id();
                    if tainted_expns.contains_key(&expn_id) {
                        continue;
                    }
                    let expn = local_id.expn_data();
                    let candidates = [
                        Some(expn.call_site),
                        Some(expn.def_site),
                        expn.macro_def_id.map(|did| tcx.def_span(did)),
                    ];
                    let mut hit: Option<(CrateNum, String)> = None;
                    'cand: for cand in candidates.into_iter().flatten() {
                        let mut cur = cand;
                        let mut seen_chain = HashSet::new();
                        while cur.from_expansion() {
                            let parent = cur.ctxt().outer_expn();
                            if !seen_chain.insert(parent) {
                                break;
                            }
                            if let Some(info) = tainted_expns.get(&parent) {
                                hit = Some(info.clone());
                                break 'cand;
                            }
                            cur = parent.expn_data().call_site;
                        }
                        let src = cand.source_callsite();
                        if !src.is_dummy() {
                            for (p_span, cnum, path) in &pruned_expn_source_spans {
                                if spans_overlap(src, *p_span) {
                                    hit = Some((*cnum, path.clone()));
                                    break 'cand;
                                }
                            }
                        }
                    }
                    if let Some((cnum, path)) = hit {
                        record_tainted(
                            expn_id,
                            cnum,
                            path,
                            &mut tainted_expns,
                            &mut pruned_expn_source_spans,
                            &mut seen_source_spans,
                        );
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        Ok(Self {
            pruned_cnums,
            declared_extern_names,
            forbid_foreign_mod_refs,
            tainted_expns,
            pruned_expn_source_spans,
        })
    }

    /// Intentionally activates whenever `--extern` flags were declared (even
    /// if `rustc` has not lazily loaded a crate into `pruned_cnums`) or
    /// crate-local `ForeignMod` references are forbidden, so isolation
    /// enforcement is deterministic and independent of whether an unselected
    /// item caused `rustc` to load the external artifact.
    pub(super) fn is_active(&self) -> bool {
        !self.pruned_cnums.is_empty()
            || !self.declared_extern_names.is_empty()
            || self.forbid_foreign_mod_refs
    }

    pub(super) fn check_def_id(&self, tcx: TyCtxt<'_>, def_id: DefId, context: &str) -> extract::Result<()> {
        if self.pruned_cnums.contains(&def_id.krate) {
            return Err(format!(
                "{context} references pruned external crate `{}` item `{}`",
                tcx.crate_name(def_id.krate),
                tcx.def_path_str(def_id),
            ));
        }
        if self.forbid_foreign_mod_refs
            && let Some(local) = def_id.as_local()
            && (tcx.def_kind(local) == DefKind::ForeignMod
                || tcx
                    .opt_local_parent(local)
                    .is_some_and(|parent| tcx.def_kind(parent) == DefKind::ForeignMod))
        {
            return Err("crate-local native libraries are unsupported".to_owned());
        }
        Ok(())
    }

    /// Audit the macro call-site backtrace, `def_site` chains, and pre-indexed
    /// `tainted_expns` without checking source-span byte containment (safe for
    /// enclosing `Mod`/`Impl`/`Trait` whole-block spans that also surround
    /// unselected sibling items).
    fn check_span_expns_only(
        &self,
        tcx: TyCtxt<'_>,
        span: Span,
        context: &str,
    ) -> extract::Result<()> {
        if self.pruned_cnums.is_empty() {
            return Ok(());
        }
        let mut stack = vec![span];
        let mut seen_expns: HashSet<ExpnId> = HashSet::new();
        while let Some(cur) = stack.pop() {
            if !cur.from_expansion() {
                continue;
            }
            let expn_id = cur.ctxt().outer_expn();
            if !seen_expns.insert(expn_id) {
                continue;
            }
            if let Some((cnum, path)) = self.tainted_expns.get(&expn_id) {
                return Err(format!(
                    "{context} references pruned external crate `{}` macro `{path}`",
                    tcx.crate_name(*cnum),
                ));
            }
            let expn = expn_id.expn_data();
            if let Some(macro_def) = expn.macro_def_id {
                self.check_def_id(tcx, macro_def, context)?;
                stack.push(tcx.def_span(macro_def));
            }
            stack.push(expn.call_site);
            stack.push(expn.def_site);
        }
        Ok(())
    }

    /// Audit both the macro expansion chains (`check_span_expns_only`) and
    /// unexpanded source-span overlap against every pruned-extern macro
    /// expansion in the crate, catching eager built-in macros (`concat!`,
    /// `env!`, `include_str!`, etc.) and pass-through macros that erase or
    /// omit the pruned-extern `ExpnId`.
    fn check_span(&self, tcx: TyCtxt<'_>, span: Span, context: &str) -> extract::Result<()> {
        if self.pruned_cnums.is_empty() {
            return Ok(());
        }
        self.check_span_expns_only(tcx, span, context)?;
        if !span.is_dummy() && !self.pruned_expn_source_spans.is_empty() {
            let src = span.source_callsite();
            if !src.is_dummy() {
                for (p_span, cnum, path) in &self.pruned_expn_source_spans {
                    if spans_overlap(src, *p_span) {
                        return Err(format!(
                            "{context} references pruned external crate `{}` via macro expansion `{path}`",
                            tcx.crate_name(*cnum),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn check_unevaluated_ty_const_with<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        uv: ty::UnevaluatedConst<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        self.check_def_id(tcx, uv.def, context)?;
        self.check_generic_args_with(tcx, uv.args, context, state, reached_const_roots)?;
        self.check_assoc_item_concrete_trait_impl_chain(
            tcx,
            uv.def,
            uv.args,
            context,
            state,
            reached_const_roots,
        )?;
        if let Some(_trait_did) = tcx.trait_of_assoc(uv.def)
            && is_concrete_generic_args(uv.args)
        {
            if matches!(tcx.def_kind(uv.def), DefKind::AssocConst { .. }) {
                let resolved = ty::Instance::try_resolve(
                    tcx,
                    TypingEnv::fully_monomorphized(),
                    uv.def,
                    uv.args,
                )
                .map_err(|_| {
                    format!(
                        "{context}: failed to resolve concrete trait associated constant `{}`",
                        tcx.def_path_str_with_args(uv.def, uv.args),
                    )
                })?
                .ok_or_else(|| {
                    format!(
                        "{context}: unresolved concrete trait associated constant `{}`",
                        tcx.def_path_str_with_args(uv.def, uv.args),
                    )
                })?;
                let impl_const_did = resolved.def_id();
                self.check_def_id(tcx, impl_const_did, context)?;
                self.check_generic_args_with(
                    tcx,
                    resolved.args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                self.check_instantiated_predicates(
                    tcx,
                    impl_const_did,
                    resolved.args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if let Some(local_impl_const) = impl_const_did.as_local() {
                    reached_const_roots.insert(local_impl_const);
                    if ctfe::has_ctfe_mir(tcx, impl_const_did)
                        && !resolved.args.is_empty()
                        && is_concrete_generic_args(resolved.args)
                    {
                        state.reached_ctfe_instances.push(resolved);
                    }
                    self.check_hir_tree(tcx, local_impl_const, true, state, reached_const_roots)?;
                }
            }
        }
        self.check_instantiated_predicates(
            tcx,
            uv.def,
            uv.args,
            context,
            state,
            reached_const_roots,
        )?;
        if let Some(local) = uv.def.as_local() {
            reached_const_roots.insert(local);
            if ctfe::has_ctfe_mir(tcx, uv.def)
                && !uv.args.is_empty()
                && is_concrete_generic_args(uv.args)
            {
                state.reached_ctfe_instances.push(ty::Instance::new_raw(uv.def, uv.args));
            }
            self.check_hir_tree(tcx, local, true, state, reached_const_roots)?;
        }
        Ok(())
    }

    fn check_ty_const_mentions_with<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        ct: ty::Const<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        for nested in ct.walk() {
            if let Some(ty) = nested.as_type() {
                self.check_single_ty_kind(tcx, ty, context, state, reached_const_roots)?;
            } else if let Some(inner_ct) = nested.as_const()
                && let ty::ConstKind::Unevaluated(uv) = inner_ct.kind()
            {
                self.check_unevaluated_ty_const_with(
                    tcx,
                    uv,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
        }
        Ok(())
    }

    fn check_term_mentions_with<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        term: ty::Term<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if let Some(ty) = term.as_type() {
            self.check_ty_mentions_with(tcx, ty, context, state, reached_const_roots)?;
        } else if let Some(ct) = term.as_const() {
            self.check_ty_const_mentions_with(tcx, ct, context, state, reached_const_roots)?;
        }
        Ok(())
    }

    pub(super) fn check_generic_args_with<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        args: ty::GenericArgsRef<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        for arg in args.iter() {
            for nested in arg.walk() {
                if let Some(ty) = nested.as_type() {
                    self.check_single_ty_kind(tcx, ty, context, state, reached_const_roots)?;
                } else if let Some(ct) = nested.as_const()
                    && let ty::ConstKind::Unevaluated(uv) = ct.kind()
                {
                    self.check_unevaluated_ty_const_with(
                        tcx,
                        uv,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
            }
        }
        Ok(())
    }

    /// Audit a trait definition, its header/clauses (if local), and every
    /// transitive supertrait (`rustc_trait_selection::traits::supertraits`).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/elaborate.rs#L346-L351
    fn check_trait_def_and_supertraits<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        trait_did: DefId,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        self.check_def_id(tcx, trait_did, context)?;
        if let Some(local_trait) = trait_did.as_local() {
            self.check_impl_or_trait_header(tcx, local_trait, false, state, reached_const_roots)?;
        }
        if tcx.def_kind(trait_did) == DefKind::Trait {
            for super_ref in rustc_trait_selection::traits::supertraits(
                tcx,
                ty::Binder::dummy(ty::TraitRef::identity(tcx, trait_did)),
            ) {
                let super_did = super_ref.def_id();
                self.check_def_id(tcx, super_did, context)?;
                self.check_generic_args_with(
                    tcx,
                    super_ref.skip_binder().args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if let Some(local_super) = super_did.as_local() {
                    self.check_impl_or_trait_header(
                        tcx,
                        local_super,
                        false,
                        state,
                        reached_const_roots,
                    )?;
                }
            }
        }
        Ok(())
    }

    /// Resolve a concrete `TraitRef` under `TypingEnv::fully_monomorphized()`
    /// via `SelectionContext::poly_select` and recursively audit the selected
    /// `impl` header, its generic arguments, supertrait obligations, and every
    /// nested `UserDefined` and `Builtin` trait/projection obligation (failing
    /// closed on `Param`/`None`/`Err` and at depth 32).
    pub(super) fn check_concrete_trait_impl_chain<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        trait_ref: ty::TraitRef<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        self.check_concrete_trait_impl_chain_inner(
            tcx,
            trait_ref,
            0,
            context,
            state,
            reached_const_roots,
        )
    }

    /// If `def_id` is a trait associated item (`AssocContainer::Trait`) or a
    /// trait-impl associated item (`AssocContainer::TraitImpl`) instantiated
    /// with concrete generic arguments `args`, resolve and audit the
    /// corresponding concrete `TraitRef` impl chain (including supertraits,
    /// impl/trait associated types, and item bounds).
    pub(super) fn check_assoc_item_concrete_trait_impl_chain<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        args: ty::GenericArgsRef<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        let erased_args = erase_bound_regions(tcx, args);
        if erased_args.references_error() || !is_concrete_generic_args(erased_args) {
            return Ok(());
        }
        let Some(assoc) = tcx.opt_associated_item(def_id) else {
            return Ok(());
        };
        let trait_ref = match assoc.container {
            ty::AssocContainer::Trait => {
                let trait_did = assoc.container_id(tcx);
                ty::TraitRef::from_assoc(tcx, trait_did, erased_args)
            }
            ty::AssocContainer::TraitImpl(_) => {
                let impl_did = assoc.container_id(tcx);
                let impl_header = tcx.impl_trait_header(impl_did);
                if !matches!(impl_header.polarity, ty::ImplPolarity::Positive) {
                    return Ok(());
                }
                let impl_generics_count = tcx.generics_of(impl_did).count();
                if erased_args.len() < impl_generics_count {
                    return Err(format!(
                        "{context}: insufficient generic args ({} < {impl_generics_count}) for \
                         trait-impl item `{}`",
                        erased_args.len(),
                        tcx.def_path_str(def_id),
                    ));
                }
                let impl_args = tcx.mk_args(&erased_args[..impl_generics_count]);
                impl_header.trait_ref.instantiate(tcx, impl_args).skip_norm_wip()
            }
            ty::AssocContainer::InherentImpl => return Ok(()),
        };
        self.check_concrete_trait_impl_chain(tcx, trait_ref, context, state, reached_const_roots)
    }

    fn check_concrete_trait_impl_chain_inner<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        trait_ref: ty::TraitRef<'tcx>,
        depth: usize,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        let trait_ref = erase_bound_regions(tcx, trait_ref);
        self.check_trait_def_and_supertraits(
            tcx,
            trait_ref.def_id,
            context,
            state,
            reached_const_roots,
        )?;
        self.check_generic_args_with(
            tcx,
            trait_ref.args,
            context,
            state,
            reached_const_roots,
        )?;
        if trait_ref.args.references_error() {
            return Ok(());
        }
        if trait_ref.args.has_non_region_infer() {
            return Err(format!(
                "{context}: unresolved inference variable in trait obligation `{trait_ref}`"
            ));
        }
        if !is_concrete_generic_args(trait_ref.args) {
            return Ok(());
        }
        let typing_env = TypingEnv::fully_monomorphized();
        let trait_ref = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(trait_ref))
            .map_err(|_| {
                format!("{context}: failed to normalize concrete trait obligation `{trait_ref}`")
            })?;
        self.check_generic_args_with(
            tcx,
            trait_ref.args,
            context,
            state,
            reached_const_roots,
        )?;
        if trait_ref.args.references_error() {
            return Ok(());
        }
        if trait_ref.args.has_non_region_infer() {
            return Err(format!(
                "{context}: unresolved inference variable in normalized trait obligation `{trait_ref}`"
            ));
        }
        if !is_concrete_generic_args(trait_ref.args) {
            return Ok(());
        }
        if !state.visited_trait_refs.insert((trait_ref.def_id, trait_ref.args)) {
            return Ok(());
        }
        if depth >= 32 {
            return Err(format!(
                "{context}: concrete trait impl chain exceeded depth limit at `{trait_ref}`"
            ));
        }
        if tcx.def_kind(trait_ref.def_id) == DefKind::Trait {
            for super_ref in
                rustc_trait_selection::traits::supertraits(tcx, ty::Binder::dummy(trait_ref))
            {
                let super_tr = tcx.instantiate_bound_regions_with_erased(super_ref);
                if (super_tr.def_id, super_tr.args) != (trait_ref.def_id, trait_ref.args) {
                    self.check_concrete_trait_impl_chain_inner(
                        tcx,
                        super_tr,
                        depth + 1,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
            }
        }
        let (infcx, param_env) =
            tcx.infer_ctxt().ignoring_regions().build_with_typing_env(typing_env);
        let obligation = Obligation::new(
            tcx,
            ObligationCause::dummy(),
            param_env,
            ty::Binder::dummy(ty::TraitPredicate {
                trait_ref,
                polarity: ty::PredicatePolarity::Positive,
            }),
        );
        let selection = {
            let mut selcx = SelectionContext::new(&infcx);
            selcx.poly_select(&obligation)
        };
        match selection {
            Ok(Some(ImplSource::UserDefined(data))) => {
                let ocx = ObligationCtxt::new(&infcx);
                ocx.register_obligations(data.nested.iter().cloned());
                let errors = ocx.evaluate_obligations_error_on_ambiguity();
                if !errors.is_empty() {
                    return Err(format!(
                        "{context}: failed to fulfill nested obligations for `{trait_ref}`: {:?}",
                        errors[0],
                    ));
                }
                let data_args = infcx.resolve_vars_if_possible(data.args);
                if data_args.has_non_region_infer() {
                    return Err(format!(
                        "{context}: unresolved inference variable in impl args `{data_args:?}` \
                         for `{trait_ref}`"
                    ));
                }
                self.check_def_id(tcx, data.impl_def_id, context)?;
                self.check_generic_args_with(
                    tcx,
                    data_args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if let Some(local_impl) = data.impl_def_id.as_local() {
                    self.check_impl_or_trait_header(
                        tcx,
                        local_impl,
                        false,
                        state,
                        reached_const_roots,
                    )?;
                    for assoc in tcx.associated_items(data.impl_def_id).in_definition_order() {
                        if tcx.def_kind(assoc.def_id) == DefKind::AssocTy
                            && let Some(local_assoc) = assoc.def_id.as_local()
                        {
                            self.check_hir_tree(
                                tcx,
                                local_assoc,
                                false,
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                }
                self.audit_trait_assoc_tys_and_item_bounds(
                    tcx,
                    trait_ref,
                    false,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
                self.check_instantiated_predicates_inner(
                    tcx,
                    data.impl_def_id,
                    data_args,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
                for nested in data.nested {
                    let pred = infcx.resolve_vars_if_possible(nested.predicate);
                    if pred.has_non_region_infer() {
                        return Err(format!(
                            "{context}: unresolved inference variable in nested obligation \
                             `{pred}` for `{trait_ref}`"
                        ));
                    }
                    self.check_predicate_inner(
                        tcx,
                        pred,
                        depth + 1,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                Ok(())
            }
            Ok(Some(ImplSource::Builtin(_, nested))) => {
                let ocx = ObligationCtxt::new(&infcx);
                ocx.register_obligations(nested.iter().cloned());
                let errors = ocx.evaluate_obligations_error_on_ambiguity();
                if !errors.is_empty() {
                    return Err(format!(
                        "{context}: failed to fulfill builtin nested obligations for \
                         `{trait_ref}`: {:?}",
                        errors[0],
                    ));
                }
                for nested_obl in nested {
                    let pred = infcx.resolve_vars_if_possible(nested_obl.predicate);
                    if pred.has_non_region_infer() {
                        return Err(format!(
                            "{context}: unresolved inference variable in builtin nested \
                             obligation `{pred}` for `{trait_ref}`"
                        ));
                    }
                    self.check_predicate_inner(
                        tcx,
                        pred,
                        depth + 1,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                if tcx.is_lang_item(trait_ref.def_id, hir::LangItem::Destruct) {
                    self.check_drop_ty(
                        tcx,
                        trait_ref.self_ty(),
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                self.audit_trait_assoc_tys_and_item_bounds(
                    tcx,
                    trait_ref,
                    false,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
                Ok(())
            }
            Ok(Some(ImplSource::Param(..))) => Err(format!(
                "{context}: concrete trait obligation `{trait_ref}` resolved via ParamEnv"
            )),
            Ok(None) | Err(_) => Err(format!(
                "{context}: failed to resolve concrete trait obligation `{trait_ref}`"
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_assoc_projection_inner<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        assoc_did: DefId,
        proj_args: ty::GenericArgsRef<'tcx>,
        term: ty::Term<'tcx>,
        depth: usize,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        self.check_def_id(tcx, assoc_did, context)?;
        self.check_generic_args_with(tcx, proj_args, context, state, reached_const_roots)?;
        self.check_term_mentions_with(tcx, term, context, state, reached_const_roots)?;
        self.check_instantiated_predicates_inner(
            tcx,
            assoc_did,
            proj_args,
            depth,
            context,
            state,
            reached_const_roots,
        )?;
        if let Some(local_assoc) = assoc_did.as_local() {
            self.check_hir_tree(tcx, local_assoc, false, state, reached_const_roots)?;
        }
        if proj_args.references_error() {
            return Ok(());
        }
        if proj_args.has_non_region_infer() {
            return Err(format!(
                "{context}: unresolved inference variable in associated projection `{}`",
                tcx.def_path_str_with_args(assoc_did, proj_args),
            ));
        }
        let proj_args = erase_bound_regions(tcx, proj_args);
        if let Some(trait_did) = tcx.trait_of_assoc(assoc_did) {
            self.check_trait_def_and_supertraits(
                tcx,
                trait_did,
                context,
                state,
                reached_const_roots,
            )?;
            if is_concrete_generic_args(proj_args) {
                let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, proj_args);
                self.check_concrete_trait_impl_chain_inner(
                    tcx,
                    trait_ref,
                    depth,
                    context,
                    state,
                    reached_const_roots,
                )?;
                match tcx.def_kind(assoc_did) {
                    DefKind::AssocTy => {
                        let resolved = self.try_check_concrete_assoc_ty_impl_inner(
                            tcx,
                            assoc_did,
                            proj_args,
                            depth,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                        if !resolved {
                            return Err(format!(
                                "{context}: failed to resolve concrete associated type `{}`",
                                tcx.def_path_str_with_args(assoc_did, proj_args),
                            ));
                        }
                    }
                    DefKind::AssocConst { .. } => {
                        let typing_env = TypingEnv::fully_monomorphized();
                        let inst =
                            ty::Instance::try_resolve(tcx, typing_env, assoc_did, proj_args)
                                .map_err(|_| {
                                    format!(
                                        "{context}: failed to resolve concrete associated const `{}`",
                                        tcx.def_path_str_with_args(assoc_did, proj_args),
                                    )
                                })?
                                .ok_or_else(|| {
                                    format!(
                                        "{context}: unresolved concrete associated const `{}`",
                                        tcx.def_path_str_with_args(assoc_did, proj_args),
                                    )
                                })?;
                        self.check_def_id(tcx, inst.def_id(), context)?;
                        self.check_generic_args_with(
                            tcx,
                            inst.args,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                        self.check_instantiated_predicates_inner(
                            tcx,
                            inst.def_id(),
                            inst.args,
                            depth + 1,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                        if let Some(local) = inst.def_id().as_local() {
                            reached_const_roots.insert(local);
                            if !inst.args.is_empty() && is_concrete_generic_args(inst.args) {
                                state.reached_ctfe_instances.push(inst);
                            }
                            self.check_hir_tree(tcx, local, true, state, reached_const_roots)?;
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn check_clause_kind_inner<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        clause_kind: ty::ClauseKind<'tcx>,
        depth: usize,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        match clause_kind {
            ty::ClauseKind::Trait(pred) => {
                self.check_concrete_trait_impl_chain_inner(
                    tcx,
                    pred.trait_ref,
                    depth,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
            ty::ClauseKind::Projection(pred) => {
                self.check_assoc_projection_inner(
                    tcx,
                    pred.projection_term.def_id(),
                    pred.projection_term.args,
                    pred.term,
                    depth,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
            ty::ClauseKind::HostEffect(pred) => {
                self.check_trait_def_and_supertraits(
                    tcx,
                    pred.trait_ref.def_id,
                    context,
                    state,
                    reached_const_roots,
                )?;
                self.check_generic_args_with(
                    tcx,
                    pred.trait_ref.args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                self.check_concrete_trait_impl_chain_inner(
                    tcx,
                    pred.trait_ref,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
            ty::ClauseKind::TypeOutlives(pred) => {
                self.check_ty_mentions_with(tcx, pred.0, context, state, reached_const_roots)?;
            }
            ty::ClauseKind::ConstArgHasType(ct, ty) => {
                self.check_ty_const_mentions_with(tcx, ct, context, state, reached_const_roots)?;
                self.check_ty_mentions_with(tcx, ty, context, state, reached_const_roots)?;
            }
            ty::ClauseKind::ConstEvaluatable(ct) => {
                self.check_ty_const_mentions_with(tcx, ct, context, state, reached_const_roots)?;
            }
            ty::ClauseKind::WellFormed(term) => {
                self.check_term_mentions_with(tcx, term, context, state, reached_const_roots)?;
            }
            ty::ClauseKind::RegionOutlives(_) | ty::ClauseKind::UnstableFeature(_) => {}
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn check_predicate_inner<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        pred: ty::Predicate<'tcx>,
        depth: usize,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        match tcx.instantiate_bound_regions_with_erased(pred.kind()) {
            ty::PredicateKind::Clause(clause_kind) => self.check_clause_kind_inner(
                tcx,
                clause_kind,
                depth,
                context,
                state,
                reached_const_roots,
            ),
            ty::PredicateKind::NormalizesTo(nt) => self.check_assoc_projection_inner(
                tcx,
                nt.alias.def_id(),
                nt.alias.args,
                nt.term,
                depth,
                context,
                state,
                reached_const_roots,
            ),
            ty::PredicateKind::AliasRelate(t1, t2, _) => {
                self.check_term_mentions_with(tcx, t1, context, state, reached_const_roots)?;
                self.check_term_mentions_with(tcx, t2, context, state, reached_const_roots)
            }
            ty::PredicateKind::Subtype(st) => {
                self.check_ty_mentions_with(tcx, st.a, context, state, reached_const_roots)?;
                self.check_ty_mentions_with(tcx, st.b, context, state, reached_const_roots)
            }
            ty::PredicateKind::Coerce(co) => {
                self.check_ty_mentions_with(tcx, co.a, context, state, reached_const_roots)?;
                self.check_ty_mentions_with(tcx, co.b, context, state, reached_const_roots)
            }
            ty::PredicateKind::ConstEquate(c1, c2) => {
                self.check_ty_const_mentions_with(tcx, c1, context, state, reached_const_roots)?;
                self.check_ty_const_mentions_with(tcx, c2, context, state, reached_const_roots)
            }
            ty::PredicateKind::DynCompatible(did) => {
                self.check_trait_def_and_supertraits(tcx, did, context, state, reached_const_roots)
            }
            ty::PredicateKind::Ambiguous => Err(format!(
                "{context}: ambiguous trait predicate `{pred}` cannot be isolated under \
                 --extern pruning"
            )),
        }
    }

    /// Elaborate `tcx.predicates_of(def_id).instantiate(tcx, args)` and audit
    /// every concrete trait/projection obligation (including higher-ranked
    /// clauses after erasing bound regions).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/mod.rs#L1962-L1969
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_type_ir/src/elaborate.rs#L84-L87
    pub(super) fn check_instantiated_predicates<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        args: ty::GenericArgsRef<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        self.check_instantiated_predicates_inner(
            tcx,
            def_id,
            args,
            0,
            context,
            state,
            reached_const_roots,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_instantiated_predicates_inner<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        args: ty::GenericArgsRef<'tcx>,
        depth: usize,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() || args.references_error() {
            return Ok(());
        }
        let args = erase_bound_regions(tcx, args);
        if !state.visited_pred_insts.insert((def_id, args)) {
            return Ok(());
        }
        let inst_preds: Vec<ty::Clause<'tcx>> = tcx
            .predicates_of(def_id)
            .instantiate(tcx, args)
            .predicates
            .into_iter()
            .map(|p| p.skip_norm_wip())
            .collect();
        for clause in rustc_trait_selection::traits::elaborate(tcx, inst_preds) {
            let clause_kind = tcx.instantiate_bound_regions_with_erased(clause.kind());
            self.check_clause_kind_inner(
                tcx,
                clause_kind,
                depth,
                context,
                state,
                reached_const_roots,
            )?;
        }
        Ok(())
    }

    /// Resolve a concrete trait projection `(assoc_did, args)` via
    /// `codegen_select_candidate` so only the actually selected impl's
    /// associated type (or inherited default trait associated type under
    /// `associated_type_defaults`), its instantiated predicates and RHS type,
    /// and its enclosing impl header & nested obligations are checked. Returns
    /// `Ok(true)` if resolved cleanly, `Ok(false)` if polymorphic/unresolved
    /// and a fallback scan is needed.
    fn try_check_concrete_assoc_ty_impl<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        assoc_did: DefId,
        args: ty::GenericArgsRef<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<bool> {
        self.try_check_concrete_assoc_ty_impl_inner(
            tcx,
            assoc_did,
            args,
            0,
            context,
            state,
            reached_const_roots,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn try_check_concrete_assoc_ty_impl_inner<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        assoc_did: DefId,
        args: ty::GenericArgsRef<'tcx>,
        depth: usize,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<bool> {
        let Some(trait_did) = tcx.trait_of_assoc(assoc_did) else {
            return Ok(false);
        };
        if args.has_non_region_infer() {
            return Err(format!(
                "{context}: unresolved inference variable in associated type `{}`",
                tcx.def_path_str_with_args(assoc_did, args),
            ));
        }
        let erased_args = erase_bound_regions(tcx, args);
        if !is_concrete_generic_args(erased_args) {
            return Ok(false);
        }
        let key = (assoc_did, erased_args);
        if let Some(&resolved) = state.visited_assoc_impls.get(&key) {
            return Ok(resolved);
        }
        if depth >= 32 {
            return Err(format!(
                "{context}: concrete associated type resolution exceeded depth limit at `{}`",
                tcx.def_path_str_with_args(assoc_did, erased_args),
            ));
        }
        let typing_env = TypingEnv::fully_monomorphized();
        let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, erased_args);
        let erased = tcx.erase_and_anonymize_regions(trait_ref);
        let Ok(erased) =
            tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(erased))
        else {
            state.visited_assoc_impls.insert(key, false);
            return Ok(false);
        };
        match tcx.codegen_select_candidate(typing_env.as_query_input(erased)) {
            Ok(ImplSource::UserDefined(data)) => {
                if data.args.has_non_region_infer() {
                    return Err(format!(
                        "{context}: unresolved inference variable in associated type impl args \
                         for `{}`",
                        tcx.def_path_str_with_args(assoc_did, erased_args),
                    ));
                }
                state.visited_assoc_impls.insert(key, true);
                self.check_concrete_trait_impl_chain_inner(
                    tcx,
                    erased,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
                let trait_generics_count = tcx.generics_of(trait_did).count();
                let gat_own_args = erased_args.get(trait_generics_count..).unwrap_or(&[]);
                let erased_data_args = tcx.erase_and_anonymize_regions(data.args);
                // Unconditionally audit the trait associated-type declaration
                // and its instantiated predicates/bounds before inspecting the
                // selected impl item so trait-level `where` clauses (e.g.
                // `type Out where (): dep::DepMarker;`) are checked even when
                // the impl overrides the associated type.
                self.check_def_id(tcx, assoc_did, context)?;
                if let Some(local_trait_assoc) = assoc_did.as_local() {
                    self.check_hir_tree(
                        tcx,
                        local_trait_assoc,
                        false,
                        state,
                        reached_const_roots,
                    )?;
                }
                self.check_instantiated_predicates_inner(
                    tcx,
                    assoc_did,
                    erased_args,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
                let mut found_in_impl = false;
                for assoc in tcx.associated_items(data.impl_def_id).in_definition_order() {
                    if assoc.trait_item_def_id() == Some(assoc_did) {
                        found_in_impl = true;
                        self.check_def_id(tcx, assoc.def_id, context)?;
                        if let Some(local_assoc) = assoc.def_id.as_local() {
                            self.check_hir_tree(
                                tcx,
                                local_assoc,
                                false,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        let impl_assoc_args = tcx.mk_args_from_iter(
                            erased_data_args.iter().chain(gat_own_args.iter().copied()),
                        );
                        self.check_instantiated_predicates_inner(
                            tcx,
                            assoc.def_id,
                            impl_assoc_args,
                            depth + 1,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                        if tcx.def_kind(assoc.def_id) == DefKind::AssocTy
                            && tcx.defaultness(assoc.def_id).has_value()
                        {
                            let rhs_ty = tcx
                                .type_of(assoc.def_id)
                                .instantiate(tcx, impl_assoc_args)
                                .skip_norm_wip();
                            self.check_ty_mentions_with(
                                tcx,
                                rhs_ty,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                }
                if !found_in_impl {
                    // Inherited default associated type under
                    // `--allow-unstable-feature=associated_type_defaults`.
                    if tcx.def_kind(assoc_did) == DefKind::AssocTy
                        && tcx.defaultness(assoc_did).has_value()
                    {
                        let default_ty = tcx
                            .type_of(assoc_did)
                            .instantiate(tcx, erased_args)
                            .skip_norm_wip();
                        self.check_ty_mentions_with(
                            tcx,
                            default_ty,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
                Ok(true)
            }
            Ok(ImplSource::Param(..)) => {
                state.visited_assoc_impls.insert(key, false);
                Ok(false)
            }
            Ok(_) => {
                state.visited_assoc_impls.insert(key, true);
                self.check_concrete_trait_impl_chain_inner(
                    tcx,
                    erased,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
                Ok(true)
            }
            Err(_) => {
                state.visited_assoc_impls.insert(key, false);
                Ok(false)
            }
        }
    }

    fn check_single_ty_kind<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        ty: ty::Ty<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        match *ty.kind() {
            ty::Adt(adt, args) => {
                self.check_def_id(tcx, adt.did(), context)?;
                if let Some(local) = adt.did().as_local() {
                    self.check_hir_tree(tcx, local, false, state, reached_const_roots)?;
                }
                self.check_instantiated_predicates(
                    tcx,
                    adt.did(),
                    args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if !args.references_error() {
                    let erased_args = erase_bound_regions(tcx, args);
                    if state.visited_adt_fields.insert((adt.did(), erased_args)) {
                        let same_adt_depth = state
                            .active_adt_fields
                            .iter()
                            .filter(|&&d| d == adt.did())
                            .count();
                        if state.active_adt_fields.len() >= 64 || same_adt_depth >= 16 {
                            return Err(format!(
                                "{context}: ADT field isolation exceeded depth limit at `{}`",
                                tcx.def_path_str(adt.did()),
                            ));
                        }
                        state.active_adt_fields.push(adt.did());
                        let field_res = (|| -> extract::Result<()> {
                            let is_concrete = is_concrete_generic_args(erased_args);
                            for field in adt.all_fields() {
                                let field_ty_binder = field.ty(tcx, erased_args);
                                let raw_field_ty = field_ty_binder.skip_norm_wip();
                                self.check_ty_mentions_with(
                                    tcx,
                                    raw_field_ty,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                                if is_concrete {
                                    let norm_field_ty = tcx
                                        .try_normalize_erasing_regions(
                                            TypingEnv::fully_monomorphized(),
                                            field_ty_binder,
                                        )
                                        .map_err(|_| {
                                            format!(
                                                "{context}: failed to normalize concrete ADT \
                                                 field `{}` of `{}`",
                                                field.name,
                                                tcx.def_path_str_with_args(adt.did(), erased_args),
                                            )
                                        })?;
                                    if norm_field_ty != raw_field_ty {
                                        self.check_ty_mentions_with(
                                            tcx,
                                            norm_field_ty,
                                            context,
                                            state,
                                            reached_const_roots,
                                        )?;
                                    }
                                    if adt.is_union() {
                                        self.check_union_field_wf_ty(
                                            tcx,
                                            adt.did().as_local(),
                                            TypingEnv::fully_monomorphized(),
                                            norm_field_ty,
                                            context,
                                            state,
                                            reached_const_roots,
                                        )?;
                                    }
                                }
                            }
                            Ok(())
                        })();
                        state.active_adt_fields.pop();
                        field_res?;
                    }
                }
            }
            ty::FnDef(did, args) => {
                self.check_def_id(tcx, did, context)?;
                if let Some(local) = did.as_local()
                    && matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn)
                {
                    self.check_fn_signature(
                        tcx,
                        local,
                        "referenced function",
                        state,
                        reached_const_roots,
                    )?;
                }
                let erased_args = erase_bound_regions(tcx, args);
                self.check_assoc_item_concrete_trait_impl_chain(
                    tcx,
                    did,
                    erased_args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if tcx.trait_of_assoc(did).is_some()
                    && is_concrete_generic_args(erased_args)
                    && let Ok(Some(inst)) = ty::Instance::try_resolve(
                        tcx,
                        TypingEnv::fully_monomorphized(),
                        did,
                        erased_args,
                    )
                    && inst.def_id() != did
                {
                    self.check_def_id(tcx, inst.def_id(), context)?;
                    if let Some(local) = inst.def_id().as_local()
                        && matches!(tcx.def_kind(local), DefKind::Fn | DefKind::AssocFn)
                    {
                        self.check_fn_signature(
                            tcx,
                            local,
                            "referenced function",
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
                self.check_instantiated_predicates(
                    tcx,
                    did,
                    erased_args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if !erased_args.references_error() {
                    if state.visited_fn_sig_insts.insert((did, erased_args)) {
                        let fn_sig = tcx.instantiate_bound_regions_with_erased(
                            tcx.fn_sig(did).instantiate(tcx, erased_args).skip_norm_wip(),
                        );
                        for sig_ty in fn_sig.inputs_and_output.iter() {
                            self.check_ty_mentions_with(
                                tcx,
                                sig_ty,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                }
            }
            ty::Closure(did, _)
            | ty::Coroutine(did, _)
            | ty::CoroutineClosure(did, _)
            | ty::CoroutineWitness(did, _) => {
                self.check_def_id(tcx, did, context)?;
            }
            ty::Alias(alias_ty) => {
                let did = alias_ty.kind.def_id();
                self.check_def_id(tcx, did, context)?;
                match tcx.def_kind(did) {
                    DefKind::AssocTy => {
                        if let Some(local) = did.as_local() {
                            self.check_hir_tree(tcx, local, false, state, reached_const_roots)?;
                        }
                        self.check_instantiated_predicates(
                            tcx,
                            did,
                            alias_ty.args,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                        if alias_ty.args.has_non_region_infer() {
                            return Err(format!(
                                "{context}: unresolved inference variable in associated type `{}`",
                                tcx.def_path_str_with_args(did, alias_ty.args),
                            ));
                        }
                        let erased_args = erase_bound_regions(tcx, alias_ty.args);
                        if let Some(trait_did) = tcx.trait_of_assoc(did) {
                            self.check_trait_def_and_supertraits(
                                tcx,
                                trait_did,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            if is_concrete_generic_args(erased_args) {
                                let resolved = self.try_check_concrete_assoc_ty_impl(
                                    tcx,
                                    did,
                                    erased_args,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                                if !resolved {
                                    return Err(format!(
                                        "{context}: failed to resolve concrete associated type \
                                         `{}`",
                                        tcx.def_path_str_with_args(did, erased_args)
                                    ));
                                }
                            }
                        } else if !erased_args.references_error()
                            && state.visited_aliases.insert((did, erased_args))
                        {
                            // Inherent associated type under
                            // `inherent_associated_types`: audit its
                            // instantiated RHS directly.
                            let rhs =
                                tcx.type_of(did).instantiate(tcx, erased_args).skip_norm_wip();
                            self.check_ty_mentions_with(
                                tcx,
                                rhs,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                    DefKind::OpaqueTy => {
                        let erased_args = erase_bound_regions(tcx, alias_ty.args);
                        if state.visited_aliases.insert((did, erased_args)) {
                            let bounds: Vec<ty::Clause<'tcx>> = tcx
                                .item_bounds(did)
                                .instantiate(tcx, erased_args)
                                .skip_norm_wip()
                                .iter()
                                .collect();
                            for clause in rustc_trait_selection::traits::elaborate(tcx, bounds) {
                                let clause_kind =
                                    tcx.instantiate_bound_regions_with_erased(clause.kind());
                                self.check_clause_kind_inner(
                                    tcx,
                                    clause_kind,
                                    0,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                            let hidden_ty =
                                tcx.type_of(did).instantiate(tcx, erased_args).skip_norm_wip();
                            self.check_ty_mentions_with(
                                tcx,
                                hidden_ty,
                                "opaque hidden type",
                                state,
                                reached_const_roots,
                            )?;
                            if let Some(local_opaque) = did.as_local() {
                                self.check_span(
                                    tcx,
                                    tcx.def_span(local_opaque),
                                    "opaque type span",
                                )?;
                                match tcx.opt_local_parent(local_opaque) {
                                    Some(parent)
                                        if matches!(
                                            tcx.def_kind(parent),
                                            DefKind::Fn | DefKind::AssocFn
                                        ) =>
                                    {
                                        // Audit the defining function body so
                                        // RPIT hidden types (even behind
                                        // `--assume-stub`) cannot leak folded
                                        // pruned-extern constants or macros.
                                        self.check_hir_tree(
                                            tcx,
                                            parent,
                                            false,
                                            state,
                                            reached_const_roots,
                                        )?;
                                    }
                                    _ => {
                                        return Err(format!(
                                            "{context}: non-RPIT local opaque type `{}` cannot be \
                                             isolated under --extern pruning",
                                            tcx.def_path_str(did)
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    DefKind::TyAlias => {
                        let erased_args = erase_bound_regions(tcx, alias_ty.args);
                        if state.visited_aliases.insert((did, erased_args)) {
                            if let Some(local) = did.as_local() {
                                self.check_hir_tree(
                                    tcx,
                                    local,
                                    false,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                            self.check_instantiated_predicates(
                                tcx,
                                did,
                                erased_args,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            let rhs =
                                tcx.type_of(did).instantiate(tcx, erased_args).skip_norm_wip();
                            self.check_ty_mentions_with(
                                tcx,
                                rhs,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                    _ => {}
                }
            }
            ty::Foreign(did) => self.check_def_id(tcx, did, context)?,
            ty::Dynamic(preds, ..) => {
                let dyn_key = erase_bound_regions(tcx, ty);
                if !state.visited_dyn_tys.insert(dyn_key) {
                    return Ok(());
                }
                let erased_preds: Vec<ty::ExistentialPredicate<'tcx>> = preds
                    .iter()
                    .map(|pred| {
                        erase_bound_regions(tcx, tcx.instantiate_bound_regions_with_erased(pred))
                    })
                    .collect();
                // Collect every concrete `ExistentialPredicate::Projection`
                // binding first so substitutions apply across all positions of
                // `predicates_of(tr.def_id)` (including supertraits),
                // `predicates_of(proj.def_id)`, and `item_bounds(proj.def_id)`
                // (covering `PartialEq<Self::Out>`, `(Self::Out,): Helper`, and
                // multi-projection bounds such as `type A: Helper<Self::B>`).
                let mut proj_replacements: Vec<(ty::Ty<'tcx>, ty::Ty<'tcx>)> = Vec::new();
                for &ep in &erased_preds {
                    if let ty::ExistentialPredicate::Projection(proj) = ep {
                        let identity_args = ty::GenericArgs::identity_for_item(tcx, proj.def_id);
                        if proj.args.len() + 1 != identity_args.len() {
                            return Err(format!(
                                "{context}: unexpected generic arity on dynamic projection `{}`",
                                tcx.def_path_str(proj.def_id),
                            ));
                        }
                        let proj_full_args = tcx.mk_args_from_iter(
                            std::iter::once(identity_args[0]).chain(proj.args.iter()),
                        );
                        if let ty::TermKind::Ty(term_ty) = proj.term.kind()
                            && !term_ty.has_non_region_param()
                            && !term_ty.has_non_region_infer()
                            && !term_ty.has_escaping_bound_vars()
                            && !has_bound_ty_or_const(term_ty.into())
                            && !term_ty.references_error()
                        {
                            let self_proj_ty = erase_bound_regions(
                                tcx,
                                ty::Ty::new_projection(tcx, proj.def_id, proj_full_args),
                            );
                            proj_replacements
                                .push((self_proj_ty, erase_bound_regions(tcx, term_ty)));
                        }
                    }
                }
                for ep in erased_preds {
                    match ep {
                        ty::ExistentialPredicate::Trait(tr) => {
                            self.check_trait_def_and_supertraits(
                                tcx,
                                tr.def_id,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            let tr_identity = ty::GenericArgs::identity_for_item(tcx, tr.def_id);
                            if tr.args.len() + 1 != tr_identity.len() {
                                return Err(format!(
                                    "{context}: unexpected generic arity on dynamic trait `{}`",
                                    tcx.def_path_str(tr.def_id),
                                ));
                            }
                            let full_args = tcx.mk_args_from_iter(
                                std::iter::once(tr_identity[0]).chain(tr.args.iter()),
                            );
                            self.check_instantiated_predicates(
                                tcx,
                                tr.def_id,
                                full_args,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            if !proj_replacements.is_empty() {
                                let mut seen_traits: HashSet<(DefId, ty::GenericArgsRef<'tcx>)> =
                                    HashSet::new();
                                let mut trait_queue: Vec<(DefId, ty::GenericArgsRef<'tcx>)> =
                                    vec![(tr.def_id, erase_bound_regions(tcx, full_args))];
                                let mut all_clauses: Vec<ty::Clause<'tcx>> = Vec::new();
                                while let Some((cur_did, cur_args)) = trait_queue.pop() {
                                    if !seen_traits.insert((cur_did, cur_args)) {
                                        continue;
                                    }
                                    let inst_preds: Vec<ty::Clause<'tcx>> = tcx
                                        .predicates_of(cur_did)
                                        .instantiate(tcx, cur_args)
                                        .predicates
                                        .into_iter()
                                        .map(|p| p.skip_norm_wip())
                                        .collect();
                                    for clause in
                                        rustc_trait_selection::traits::elaborate(tcx, inst_preds)
                                    {
                                        if let ty::ClauseKind::Trait(super_tr) =
                                            erase_bound_regions(
                                                tcx,
                                                tcx.instantiate_bound_regions_with_erased(
                                                    clause.kind(),
                                                ),
                                            )
                                            && super_tr.polarity == ty::PredicatePolarity::Positive
                                            && super_tr.trait_ref.self_ty()
                                                == tr_identity.type_at(0)
                                        {
                                            let super_args =
                                                erase_bound_regions(tcx, super_tr.trait_ref.args);
                                            if !seen_traits
                                                .contains(&(super_tr.def_id(), super_args))
                                            {
                                                trait_queue.push((super_tr.def_id(), super_args));
                                            }
                                        }
                                        all_clauses.push(clause);
                                    }
                                }
                                for clause in all_clauses {
                                    let clause_kind = erase_bound_regions(
                                        tcx,
                                        tcx.instantiate_bound_regions_with_erased(clause.kind()),
                                    );
                                    let replaced =
                                        replace_projections(tcx, clause_kind, &proj_replacements);
                                    if replaced != clause_kind {
                                        self.check_clause_kind_inner(
                                            tcx,
                                            replaced,
                                            0,
                                            context,
                                            state,
                                            reached_const_roots,
                                        )?;
                                    }
                                }
                            }
                        }
                        ty::ExistentialPredicate::Projection(proj) => {
                            self.check_def_id(tcx, proj.def_id, context)?;
                            let identity_args =
                                ty::GenericArgs::identity_for_item(tcx, proj.def_id);
                            let proj_full_args = tcx.mk_args_from_iter(
                                std::iter::once(identity_args[0]).chain(proj.args.iter()),
                            );
                            let key = (
                                proj.def_id,
                                tcx.erase_and_anonymize_regions(proj.args),
                                tcx.erase_and_anonymize_regions(proj.term),
                            );
                            if state.visited_existential_projs.insert(key) {
                                if let Some(local_assoc) = proj.def_id.as_local() {
                                    self.check_hir_tree(
                                        tcx,
                                        local_assoc,
                                        false,
                                        state,
                                        reached_const_roots,
                                    )?;
                                }
                                self.check_instantiated_predicates(
                                    tcx,
                                    proj.def_id,
                                    proj_full_args,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                            let mut clauses: Vec<ty::Clause<'tcx>> = tcx
                                .item_bounds(proj.def_id)
                                .instantiate(tcx, proj_full_args)
                                .skip_norm_wip()
                                .iter()
                                .collect();
                            clauses.extend(
                                tcx.predicates_of(proj.def_id)
                                    .instantiate(tcx, proj_full_args)
                                    .predicates
                                    .into_iter()
                                    .map(|p| p.skip_norm_wip()),
                            );
                            for clause in rustc_trait_selection::traits::elaborate(tcx, clauses) {
                                let clause_kind = erase_bound_regions(
                                    tcx,
                                    tcx.instantiate_bound_regions_with_erased(clause.kind()),
                                );
                                self.check_clause_kind_inner(
                                    tcx,
                                    clause_kind,
                                    0,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                                let replaced =
                                    replace_projections(tcx, clause_kind, &proj_replacements);
                                if replaced != clause_kind {
                                    self.check_clause_kind_inner(
                                        tcx,
                                        replaced,
                                        0,
                                        context,
                                        state,
                                        reached_const_roots,
                                    )?;
                                }
                            }
                        }
                        ty::ExistentialPredicate::AutoTrait(did) => {
                            self.check_trait_def_and_supertraits(
                                tcx,
                                did,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    pub(super) fn check_ty_mentions_with<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        ty: ty::Ty<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        for arg in ty.walk() {
            if let Some(nested) = arg.as_type() {
                self.check_single_ty_kind(tcx, nested, context, state, reached_const_roots)?;
            } else if let Some(ct) = arg.as_const()
                && let ty::ConstKind::Unevaluated(uv) = ct.kind()
            {
                self.check_unevaluated_ty_const_with(
                    tcx,
                    uv,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
        }
        Ok(())
    }

    fn check_clauses_of<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def: LocalDefId,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        let preds = tcx.predicates_of(def).predicates;
        let mut raw_clauses = Vec::with_capacity(preds.len());
        for (clause, span) in preds {
            self.check_span(tcx, *span, context)?;
            raw_clauses.push(*clause);
        }
        for clause in rustc_trait_selection::traits::elaborate(tcx, raw_clauses) {
            let clause_kind = tcx.instantiate_bound_regions_with_erased(clause.kind());
            self.check_clause_kind_inner(
                tcx,
                clause_kind,
                0,
                context,
                state,
                reached_const_roots,
            )?;
        }
        Ok(())
    }

    /// Audit all vtable entries of `root_trait_ref` and supertrait `TraitVPtr`
    /// chains via `tcx.vtable_entries`.
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L1559-L1562
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/vtable.rs#L13-L25
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_monomorphize/src/collector.rs#L1220-L1245
    fn check_vtable_entries<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        root_trait_ref: ty::TraitRef<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        let mut worklist = vec![tcx.erase_and_anonymize_regions(root_trait_ref)];
        let mut seen = HashSet::new();
        while let Some(trait_ref) = worklist.pop() {
            if trait_ref.args.references_error()
                || trait_ref.args.has_non_region_infer()
                || !is_concrete_generic_args(trait_ref.args)
            {
                return Err(format!(
                    "{context}: non-concrete vtable trait `{trait_ref}` cannot be isolated under \
                     --extern pruning"
                ));
            }
            let trait_ref = tcx
                .try_normalize_erasing_regions(
                    TypingEnv::fully_monomorphized(),
                    ty::Unnormalized::new(trait_ref),
                )
                .map_err(|_| {
                    format!("{context}: failed to normalize vtable trait `{trait_ref}`")
                })?;
            if trait_ref.args.references_error()
                || trait_ref.args.has_non_region_infer()
                || !is_concrete_generic_args(trait_ref.args)
            {
                return Err(format!(
                    "{context}: normalized vtable trait `{trait_ref}` remains non-concrete"
                ));
            }
            if !seen.insert((trait_ref.def_id, trait_ref.args)) {
                continue;
            }
            self.check_concrete_trait_impl_chain(
                tcx,
                trait_ref,
                context,
                state,
                reached_const_roots,
            )?;
            for entry in tcx.vtable_entries(trait_ref) {
                match *entry {
                    VtblEntry::Method(instance) => {
                        self.check_def_id(tcx, instance.def_id(), context)?;
                        self.check_generic_args_with(
                            tcx,
                            instance.args,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                        self.check_instantiated_predicates(
                            tcx,
                            instance.def_id(),
                            instance.args,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                        if let Some(local) = instance.def_id().as_local() {
                            self.check_hir_tree(tcx, local, false, state, reached_const_roots)?;
                        }
                        if !is_concrete_generic_args(instance.args) {
                            return Err(format!(
                                "{context}: non-concrete vtable method `{}` cannot be isolated \
                                 under --extern pruning",
                                tcx.def_path_str_with_args(instance.def_id(), instance.args),
                            ));
                        }
                        if should_enqueue_aux_instance(tcx, instance) {
                            state.reached_aux_instances.push(instance);
                        }
                        if !instance.def_id().is_local() {
                            self.check_external_callable_traits(
                                tcx,
                                instance.def_id(),
                                instance.args,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            for arg_ty in instance.args.types() {
                                self.check_drop_ty(
                                    tcx,
                                    arg_ty,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                        }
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

    fn check_const_alloc<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        alloc_id: AllocId,
        seen: &mut BTreeSet<AllocId>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !seen.insert(alloc_id) {
            return Ok(());
        }
        match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Static(did) => {
                self.check_def_id(tcx, did, context)?;
                if let Some(local) = did.as_local() {
                    reached_const_roots.insert(local);
                    self.check_hir_tree(tcx, local, true, state, reached_const_roots)?;
                }
                Ok(())
            }
            GlobalAlloc::Function { instance } => {
                self.check_def_id(tcx, instance.def_id(), context)?;
                self.check_generic_args_with(
                    tcx,
                    instance.args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                self.check_instantiated_predicates(
                    tcx,
                    instance.def_id(),
                    instance.args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if !is_concrete_generic_args(instance.args) {
                    return Err(format!(
                        "{context}: non-concrete constant function allocation `{}` cannot be \
                         isolated under --extern pruning",
                        tcx.def_path_str_with_args(instance.def_id(), instance.args),
                    ));
                }
                if should_enqueue_aux_instance(tcx, instance) {
                    state.reached_aux_instances.push(instance);
                }
                if !instance.def_id().is_local() {
                    self.check_external_callable_traits(
                        tcx,
                        instance.def_id(),
                        instance.args,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    for arg_ty in instance.args.types() {
                        self.check_drop_ty(tcx, arg_ty, context, state, reached_const_roots)?;
                    }
                }
                Ok(())
            }
            GlobalAlloc::VTable(vtable_ty, dyn_ty) => {
                let vtable_ty = erase_bound_regions(tcx, vtable_ty);
                self.check_ty_mentions_with(tcx, vtable_ty, context, state, reached_const_roots)?;
                self.check_drop_ty(tcx, vtable_ty, context, state, reached_const_roots)?;
                let concrete_vtable_ty = !vtable_ty.has_non_region_param()
                    && !vtable_ty.has_non_region_infer()
                    && !vtable_ty.has_escaping_bound_vars()
                    && !vtable_ty.references_error();
                for pred in dyn_ty.iter() {
                    match erase_bound_regions(tcx, pred.skip_binder()) {
                        ty::ExistentialPredicate::Trait(tr) => {
                            self.check_trait_def_and_supertraits(
                                tcx,
                                tr.def_id,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            self.check_generic_args_with(
                                tcx,
                                tr.args,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        ty::ExistentialPredicate::Projection(proj) => {
                            self.check_def_id(tcx, proj.def_id, context)?;
                            self.check_generic_args_with(
                                tcx,
                                proj.args,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            self.check_term_mentions_with(
                                tcx,
                                proj.term,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            if concrete_vtable_ty {
                                let proj_pred = erase_bound_regions(
                                    tcx,
                                    tcx.instantiate_bound_regions_with_erased(
                                        pred.rebind(proj).with_self_ty(tcx, vtable_ty),
                                    ),
                                );
                                self.check_clause_kind_inner(
                                    tcx,
                                    ty::ClauseKind::Projection(proj_pred),
                                    0,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                        }
                        ty::ExistentialPredicate::AutoTrait(did) => {
                            self.check_trait_def_and_supertraits(
                                tcx,
                                did,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            let auto_ref = ty::TraitRef::new(tcx, did, [vtable_ty]);
                            self.check_concrete_trait_impl_chain(
                                tcx,
                                auto_ref,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                }
                if let Some(principal) = dyn_ty.principal() {
                    let trait_ref = erase_bound_regions(
                        tcx,
                        tcx.instantiate_bound_regions_with_erased(
                            principal.with_self_ty(tcx, vtable_ty),
                        ),
                    );
                    self.check_vtable_entries(
                        tcx,
                        trait_ref,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                Ok(())
            }
            GlobalAlloc::Memory(alloc) => {
                for &prov in alloc.inner().provenance().ptrs().values() {
                    self.check_const_alloc(
                        tcx,
                        prov.alloc_id(),
                        seen,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                Ok(())
            }
            GlobalAlloc::TypeId { .. } => Ok(()),
        }
    }

    fn check_unsize_cast<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        source_ty: ty::Ty<'tcx>,
        target_ty: ty::Ty<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        self.check_ty_mentions_with(tcx, source_ty, context, state, reached_const_roots)?;
        self.check_ty_mentions_with(tcx, target_ty, context, state, reached_const_roots)?;
        if source_ty.has_non_region_param()
            || target_ty.has_non_region_param()
            || source_ty.has_non_region_infer()
            || target_ty.has_non_region_infer()
            || source_ty.has_escaping_bound_vars()
            || target_ty.has_escaping_bound_vars()
            || has_bound_ty_or_const(source_ty.into())
            || has_bound_ty_or_const(target_ty.into())
            || source_ty.references_error()
            || target_ty.references_error()
        {
            return Err(format!(
                "{context}: non-concrete Unsize coercion `{source_ty}` -> `{target_ty}` \
                 cannot be isolated under --extern pruning"
            ));
        }
        let full_env = TypingEnv::fully_monomorphized();
        let source_ty = tcx
            .try_normalize_erasing_regions(full_env, ty::Unnormalized::new(source_ty))
            .map_err(|_| {
                format!("{context}: failed to normalize Unsize source type `{source_ty}`")
            })?;
        let target_ty = tcx
            .try_normalize_erasing_regions(full_env, ty::Unnormalized::new(target_ty))
            .map_err(|_| {
                format!("{context}: failed to normalize Unsize target type `{target_ty}`")
            })?;
        self.check_ty_mentions_with(tcx, source_ty, context, state, reached_const_roots)?;
        self.check_ty_mentions_with(tcx, target_ty, context, state, reached_const_roots)?;
        if matches!(*source_ty.kind(), ty::Adt(..))
            && let Some(coerce_trait) = tcx.lang_items().coerce_unsized_trait()
        {
            let coerce_ref = ty::TraitRef::new(tcx, coerce_trait, [source_ty, target_ty]);
            self.check_concrete_trait_impl_chain(
                tcx,
                coerce_ref,
                context,
                state,
                reached_const_roots,
            )?;
        }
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
                // Every `dyn` vtable—including empty principal traits and
                // auto-trait-only `dyn Send`/`dyn Sync` targets—embeds
                // `drop_in_place::<src_tail>` via
                // `VtblEntry::MetadataDropInPlace`.
                self.check_drop_ty(tcx, src_tail, context, state, reached_const_roots)?;
                for pred in preds.iter() {
                    match pred.skip_binder() {
                        ty::ExistentialPredicate::AutoTrait(auto_did) => {
                            let auto_ref = ty::TraitRef::new(tcx, auto_did, [src_tail]);
                            self.check_concrete_trait_impl_chain(
                                tcx,
                                auto_ref,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        ty::ExistentialPredicate::Projection(proj) => {
                            let proj_pred = tcx.instantiate_bound_regions_with_erased(
                                pred.rebind(proj).with_self_ty(tcx, src_tail),
                            );
                            self.check_clause_kind_inner(
                                tcx,
                                ty::ClauseKind::Projection(proj_pred),
                                0,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        ty::ExistentialPredicate::Trait(_) => {}
                    }
                }
                if let Some(principal) = preds.principal() {
                    self.check_trait_def_and_supertraits(
                        tcx,
                        principal.def_id(),
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    let trait_ref = tcx.instantiate_bound_regions_with_erased(
                        principal.with_self_ty(tcx, src_tail),
                    );
                    self.check_vtable_entries(
                        tcx,
                        trait_ref,
                        context,
                        state,
                        reached_const_roots,
                    )?;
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

    pub(super) fn check_drop_ty<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        drop_ty: ty::Ty<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        self.check_ty_mentions_with(tcx, drop_ty, context, state, reached_const_roots)?;
        let mut worklist = vec![(erase_bound_regions(tcx, drop_ty), 0usize)];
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
                self.check_ty_mentions_with(tcx, cur_ty, context, state, reached_const_roots)?;
            }
            match *cur_ty.kind() {
                ty::Adt(adt, args) => {
                    let has_dtor = if let Some(dtor) = adt.destructor(tcx) {
                        self.check_def_id(tcx, dtor.did, context)?;
                        if let Some(local) = dtor.did.as_local() {
                            self.check_hir_tree(tcx, local, false, state, reached_const_roots)?;
                        }
                        if !is_concrete_generic_args(args) {
                            return Err(format!(
                                "{context}: non-concrete Drop destructor on `{cur_ty}` cannot be \
                                 isolated under --extern pruning"
                            ));
                        }
                        if let Some(drop_trait) = tcx.lang_items().drop_trait() {
                            let trait_ref = ty::TraitRef::new(tcx, drop_trait, [cur_ty]);
                            self.check_concrete_trait_impl_chain(
                                tcx,
                                trait_ref,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            if let Some(drop_fn) = tcx
                                .associated_items(drop_trait)
                                .in_definition_order()
                                .find(|item| item.is_fn())
                            {
                                let inst = ty::Instance::try_resolve(
                                    tcx,
                                    TypingEnv::fully_monomorphized(),
                                    drop_fn.def_id,
                                    tcx.mk_args(&[cur_ty.into()]),
                                )
                                .map_err(|_| {
                                    format!(
                                        "{context}: failed to resolve concrete `Drop::drop` for \
                                         `{cur_ty}`"
                                    )
                                })?
                                .ok_or_else(|| {
                                    format!(
                                        "{context}: unresolved concrete `Drop::drop` for `{cur_ty}`"
                                    )
                                })?;
                                self.check_def_id(tcx, inst.def_id(), context)?;
                                self.check_generic_args_with(
                                    tcx,
                                    inst.args,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                                if !inst.def_id().is_local() {
                                    self.check_external_callable_traits(
                                        tcx,
                                        inst.def_id(),
                                        inst.args,
                                        context,
                                        state,
                                        reached_const_roots,
                                    )?;
                                }
                                if let Some(local) = inst.def_id().as_local()
                                    && ctfe::has_ctfe_mir(tcx, inst.def_id())
                                {
                                    reached_const_roots.insert(local);
                                    if !inst.args.is_empty() && is_concrete_generic_args(inst.args) {
                                        state.reached_ctfe_instances.push(inst);
                                    }
                                }
                                if should_enqueue_aux_instance(tcx, inst) {
                                    state.reached_aux_instances.push(inst);
                                }
                            }
                        }
                        true
                    } else {
                        false
                    };
                    // Audit generic type arguments for any container with a
                    // destructor (or `Box`/`ManuallyDrop`) so raw-pointer or
                    // wrapper containers (`Vec<T>`, `Rc<T>`, `Arc<T>`,
                    // `ManuallyDrop<T>`, `MaybeUninit<T>`) also audit element
                    // destructors.
                    if has_dtor || adt.is_box() || adt.is_manually_drop() {
                        for inner in args.types() {
                            worklist.push((tcx.erase_and_anonymize_regions(inner), next_depth));
                        }
                    }
                    if !adt.is_box() {
                        for field in adt.all_fields() {
                            let field_ty = normalize_structural_field_ty(
                                tcx,
                                TypingEnv::fully_monomorphized(),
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
                ty::Alias(..)
                    if !cur_ty.has_non_region_param()
                        && !cur_ty.has_non_region_infer()
                        && !cur_ty.has_escaping_bound_vars()
                        && !has_bound_ty_or_const(cur_ty.into())
                        && !cur_ty.references_error() =>
                {
                    let norm = tcx
                        .try_normalize_erasing_regions(
                            TypingEnv::fully_monomorphized(),
                            ty::Unnormalized::new(cur_ty),
                        )
                        .map_err(|_| {
                            format!(
                                "{context}: failed to normalize concrete drop type `{cur_ty}` \
                                 under --extern pruning"
                            )
                        })?;
                    if norm != cur_ty {
                        worklist.push((norm, next_depth));
                    } else {
                        return Err(format!(
                            "{context}: unnormalized alias drop type `{cur_ty}` cannot be \
                             isolated under --extern pruning"
                        ));
                    }
                }
                ty::Param(_)
                | ty::Alias(..)
                | ty::Infer(_)
                | ty::Placeholder(_)
                | ty::Bound(..)
                | ty::Error(_) => {
                    return Err(format!(
                        "{context}: non-concrete drop type `{cur_ty}` cannot be isolated under \
                         --extern pruning"
                    ));
                }
                ty::Dynamic(..)
                    if cur_ty.has_non_region_param()
                        || cur_ty.has_non_region_infer()
                        || cur_ty.has_escaping_bound_vars()
                        || has_bound_ty_or_const(cur_ty.into())
                        || cur_ty.references_error() =>
                {
                    return Err(format!(
                        "{context}: non-concrete dynamic drop type `{cur_ty}` cannot be isolated \
                         under --extern pruning"
                    ));
                }
                _ => {}
            }
        }
        Ok(())
    }

    fn check_copy_ty<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        elem_ty: ty::Ty<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        self.check_ty_mentions_with(tcx, elem_ty, context, state, reached_const_roots)?;
        let Some(copy_trait) = tcx.lang_items().copy_trait() else {
            return Ok(());
        };
        let typing_env = TypingEnv::fully_monomorphized();
        let mut worklist = vec![(tcx.erase_and_anonymize_regions(elem_ty), 0usize)];
        let mut seen_tys: HashSet<ty::Ty<'tcx>> = HashSet::new();
        while let Some((cur_ty, depth)) = worklist.pop() {
            if !seen_tys.insert(cur_ty) {
                continue;
            }
            if depth >= MAX_STRUCTURAL_TY_WALK_DEPTH
                || seen_tys.len() > MAX_STRUCTURAL_TY_WALK_VISITED
            {
                return Err(format!(
                    "{context}: structural copy walk exceeded depth/type limit \
                     ({MAX_STRUCTURAL_TY_WALK_DEPTH}/{MAX_STRUCTURAL_TY_WALK_VISITED})"
                ));
            }
            let next_depth = depth + 1;
            if depth > 0 {
                self.check_ty_mentions_with(tcx, cur_ty, context, state, reached_const_roots)?;
            }
            match *cur_ty.kind() {
                ty::Adt(adt, args) => {
                    if !is_concrete_generic_args(args) {
                        return Err(format!(
                            "{context}: non-concrete copy ADT `{cur_ty}` cannot be isolated under \
                             --extern pruning"
                        ));
                    }
                    if tcx.type_is_copy_modulo_regions(typing_env, cur_ty) {
                        let trait_ref = ty::TraitRef::new(tcx, copy_trait, [cur_ty]);
                        self.check_concrete_trait_impl_chain(
                            tcx,
                            trait_ref,
                            context,
                            state,
                            reached_const_roots,
                        )?;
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
                ty::Array(elem, len) => {
                    if len.has_non_region_param()
                        || len.has_non_region_infer()
                        || len.references_error()
                    {
                        return Err(format!(
                            "{context}: non-concrete copy array length in `{cur_ty}` cannot be \
                             isolated under --extern pruning"
                        ));
                    }
                    worklist.push((tcx.erase_and_anonymize_regions(elem), next_depth));
                }
                ty::Closure(_, args) => {
                    if !is_concrete_generic_args(args) {
                        return Err(format!(
                            "{context}: non-concrete copy closure `{cur_ty}` cannot be isolated \
                             under --extern pruning"
                        ));
                    }
                    worklist.push((
                        tcx.erase_and_anonymize_regions(args.as_closure().tupled_upvars_ty()),
                        next_depth,
                    ));
                }
                ty::Coroutine(_, args) => {
                    if !is_concrete_generic_args(args) {
                        return Err(format!(
                            "{context}: non-concrete copy coroutine `{cur_ty}` cannot be isolated \
                             under --extern pruning"
                        ));
                    }
                    worklist.push((
                        tcx.erase_and_anonymize_regions(args.as_coroutine().tupled_upvars_ty()),
                        next_depth,
                    ));
                }
                ty::CoroutineClosure(_, args) => {
                    if !is_concrete_generic_args(args) {
                        return Err(format!(
                            "{context}: non-concrete copy coroutine closure `{cur_ty}` cannot be \
                             isolated under --extern pruning"
                        ));
                    }
                    worklist.push((
                        tcx.erase_and_anonymize_regions(
                            args.as_coroutine_closure().tupled_upvars_ty(),
                        ),
                        next_depth,
                    ));
                }
                ty::Alias(..)
                    if !cur_ty.has_non_region_param()
                        && !cur_ty.has_non_region_infer()
                        && !cur_ty.has_escaping_bound_vars()
                        && !has_bound_ty_or_const(cur_ty.into())
                        && !cur_ty.references_error() =>
                {
                    let norm = tcx
                        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(cur_ty))
                        .map_err(|_| {
                            format!(
                                "{context}: failed to normalize concrete copy type `{cur_ty}` \
                                 under --extern pruning"
                            )
                        })?;
                    if norm != cur_ty {
                        worklist.push((norm, next_depth));
                    } else {
                        return Err(format!(
                            "{context}: unnormalized alias copy type `{cur_ty}` cannot be \
                             isolated under --extern pruning"
                        ));
                    }
                }
                ty::Param(_)
                | ty::Alias(..)
                | ty::Infer(_)
                | ty::Placeholder(_)
                | ty::Bound(..)
                | ty::Error(_) => {
                    return Err(format!(
                        "{context}: non-concrete copy type `{cur_ty}` cannot be isolated under \
                         --extern pruning"
                    ));
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Audit the impl item (or inherited trait default item) corresponding to
    /// `target_did` on `impl_def_id`.
    #[allow(clippy::too_many_arguments)]
    fn audit_impl_item_for_trait_target<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        impl_def_id: DefId,
        target_did: DefId,
        const_eval: bool,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        let mut found_in_impl = false;
        for assoc in tcx.associated_items(impl_def_id).in_definition_order() {
            if assoc.trait_item_def_id() == Some(target_did) {
                found_in_impl = true;
                self.check_def_id(tcx, assoc.def_id, context)?;
                if let Some(local_assoc) = assoc.def_id.as_local() {
                    if const_eval
                        || matches!(
                            tcx.def_kind(local_assoc),
                            DefKind::AssocConst { .. } | DefKind::AssocTy
                        )
                    {
                        self.check_hir_tree(
                            tcx,
                            local_assoc,
                            const_eval,
                            state,
                            reached_const_roots,
                        )?;
                    } else if matches!(tcx.def_kind(local_assoc), DefKind::AssocFn) {
                        self.check_fn_signature(
                            tcx,
                            local_assoc,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
            }
        }
        if !found_in_impl {
            self.check_def_id(tcx, target_did, context)?;
            if let Some(local_target) = target_did.as_local() {
                if const_eval
                    || matches!(
                        tcx.def_kind(local_target),
                        DefKind::AssocConst { .. } | DefKind::AssocTy
                    )
                {
                    self.check_hir_tree(
                        tcx,
                        local_target,
                        const_eval,
                        state,
                        reached_const_roots,
                    )?;
                } else if matches!(tcx.def_kind(local_target), DefKind::AssocFn) {
                    self.check_fn_signature(
                        tcx,
                        local_target,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
            }
        }
        Ok(())
    }

    /// Audit polymorphic obligations from a single elaborated clause under
    /// `(env_def, typing_env)`.
    #[allow(clippy::too_many_arguments)]
    fn check_poly_clause_obligations_under_env<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env_def: LocalDefId,
        typing_env: TypingEnv<'tcx>,
        clause_kind: ty::ClauseKind<'tcx>,
        skip_trait_ref: Option<ty::TraitRef<'tcx>>,
        const_eval: bool,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        match clause_kind {
            ty::ClauseKind::Trait(tr) if tr.polarity == ty::PredicatePolarity::Positive => {
                let erased_tr = erase_bound_regions(tcx, tr.trait_ref);
                if skip_trait_ref.is_some_and(|skip| {
                    (erased_tr.def_id, erased_tr.args) == (skip.def_id, skip.args)
                }) {
                    return Ok(());
                }
                self.check_poly_trait_obligation_under_env(
                    tcx,
                    env_def,
                    typing_env,
                    erased_tr,
                    None,
                    const_eval,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
            ty::ClauseKind::Projection(proj) => {
                if let Some(trait_did) = tcx.trait_of_assoc(proj.projection_term.def_id()) {
                    let proj_tr =
                        ty::TraitRef::from_assoc(tcx, trait_did, proj.projection_term.args);
                    self.check_poly_trait_obligation_under_env(
                        tcx,
                        env_def,
                        typing_env,
                        proj_tr,
                        Some(proj.projection_term.def_id()),
                        const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                if let Some(term_ty) = proj.term.as_type() {
                    self.check_poly_ty_obligations_under_env(
                        tcx,
                        env_def,
                        typing_env,
                        term_ty,
                        const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
            }
            ty::ClauseKind::HostEffect(he) => {
                let erased_tr = erase_bound_regions(tcx, he.trait_ref);
                if skip_trait_ref.is_some_and(|skip| {
                    (erased_tr.def_id, erased_tr.args) == (skip.def_id, skip.args)
                }) {
                    return Ok(());
                }
                self.check_poly_trait_obligation_under_env(
                    tcx,
                    env_def,
                    typing_env,
                    erased_tr,
                    None,
                    const_eval,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
            _ => {}
        }
        Ok(())
    }

    /// Audit a polymorphic trait obligation `root_trait_ref` under `typing_env`
    /// (for a generic union/struct/fn/impl definition). Walks elaborated
    /// supertraits (so `Copy` also checks `Clone`) and select via
    /// `SelectionContext::poly_select` under `typing_env`, auditing selected
    /// impls, matching impl items (when `target_trait_item` is given),
    /// instantiated predicates, and nested obligations.
    #[allow(clippy::too_many_arguments)]
    fn check_poly_trait_obligation_under_env<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env_def: LocalDefId,
        typing_env: TypingEnv<'tcx>,
        root_trait_ref: ty::TraitRef<'tcx>,
        target_trait_item: Option<DefId>,
        const_eval: bool,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        let mut worklist = vec![(erase_bound_regions(tcx, root_trait_ref), target_trait_item, 0usize)];
        let mut seen: HashSet<(DefId, ty::GenericArgsRef<'tcx>, Option<DefId>)> = HashSet::new();
        while let Some((trait_ref, item_target, depth)) = worklist.pop() {
            let trait_ref = tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(trait_ref))
                .unwrap_or(trait_ref);
            let trait_ref = erase_bound_regions(tcx, trait_ref);
            if !seen.insert((trait_ref.def_id, trait_ref.args, item_target)) {
                continue;
            }
            if item_target.is_none()
                && !state
                    .visited_poly_obligations
                    .insert((env_def, trait_ref.def_id, trait_ref.args))
            {
                continue;
            }
            if depth >= 32 {
                return Err(format!(
                    "{context}: polymorphic trait obligation walk exceeded depth limit at \
                     `{trait_ref}`"
                ));
            }
            self.check_trait_def_and_supertraits(
                tcx,
                trait_ref.def_id,
                context,
                state,
                reached_const_roots,
            )?;
            self.check_generic_args_with(
                tcx,
                trait_ref.args,
                context,
                state,
                reached_const_roots,
            )?;
            if trait_ref.args.references_error() {
                continue;
            }
            if trait_ref.args.has_non_region_infer() {
                return Err(format!(
                    "{context}: unresolved inference variable in polymorphic trait obligation \
                     `{trait_ref}`"
                ));
            }
            if trait_ref.args.iter().any(has_bound_ty_or_const) {
                return Err(format!(
                    "{context}: bound type/const variable in polymorphic trait obligation \
                     `{trait_ref}`"
                ));
            }
            if is_concrete_generic_args(trait_ref.args) {
                self.check_concrete_trait_impl_chain(
                    tcx,
                    trait_ref,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if let Some(target_did) = item_target {
                    let full_env = TypingEnv::fully_monomorphized();
                    let norm_tr = tcx
                        .try_normalize_erasing_regions(full_env, ty::Unnormalized::new(trait_ref))
                        .map_err(|_| {
                            format!(
                                "{context}: failed to normalize concrete trait obligation \
                                 `{trait_ref}`"
                            )
                        })?;
                    match tcx.codegen_select_candidate(full_env.as_query_input(norm_tr)) {
                        Ok(ImplSource::UserDefined(data)) => {
                            self.audit_impl_item_for_trait_target(
                                tcx,
                                data.impl_def_id,
                                target_did,
                                const_eval,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        Ok(ImplSource::Builtin(..)) => {}
                        Ok(ImplSource::Param(..)) | Err(_) => {
                            return Err(format!(
                                "{context}: failed to resolve concrete trait impl for \
                                 `{trait_ref}` item `{}`",
                                tcx.def_path_str(target_did),
                            ));
                        }
                    }
                }
                continue;
            }
            if tcx.def_kind(trait_ref.def_id) == DefKind::Trait {
                for super_ref in
                    rustc_trait_selection::traits::supertraits(tcx, ty::Binder::dummy(trait_ref))
                {
                    let super_tr = tcx.instantiate_bound_regions_with_erased(super_ref);
                    if (super_tr.def_id, super_tr.args) != (trait_ref.def_id, trait_ref.args) {
                        worklist.push((super_tr, None, depth + 1));
                    }
                }
            }
            let (infcx, param_env) =
                tcx.infer_ctxt().ignoring_regions().build_with_typing_env(typing_env);
            let obligation = Obligation::new(
                tcx,
                ObligationCause::dummy(),
                param_env,
                ty::Binder::dummy(ty::TraitPredicate {
                    trait_ref,
                    polarity: ty::PredicatePolarity::Positive,
                }),
            );
            let selection = {
                let mut selcx = SelectionContext::new(&infcx);
                selcx.poly_select(&obligation)
            };
            let nested_obligations = match selection {
                Ok(Some(ImplSource::Param(nested))) => nested,
                Ok(Some(ImplSource::UserDefined(data))) => {
                    let ocx = ObligationCtxt::new(&infcx);
                    ocx.register_obligations(data.nested.iter().cloned());
                    let errors = ocx.evaluate_obligations_error_on_ambiguity();
                    if !errors.is_empty() {
                        return Err(format!(
                            "{context}: failed to fulfill nested obligations for polymorphic \
                             obligation `{trait_ref}`: {:?}",
                            errors[0],
                        ));
                    }
                    let data_args = infcx.resolve_vars_if_possible(data.args);
                    if data_args.has_non_region_infer() {
                        return Err(format!(
                            "{context}: unresolved inference variable in polymorphic impl args \
                             `{data_args:?}` for `{trait_ref}`"
                        ));
                    }
                    self.check_def_id(tcx, data.impl_def_id, context)?;
                    self.check_generic_args_with(
                        tcx,
                        data_args,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    if let Some(local_impl) = data.impl_def_id.as_local() {
                        self.check_impl_or_trait_header(
                            tcx,
                            local_impl,
                            const_eval,
                            state,
                            reached_const_roots,
                        )?;
                    }
                    if let Some(target_did) = item_target {
                        self.audit_impl_item_for_trait_target(
                            tcx,
                            data.impl_def_id,
                            target_did,
                            const_eval,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                    self.check_instantiated_predicates(
                        tcx,
                        data.impl_def_id,
                        data_args,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    data.nested
                }
                Ok(Some(ImplSource::Builtin(_, nested))) => {
                    let ocx = ObligationCtxt::new(&infcx);
                    ocx.register_obligations(nested.iter().cloned());
                    let errors = ocx.evaluate_obligations_error_on_ambiguity();
                    if !errors.is_empty() {
                        return Err(format!(
                            "{context}: failed to fulfill builtin nested obligations for \
                             polymorphic obligation `{trait_ref}`: {:?}",
                            errors[0],
                        ));
                    }
                    nested
                }
                Ok(None) | Err(_) => {
                    return Err(format!(
                        "{context}: failed to resolve polymorphic obligation `{trait_ref}` \
                         under --extern pruning"
                    ));
                }
            };
            for nested_obl in nested_obligations {
                let pred = infcx.resolve_vars_if_possible(nested_obl.predicate);
                if pred.has_non_region_infer() {
                    return Err(format!(
                        "{context}: unresolved inference variable in nested polymorphic \
                         obligation `{pred}` for `{trait_ref}`"
                    ));
                }
                self.check_predicate_inner(
                    tcx,
                    pred,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
                match tcx.instantiate_bound_regions_with_erased(pred.kind()) {
                    ty::PredicateKind::Clause(ty::ClauseKind::Trait(tr))
                        if tr.polarity == ty::PredicatePolarity::Positive =>
                    {
                        worklist.push((tr.trait_ref, None, depth + 1));
                    }
                    ty::PredicateKind::Clause(ty::ClauseKind::Projection(proj)) => {
                        if let Some(trait_did) = tcx.trait_of_assoc(proj.projection_term.def_id()) {
                            let proj_tr = ty::TraitRef::from_assoc(
                                tcx,
                                trait_did,
                                proj.projection_term.args,
                            );
                            worklist.push((
                                proj_tr,
                                Some(proj.projection_term.def_id()),
                                depth + 1,
                            ));
                        }
                    }
                    ty::PredicateKind::Clause(ty::ClauseKind::HostEffect(he)) => {
                        worklist.push((he.trait_ref, None, depth + 1));
                    }
                    _ => {}
                }
            }
        }
        Ok(())
    }

    /// Audit polymorphic trait obligations on an instantiated
    /// associated/generic item `(did, args)` evaluated inside `env_def`'s
    /// `typing_env`.
    #[allow(clippy::too_many_arguments)]
    fn check_poly_assoc_item_under_env<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env_def: LocalDefId,
        typing_env: TypingEnv<'tcx>,
        did: DefId,
        args: ty::GenericArgsRef<'tcx>,
        const_eval: bool,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() || args.references_error() {
            return Ok(());
        }
        let erased_args = erase_bound_regions(tcx, args);
        if erased_args.has_non_region_infer() {
            return Err(format!(
                "{context}: unresolved inference variable in polymorphic item `{}`",
                tcx.def_path_str_with_args(did, erased_args),
            ));
        }
        if erased_args.iter().any(has_bound_ty_or_const) {
            return Err(format!(
                "{context}: bound type/const variable in polymorphic item `{}`",
                tcx.def_path_str_with_args(did, erased_args),
            ));
        }
        if let Some(assoc) = tcx.opt_associated_item(did) {
            match assoc.container {
                ty::AssocContainer::Trait => {
                    let trait_did = assoc.container_id(tcx);
                    let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, erased_args);
                    self.check_poly_trait_obligation_under_env(
                        tcx,
                        env_def,
                        typing_env,
                        trait_ref,
                        Some(did),
                        const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                ty::AssocContainer::TraitImpl(_) => {
                    let impl_did = assoc.container_id(tcx);
                    let impl_header = tcx.impl_trait_header(impl_did);
                    if matches!(impl_header.polarity, ty::ImplPolarity::Positive) {
                        let impl_generics_count = tcx.generics_of(impl_did).count();
                        if erased_args.len() < impl_generics_count {
                            return Err(format!(
                                "{context}: insufficient generic args ({} < \
                                 {impl_generics_count}) for polymorphic trait-impl item `{}`",
                                erased_args.len(),
                                tcx.def_path_str(did),
                            ));
                        }
                        let impl_args = tcx.mk_args(&erased_args[..impl_generics_count]);
                        let trait_ref =
                            impl_header.trait_ref.instantiate(tcx, impl_args).skip_norm_wip();
                        self.check_poly_trait_obligation_under_env(
                            tcx,
                            env_def,
                            typing_env,
                            trait_ref,
                            None,
                            const_eval,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
                ty::AssocContainer::InherentImpl => {}
            }
        }
        let inst_preds: Vec<ty::Clause<'tcx>> = tcx
            .predicates_of(did)
            .instantiate(tcx, erased_args)
            .predicates
            .into_iter()
            .map(|p| p.skip_norm_wip())
            .collect();
        for clause in rustc_trait_selection::traits::elaborate(tcx, inst_preds) {
            match tcx.instantiate_bound_regions_with_erased(clause.kind()) {
                ty::ClauseKind::Trait(tr) if tr.polarity == ty::PredicatePolarity::Positive => {
                    self.check_poly_trait_obligation_under_env(
                        tcx,
                        env_def,
                        typing_env,
                        tr.trait_ref,
                        None,
                        const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                ty::ClauseKind::Projection(proj) => {
                    if let Some(trait_did) = tcx.trait_of_assoc(proj.projection_term.def_id()) {
                        let proj_tr =
                            ty::TraitRef::from_assoc(tcx, trait_did, proj.projection_term.args);
                        self.check_poly_trait_obligation_under_env(
                            tcx,
                            env_def,
                            typing_env,
                            proj_tr,
                            Some(proj.projection_term.def_id()),
                            const_eval,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
                ty::ClauseKind::HostEffect(he) => {
                    self.check_poly_trait_obligation_under_env(
                        tcx,
                        env_def,
                        typing_env,
                        he.trait_ref,
                        None,
                        const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Audit polymorphic trait obligations on every non-concrete `Adt`,
    /// `FnDef`, and `Projection` appearing inside `root_ty` within `env_def`'s
    /// generic parameter scope (`typing_env`).
    #[allow(clippy::too_many_arguments)]
    fn check_poly_ty_obligations_under_env<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env_def: LocalDefId,
        typing_env: TypingEnv<'tcx>,
        root_ty: ty::Ty<'tcx>,
        const_eval: bool,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() || !root_ty.has_non_region_param() || root_ty.references_error() {
            return Ok(());
        }
        let erased_root = erase_bound_regions(tcx, root_ty);
        if !state.visited_poly_tys.insert((env_def, erased_root)) {
            return Ok(());
        }
        for nested in erased_root.walk() {
            let Some(inner_ty) = nested.as_type() else {
                continue;
            };
            if !inner_ty.has_non_region_param() || inner_ty.references_error() {
                continue;
            }
            match *inner_ty.kind() {
                ty::Adt(adt, args) if !is_concrete_generic_args(args) => {
                    self.check_poly_assoc_item_under_env(
                        tcx,
                        env_def,
                        typing_env,
                        adt.did(),
                        args,
                        const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                ty::FnDef(did, args) if !is_concrete_generic_args(args) => {
                    self.check_poly_assoc_item_under_env(
                        tcx,
                        env_def,
                        typing_env,
                        did,
                        args,
                        const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                ty::Alias(alias_ty)
                    if matches!(alias_ty.kind, ty::Projection { .. })
                        && !is_concrete_generic_args(alias_ty.args) =>
                {
                    self.check_poly_assoc_item_under_env(
                        tcx,
                        env_def,
                        typing_env,
                        alias_ty.kind.def_id(),
                        alias_ty.args,
                        const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// Audit `rustc_hir_analysis::check::check::check_union_fields`'s implicit
    /// `BikeshedGuaranteedNoDrop` / `Copy` well-formedness obligation (`E0740`)
    /// on a union field type without relying on `tcx.predicates_of(union_def)`
    /// (which does not record union-field `Copy` bounds).
    ///
    /// Mirrors `allowed_union_or_unsafe_field` and
    /// `confirm_bikeshed_guaranteed_no_drop_candidate` on pinned `rustc`
    /// (`f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
    /// - `&T` / `&mut T` (`ty::Ref`) and `ManuallyDrop<T>`
    ///   (`adt.is_manually_drop()`) always satisfy `BikeshedGuaranteedNoDrop`
    ///   at union-field level without requiring `Copy`.
    /// - `ty::Tuple` and `ty::Array` decompose structurally into their element
    ///   types (so `(ManuallyDrop<NonCopy>, SneakyCopy)` and
    ///   `[(ManuallyDrop<NonCopy>, SneakyCopy); 2]` still require
    ///   `SneakyCopy: Copy`).
    /// - Every other non-trivial leaf requires `Copy`: concrete leaves are
    ///   audited via [`Self::check_copy_ty`] (failing closed if
    ///   `!type_is_copy_modulo_regions`), and polymorphic union-definition
    ///   leaves are audited via [`Self::check_poly_trait_obligation_under_env`]
    ///   plus structural field recursion with `in_copy_obligation = true` (so
    ///   `ManuallyDrop` inside a `Copy` struct field is NOT exempted).
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/check/check.rs#L121-L195
    /// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_trait_selection/src/traits/select/confirmation.rs#L1231-L1320
    #[allow(clippy::too_many_arguments)]
    fn check_union_field_wf_ty<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        env_def: Option<LocalDefId>,
        typing_env: TypingEnv<'tcx>,
        field_ty: ty::Ty<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        let mut worklist = vec![(tcx.erase_and_anonymize_regions(field_ty), 0usize, false)];
        let mut seen_tys: HashSet<(ty::Ty<'tcx>, bool)> = HashSet::new();
        while let Some((raw_ty, depth, in_copy_obligation)) = worklist.pop() {
            if !seen_tys.insert((raw_ty, in_copy_obligation)) {
                continue;
            }
            if depth >= MAX_STRUCTURAL_TY_WALK_DEPTH
                || seen_tys.len() > MAX_STRUCTURAL_TY_WALK_VISITED
            {
                return Err(format!(
                    "{context}: union field WF walk exceeded depth/type limit \
                     ({MAX_STRUCTURAL_TY_WALK_DEPTH}/{MAX_STRUCTURAL_TY_WALK_VISITED})"
                ));
            }
            let cur_ty = match tcx
                .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(raw_ty))
            {
                Ok(norm) => {
                    if norm != raw_ty {
                        self.check_ty_mentions_with(
                            tcx,
                            norm,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                    norm
                }
                Err(_) => {
                    if !raw_ty.has_non_region_param()
                        && !raw_ty.has_non_region_infer()
                        && !raw_ty.has_escaping_bound_vars()
                        && !has_bound_ty_or_const(raw_ty.into())
                        && !raw_ty.references_error()
                    {
                        return Err(format!(
                            "{context}: failed to normalize concrete union field `{raw_ty}`"
                        ));
                    }
                    raw_ty
                }
            };
            let next_depth = depth + 1;
            match *cur_ty.kind() {
                ty::Ref(..) if !in_copy_obligation => continue,
                ty::Adt(adt, _) if !in_copy_obligation && adt.is_manually_drop() => continue,
                ty::Tuple(elems) => {
                    for elem in elems {
                        worklist.push((
                            tcx.erase_and_anonymize_regions(elem),
                            next_depth,
                            in_copy_obligation,
                        ));
                    }
                    continue;
                }
                ty::Array(elem, _) => {
                    worklist.push((
                        tcx.erase_and_anonymize_regions(elem),
                        next_depth,
                        in_copy_obligation,
                    ));
                    continue;
                }
                _ if cur_ty.is_trivially_pure_clone_copy() => continue,
                _ => {}
            }
            let is_concrete_ty = !cur_ty.has_non_region_param()
                && !cur_ty.has_non_region_infer()
                && !cur_ty.has_escaping_bound_vars()
                && !has_bound_ty_or_const(cur_ty.into())
                && !cur_ty.references_error();
            if is_concrete_ty {
                if !tcx.type_is_copy_modulo_regions(TypingEnv::fully_monomorphized(), cur_ty) {
                    return Err(format!(
                        "{context}: non-Copy, non-ManuallyDrop union field `{cur_ty}` cannot be \
                         isolated under --extern pruning"
                    ));
                }
                self.check_copy_ty(tcx, cur_ty, context, state, reached_const_roots)?;
                continue;
            }
            let Some(copy_trait) = tcx.lang_items().copy_trait() else {
                return Err(format!(
                    "{context}: missing Copy lang item while auditing union field `{cur_ty}`"
                ));
            };
            let trait_ref = ty::TraitRef::new(tcx, copy_trait, [cur_ty]);
            let poly_env_def = env_def.ok_or_else(|| {
                format!(
                    "{context}: non-concrete union field `{cur_ty}` without local union scope \
                     cannot be isolated under --extern pruning"
                )
            })?;
            self.check_poly_trait_obligation_under_env(
                tcx,
                poly_env_def,
                typing_env,
                trait_ref,
                None,
                false,
                context,
                state,
                reached_const_roots,
            )?;
            if let ty::Adt(field_adt, field_args) = *cur_ty.kind() {
                for f in field_adt.all_fields() {
                    let sub_ty =
                        tcx.erase_and_anonymize_regions(f.ty(tcx, field_args).skip_norm_wip());
                    worklist.push((sub_ty, next_depth, true));
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_mir_const<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        constant: mir::Const<'tcx>,
        seen_promoted: &mut HashSet<(DefId, ty::GenericArgsRef<'tcx>, mir::Promoted)>,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
        context: &str,
    ) -> extract::Result<()> {
        self.check_ty_mentions_with(tcx, constant.ty(), context, state, reached_const_roots)?;
        match constant {
            mir::Const::Unevaluated(uv, _) => {
                self.check_def_id(tcx, uv.def, context)?;
                self.check_generic_args_with(tcx, uv.args, context, state, reached_const_roots)?;
                self.check_instantiated_predicates(
                    tcx,
                    uv.def,
                    uv.args,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if let Some(local) = uv.def.as_local() {
                    reached_const_roots.insert(local);
                    self.check_hir_tree(tcx, local, true, state, reached_const_roots)?;
                }
                if !is_concrete_generic_args(uv.args) {
                    if uv.def.is_local() {
                        return Err(format!(
                            "{context}: non-concrete unevaluated constant `{}` cannot be \
                             isolated under --extern pruning",
                            tcx.def_path_str_with_args(uv.def, uv.args),
                        ));
                    }
                } else {
                    if uv.promoted.is_none() && uv.def.is_local() && !uv.args.is_empty() {
                        state.reached_ctfe_instances.push(ty::Instance::new_raw(uv.def, uv.args));
                    }
                    self.check_assoc_item_concrete_trait_impl_chain(
                        tcx,
                        uv.def,
                        uv.args,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    let inst = ty::Instance::try_resolve(tcx, typing_env, uv.def, uv.args)
                        .map_err(|_| {
                            format!(
                                "{context}: failed to resolve concrete unevaluated constant `{}`",
                                tcx.def_path_str_with_args(uv.def, uv.args),
                            )
                        })?
                        .ok_or_else(|| {
                            format!(
                                "{context}: unresolved concrete unevaluated constant `{}`",
                                tcx.def_path_str_with_args(uv.def, uv.args),
                            )
                        })?;
                    self.check_def_id(tcx, inst.def_id(), context)?;
                    self.check_generic_args_with(
                        tcx,
                        inst.args,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    self.check_instantiated_predicates(
                        tcx,
                        inst.def_id(),
                        inst.args,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    if !is_concrete_generic_args(inst.args) {
                        return Err(format!(
                            "{context}: resolved unevaluated constant `{}` has non-concrete args",
                            tcx.def_path_str_with_args(inst.def_id(), inst.args),
                        ));
                    }
                    if let Some(local) = inst.def_id().as_local() {
                        reached_const_roots.insert(local);
                        if uv.promoted.is_none() && !inst.args.is_empty() {
                            state.reached_ctfe_instances.push(inst);
                        }
                        self.check_hir_tree(tcx, local, true, state, reached_const_roots)?;
                    }
                }
                if let Some(promoted) = uv.promoted
                    && seen_promoted.insert((uv.def, uv.args, promoted))
                {
                    let promoteds = tcx.promoted_mir(uv.def);
                    let Some(promoted_body) = promoteds.get(promoted) else {
                        return Err(format!(
                            "{context} references missing promoted `{promoted:?}` in `{}`",
                            tcx.def_path_str(uv.def)
                        ));
                    };
                    if !uv.args.is_empty() && is_concrete_generic_args(uv.args) {
                        let inst = ty::Instance::new_raw(uv.def, uv.args);
                        let inst_body = inst
                            .try_instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                typing_env,
                                ty::EarlyBinder::bind(promoted_body.clone()),
                            )
                            .map_err(|_| {
                                format!(
                                    "{context}: failed to instantiate promoted `{promoted:?}` of `{}`",
                                    tcx.def_path_str(uv.def)
                                )
                            })?;
                        self.check_mir_body_inner(
                            tcx,
                            typing_env,
                            &inst_body,
                            MirAuditMode::Ctfe,
                            seen_promoted,
                            state,
                            reached_const_roots,
                        )?;
                    } else {
                        self.check_mir_body_inner(
                            tcx,
                            typing_env,
                            promoted_body,
                            MirAuditMode::Ctfe,
                            seen_promoted,
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
            }
            mir::Const::Val(val, _) => {
                let mut seen = BTreeSet::new();
                match val {
                    mir::ConstValue::Scalar(Scalar::Ptr(ptr, _)) => {
                        self.check_const_alloc(
                            tcx,
                            ptr.provenance.alloc_id(),
                            &mut seen,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                    mir::ConstValue::Indirect { alloc_id, .. }
                    | mir::ConstValue::Slice { alloc_id, .. } => {
                        self.check_const_alloc(
                            tcx,
                            alloc_id,
                            &mut seen,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                    mir::ConstValue::ZeroSized | mir::ConstValue::Scalar(Scalar::Int(_)) => {}
                }
            }
            mir::Const::Ty(_, ct) => {
                self.check_ty_const_mentions_with(tcx, ct, context, state, reached_const_roots)?;
            }
        }
        Ok(())
    }

    /// Audit every `DefKind::AssocTy` of `trait_ref`'s trait (both non-GAT
    /// associated types and non-lifetime GATs): check the trait/impl RHS and
    /// instantiate its `item_bounds` (which `traits::elaborate` does not
    /// expand), recursing into trait obligations (and drop/callable impl
    /// methods when `collect_callable_methods` is true).
    #[allow(clippy::too_many_arguments)]
    fn audit_trait_assoc_tys_and_item_bounds<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        trait_ref: ty::TraitRef<'tcx>,
        collect_callable_methods: bool,
        depth: usize,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active()
            || tcx.def_kind(trait_ref.def_id) != DefKind::Trait
            || !is_concrete_generic_args(trait_ref.args)
        {
            return Ok(());
        }
        let full_env = TypingEnv::fully_monomorphized();
        let sized_trait = tcx.lang_items().sized_trait();
        let meta_sized_trait = tcx.lang_items().meta_sized_trait();
        let pointee_sized_trait = tcx.lang_items().pointee_sized_trait();
        for trait_assoc in tcx.associated_items(trait_ref.def_id).in_definition_order() {
            if tcx.def_kind(trait_assoc.def_id) != DefKind::AssocTy {
                continue;
            }
            let own_params = &tcx.generics_of(trait_assoc.def_id).own_params;
            if own_params.iter().all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime)) {
                let assoc_args = tcx.mk_args_from_iter(
                    trait_ref.args.iter().chain(
                        own_params.iter().map(|_| ty::GenericArg::from(tcx.lifetimes.re_erased)),
                    ),
                );
                let resolved = self.try_check_concrete_assoc_ty_impl_inner(
                    tcx,
                    trait_assoc.def_id,
                    assoc_args,
                    depth,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if !resolved {
                    return Err(format!(
                        "{context}: failed to resolve concrete associated type `{}`",
                        tcx.def_path_str_with_args(trait_assoc.def_id, assoc_args),
                    ));
                }
                if collect_callable_methods {
                    let proj_ty = ty::Ty::new_projection(tcx, trait_assoc.def_id, assoc_args);
                    let norm_ty = tcx
                        .try_normalize_erasing_regions(full_env, ty::Unnormalized::new(proj_ty))
                        .map_err(|_| {
                            format!(
                                "{context}: failed to normalize callable associated type \
                                 `{proj_ty}`"
                            )
                        })?;
                    self.check_drop_ty(tcx, norm_ty, context, state, reached_const_roots)?;
                }
                let bounds: Vec<ty::Clause<'tcx>> = tcx
                    .item_bounds(trait_assoc.def_id)
                    .instantiate(tcx, assoc_args)
                    .skip_norm_wip()
                    .iter()
                    .collect();
                for clause in rustc_trait_selection::traits::elaborate(tcx, bounds) {
                    let clause_kind = tcx.instantiate_bound_regions_with_erased(clause.kind());
                    self.check_clause_kind_inner(
                        tcx,
                        clause_kind,
                        depth,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    if collect_callable_methods
                        && let ty::ClauseKind::Trait(tr) = clause_kind
                        && tr.polarity == ty::PredicatePolarity::Positive
                    {
                        self.collect_callable_trait_impl_methods(
                            tcx,
                            tr.trait_ref,
                            depth,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
                continue;
            }
            // Non-lifetime GAT (`type Out<X>: ...`): audit trait def/HIR,
            // predicates, impl RHS (if selected), and `item_bounds`.
            self.check_def_id(tcx, trait_assoc.def_id, context)?;
            if let Some(local_trait_assoc) = trait_assoc.def_id.as_local() {
                self.check_hir_tree(tcx, local_trait_assoc, false, state, reached_const_roots)?;
            }
            let identity_args = ty::GenericArgs::identity_for_item(tcx, trait_assoc.def_id);
            let parent_count = tcx.generics_of(trait_ref.def_id).count();
            let gat_args = tcx.mk_args_from_iter(
                trait_ref.args.iter().chain(identity_args.iter().skip(parent_count)),
            );
            self.check_instantiated_predicates_inner(
                tcx,
                trait_assoc.def_id,
                gat_args,
                depth,
                context,
                state,
                reached_const_roots,
            )?;
            let mut concrete_rhs: Option<ty::Ty<'tcx>> = None;
            let erased_tr = tcx.erase_and_anonymize_regions(trait_ref);
            let norm_tr = tcx
                .try_normalize_erasing_regions(full_env, ty::Unnormalized::new(erased_tr))
                .map_err(|_| {
                    format!("{context}: failed to normalize GAT trait ref `{trait_ref}`")
                })?;
            match tcx.codegen_select_candidate(full_env.as_query_input(norm_tr)) {
                Ok(ImplSource::UserDefined(data)) => {
                    let erased_data_args = tcx.erase_and_anonymize_regions(data.args);
                    let mut found_in_impl = false;
                    let mut raw_rhs: Option<ty::Ty<'tcx>> = None;
                    for assoc in tcx.associated_items(data.impl_def_id).in_definition_order() {
                        if assoc.trait_item_def_id() == Some(trait_assoc.def_id) {
                            found_in_impl = true;
                            self.check_def_id(tcx, assoc.def_id, context)?;
                            if let Some(local_assoc) = assoc.def_id.as_local() {
                                self.check_hir_tree(
                                    tcx,
                                    local_assoc,
                                    false,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                            let impl_identity =
                                ty::GenericArgs::identity_for_item(tcx, assoc.def_id);
                            let impl_parent_count = tcx.generics_of(data.impl_def_id).count();
                            let impl_gat_args = tcx.mk_args_from_iter(
                                erased_data_args
                                    .iter()
                                    .chain(impl_identity.iter().skip(impl_parent_count)),
                            );
                            self.check_instantiated_predicates_inner(
                                tcx,
                                assoc.def_id,
                                impl_gat_args,
                                depth + 1,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            if tcx.defaultness(assoc.def_id).has_value() {
                                raw_rhs = Some(
                                    tcx.type_of(assoc.def_id)
                                        .instantiate(tcx, impl_gat_args)
                                        .skip_norm_wip(),
                                );
                            }
                        }
                    }
                    if !found_in_impl && tcx.defaultness(trait_assoc.def_id).has_value() {
                        raw_rhs = Some(
                            tcx.type_of(trait_assoc.def_id)
                                .instantiate(tcx, gat_args)
                                .skip_norm_wip(),
                        );
                    }
                    if let Some(rhs_ty) = raw_rhs {
                        self.check_ty_mentions_with(
                            tcx,
                            rhs_ty,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                        let rhs_concrete = !rhs_ty.has_non_region_param()
                            && !rhs_ty.has_non_region_infer()
                            && !rhs_ty.has_escaping_bound_vars()
                            && !has_bound_ty_or_const(rhs_ty.into())
                            && !rhs_ty.references_error();
                        if rhs_concrete {
                            let norm_rhs = tcx
                                .try_normalize_erasing_regions(
                                    full_env,
                                    ty::Unnormalized::new(rhs_ty),
                                )
                                .map_err(|_| {
                                    format!(
                                        "{context}: failed to normalize concrete GAT RHS \
                                         `{rhs_ty}`"
                                    )
                                })?;
                            if collect_callable_methods {
                                self.check_drop_ty(
                                    tcx,
                                    norm_rhs,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                            concrete_rhs = Some(norm_rhs);
                        } else if collect_callable_methods {
                            return Err(format!(
                                "{context}: non-concrete GAT `{}` on callable trait \
                                 `{trait_ref}` cannot be isolated under --extern pruning",
                                tcx.def_path_str(trait_assoc.def_id),
                            ));
                        }
                    }
                }
                Ok(ImplSource::Param(..)) | Err(_) => {
                    return Err(format!(
                        "{context}: failed to resolve concrete GAT impl for `{}`",
                        tcx.def_path_str_with_args(trait_assoc.def_id, gat_args),
                    ));
                }
                Ok(_) => {}
            }
            let self_proj_ty = erase_bound_regions(
                tcx,
                ty::Ty::new_projection(tcx, trait_assoc.def_id, gat_args),
            );
            let gat_replacements: Vec<(ty::Ty<'tcx>, ty::Ty<'tcx>)> = concrete_rhs
                .map(|rhs_ty| (self_proj_ty, erase_bound_regions(tcx, rhs_ty)))
                .into_iter()
                .collect();
            let mut raw_clauses: Vec<ty::Clause<'tcx>> = tcx
                .item_bounds(trait_assoc.def_id)
                .instantiate(tcx, gat_args)
                .skip_norm_wip()
                .iter()
                .collect();
            raw_clauses.extend(
                tcx.predicates_of(trait_assoc.def_id)
                    .instantiate(tcx, gat_args)
                    .predicates
                    .into_iter()
                    .map(|p| p.skip_norm_wip()),
            );
            for clause in rustc_trait_selection::traits::elaborate(tcx, raw_clauses) {
                let clause_kind = erase_bound_regions(
                    tcx,
                    tcx.instantiate_bound_regions_with_erased(clause.kind()),
                );
                self.check_clause_kind_inner(
                    tcx,
                    clause_kind,
                    depth,
                    context,
                    state,
                    reached_const_roots,
                )?;
                let replaced_clause = replace_projections(tcx, clause_kind, &gat_replacements);
                if replaced_clause != clause_kind {
                    self.check_clause_kind_inner(
                        tcx,
                        replaced_clause,
                        depth + 1,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                let mentions_self_proj = replaced_clause != clause_kind
                    || match clause_kind {
                        ty::ClauseKind::Trait(tr) => tr.trait_ref.args.types().any(|t| {
                            t.walk().any(|g| {
                                g.as_type()
                                    .is_some_and(|nt| erase_bound_regions(tcx, nt) == self_proj_ty)
                            })
                        }),
                        ty::ClauseKind::HostEffect(he) => he.trait_ref.args.types().any(|t| {
                            t.walk().any(|g| {
                                g.as_type()
                                    .is_some_and(|nt| erase_bound_regions(tcx, nt) == self_proj_ty)
                            })
                        }),
                        _ => false,
                    };
                let bound_trait_ref = match replaced_clause {
                    ty::ClauseKind::Trait(tr)
                        if tr.polarity == ty::PredicatePolarity::Positive =>
                    {
                        Some(tr.trait_ref)
                    }
                    ty::ClauseKind::HostEffect(he) => Some(he.trait_ref),
                    _ => None,
                };
                if mentions_self_proj && let Some(bound_tr) = bound_trait_ref {
                    let is_sized_builtin = Some(bound_tr.def_id) == sized_trait
                        || Some(bound_tr.def_id) == meta_sized_trait
                        || Some(bound_tr.def_id) == pointee_sized_trait;
                    if is_sized_builtin {
                        continue;
                    }
                    if is_concrete_generic_args(bound_tr.args) {
                        if collect_callable_methods {
                            self.collect_callable_trait_impl_methods(
                                tcx,
                                bound_tr,
                                depth + 1,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        continue;
                    }
                    return Err(format!(
                        "{context}: non-concrete GAT bound `{bound_tr}` on `{}` cannot be \
                         isolated under --extern pruning",
                        tcx.def_path_str(trait_assoc.def_id),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Audit associated-type `item_bounds`, `predicates_of`, inherited
    /// `associated_type_defaults`, supertraits, and trait `where` clauses on a
    /// positive polymorphic trait `impl` (`header_def`) under its typing
    /// environment.
    #[allow(clippy::too_many_arguments)]
    fn audit_poly_impl_assoc_tys_and_item_bounds<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        header_def: LocalDefId,
        impl_env: TypingEnv<'tcx>,
        erased_trait_ref: ty::TraitRef<'tcx>,
        in_const_eval: bool,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() || tcx.def_kind(erased_trait_ref.def_id) != DefKind::Trait {
            return Ok(());
        }
        let impl_identity = ty::GenericArgs::identity_for_item(tcx, header_def.to_def_id());
        let impl_parent_count = tcx.generics_of(header_def.to_def_id()).count();
        let trait_parent_count = tcx.generics_of(erased_trait_ref.def_id).count();
        let sized_trait = tcx.lang_items().sized_trait();
        let meta_sized_trait = tcx.lang_items().meta_sized_trait();
        let pointee_sized_trait = tcx.lang_items().pointee_sized_trait();

        let mut replacements: Vec<(ty::Ty<'tcx>, ty::Ty<'tcx>)> = Vec::new();
        let mut lifetime_only_assocs: Vec<(
            DefId,
            ty::GenericArgsRef<'tcx>,
            LocalDefId,
            TypingEnv<'tcx>,
        )> = Vec::new();
        let mut non_lifetime_gats: Vec<(DefId, Option<DefId>)> = Vec::new();

        for trait_assoc in tcx.associated_items(erased_trait_ref.def_id).in_definition_order() {
            if tcx.def_kind(trait_assoc.def_id) != DefKind::AssocTy {
                continue;
            }
            self.check_trait_assoc_ty_item_bounds_and_default(
                tcx,
                trait_assoc.def_id,
                context,
                state,
                reached_const_roots,
            )?;
            let impl_assoc_did = tcx
                .associated_items(header_def.to_def_id())
                .in_definition_order()
                .find(|a| a.trait_item_def_id() == Some(trait_assoc.def_id))
                .map(|a| a.def_id);
            let own_params = &tcx.generics_of(trait_assoc.def_id).own_params;
            if own_params.iter().all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime)) {
                let assoc_args = tcx.mk_args_from_iter(erased_trait_ref.args.iter().chain(
                    own_params.iter().map(|_| ty::GenericArg::from(tcx.lifetimes.re_erased)),
                ));
                let (assoc_env_def, assoc_env) = impl_assoc_did
                    .and_then(|d| d.as_local())
                    .map(|local_assoc| (local_assoc, TypingEnv::non_body_analysis(tcx, local_assoc)))
                    .unwrap_or((header_def, impl_env));
                let rhs_ty = if let Some(impl_assoc) = impl_assoc_did {
                    if tcx.defaultness(impl_assoc).has_value() {
                        let impl_own = &tcx.generics_of(impl_assoc).own_params;
                        if !impl_own
                            .iter()
                            .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                        {
                            return Err(format!(
                                "{context}: unexpected non-lifetime generics on impl associated \
                                 type `{}`",
                                tcx.def_path_str(impl_assoc),
                            ));
                        }
                        let impl_assoc_args = tcx.mk_args_from_iter(impl_identity.iter().chain(
                            impl_own.iter().map(|_| ty::GenericArg::from(tcx.lifetimes.re_erased)),
                        ));
                        Some(erase_bound_regions(
                            tcx,
                            tcx.type_of(impl_assoc).instantiate(tcx, impl_assoc_args).skip_norm_wip(),
                        ))
                    } else {
                        None
                    }
                } else if tcx.defaultness(trait_assoc.def_id).has_value() {
                    Some(erase_bound_regions(
                        tcx,
                        tcx.type_of(trait_assoc.def_id).instantiate(tcx, assoc_args).skip_norm_wip(),
                    ))
                } else {
                    None
                };
                if let Some(rhs) = rhs_ty {
                    self.check_ty_mentions_with(tcx, rhs, context, state, reached_const_roots)?;
                    self.check_poly_ty_obligations_under_env(
                        tcx,
                        assoc_env_def,
                        assoc_env,
                        rhs,
                        in_const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    let self_proj_ty = erase_bound_regions(
                        tcx,
                        ty::Ty::new_projection(tcx, trait_assoc.def_id, assoc_args),
                    );
                    replacements.push((self_proj_ty, rhs));
                }
                lifetime_only_assocs.push((
                    trait_assoc.def_id,
                    assoc_args,
                    assoc_env_def,
                    assoc_env,
                ));
            } else {
                non_lifetime_gats.push((trait_assoc.def_id, impl_assoc_did));
            }
        }

        for (trait_assoc_did, assoc_args, assoc_env_def, assoc_env) in lifetime_only_assocs {
            let raw_item_bounds: Vec<ty::Clause<'tcx>> = tcx
                .item_bounds(trait_assoc_did)
                .instantiate(tcx, assoc_args)
                .skip_norm_wip()
                .iter()
                .collect();
            for clause in rustc_trait_selection::traits::elaborate(tcx, raw_item_bounds) {
                let clause_kind = erase_bound_regions(
                    tcx,
                    tcx.instantiate_bound_regions_with_erased(clause.kind()),
                );
                self.check_clause_kind_inner(
                    tcx,
                    clause_kind,
                    0,
                    context,
                    state,
                    reached_const_roots,
                )?;
                let replaced_clause = replace_projections(tcx, clause_kind, &replacements);
                if replaced_clause != clause_kind {
                    self.check_clause_kind_inner(
                        tcx,
                        replaced_clause,
                        1,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                self.check_poly_clause_obligations_under_env(
                    tcx,
                    assoc_env_def,
                    assoc_env,
                    replaced_clause,
                    Some(erased_trait_ref),
                    in_const_eval,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
            let raw_preds: Vec<ty::Clause<'tcx>> = tcx
                .predicates_of(trait_assoc_did)
                .instantiate(tcx, assoc_args)
                .predicates
                .into_iter()
                .map(|p| p.skip_norm_wip())
                .collect();
            for clause in rustc_trait_selection::traits::elaborate(tcx, raw_preds) {
                let clause_kind = erase_bound_regions(
                    tcx,
                    tcx.instantiate_bound_regions_with_erased(clause.kind()),
                );
                self.check_clause_kind_inner(
                    tcx,
                    clause_kind,
                    0,
                    context,
                    state,
                    reached_const_roots,
                )?;
                let replaced_clause = replace_projections(tcx, clause_kind, &replacements);
                if replaced_clause != clause_kind {
                    self.check_clause_kind_inner(
                        tcx,
                        replaced_clause,
                        1,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
            }
        }

        for (trait_assoc_did, impl_assoc_did) in non_lifetime_gats {
            let trait_own_len = tcx.generics_of(trait_assoc_did).own_params.len();
            if let Some(local_impl_assoc) = impl_assoc_did.and_then(|d| d.as_local())
                && tcx.generics_of(local_impl_assoc).own_params.len() == trait_own_len
                && tcx.defaultness(local_impl_assoc).has_value()
            {
                let impl_assoc_identity =
                    ty::GenericArgs::identity_for_item(tcx, local_impl_assoc.to_def_id());
                let gat_args = tcx.mk_args_from_iter(
                    erased_trait_ref.args.iter().chain(
                        impl_assoc_identity.iter().skip(impl_parent_count),
                    ),
                );
                let gat_env = TypingEnv::non_body_analysis(tcx, local_impl_assoc);
                let rhs_ty = erase_bound_regions(
                    tcx,
                    tcx.type_of(local_impl_assoc.to_def_id())
                        .instantiate_identity()
                        .skip_norm_wip(),
                );
                self.check_ty_mentions_with(tcx, rhs_ty, context, state, reached_const_roots)?;
                self.check_poly_ty_obligations_under_env(
                    tcx,
                    local_impl_assoc,
                    gat_env,
                    rhs_ty,
                    in_const_eval,
                    context,
                    state,
                    reached_const_roots,
                )?;
                let self_proj_ty = erase_bound_regions(
                    tcx,
                    ty::Ty::new_projection(tcx, trait_assoc_did, gat_args),
                );
                let mut gat_replacements = Vec::with_capacity(replacements.len() + 1);
                gat_replacements.push((self_proj_ty, rhs_ty));
                gat_replacements.extend(replacements.iter().copied());

                let raw_item_bounds: Vec<ty::Clause<'tcx>> = tcx
                    .item_bounds(trait_assoc_did)
                    .instantiate(tcx, gat_args)
                    .skip_norm_wip()
                    .iter()
                    .collect();
                for clause in rustc_trait_selection::traits::elaborate(tcx, raw_item_bounds) {
                    let clause_kind = erase_bound_regions(
                        tcx,
                        tcx.instantiate_bound_regions_with_erased(clause.kind()),
                    );
                    self.check_clause_kind_inner(
                        tcx,
                        clause_kind,
                        0,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    let replaced_clause =
                        replace_projections(tcx, clause_kind, &gat_replacements);
                    if replaced_clause != clause_kind {
                        self.check_clause_kind_inner(
                            tcx,
                            replaced_clause,
                            1,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                    self.check_poly_clause_obligations_under_env(
                        tcx,
                        local_impl_assoc,
                        gat_env,
                        replaced_clause,
                        Some(erased_trait_ref),
                        in_const_eval,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                let raw_preds: Vec<ty::Clause<'tcx>> = tcx
                    .predicates_of(trait_assoc_did)
                    .instantiate(tcx, gat_args)
                    .predicates
                    .into_iter()
                    .map(|p| p.skip_norm_wip())
                    .collect();
                for clause in rustc_trait_selection::traits::elaborate(tcx, raw_preds) {
                    let clause_kind = erase_bound_regions(
                        tcx,
                        tcx.instantiate_bound_regions_with_erased(clause.kind()),
                    );
                    self.check_clause_kind_inner(
                        tcx,
                        clause_kind,
                        0,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    let replaced_clause =
                        replace_projections(tcx, clause_kind, &gat_replacements);
                    if replaced_clause != clause_kind {
                        self.check_clause_kind_inner(
                            tcx,
                            replaced_clause,
                            1,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
            } else {
                let trait_identity = ty::GenericArgs::identity_for_item(tcx, trait_assoc_did);
                let gat_args = tcx.mk_args_from_iter(
                    erased_trait_ref.args.iter().chain(
                        trait_identity.iter().skip(trait_parent_count),
                    ),
                );
                let self_proj_ty = erase_bound_regions(
                    tcx,
                    ty::Ty::new_projection(tcx, trait_assoc_did, gat_args),
                );
                let mut raw_clauses: Vec<ty::Clause<'tcx>> = tcx
                    .item_bounds(trait_assoc_did)
                    .instantiate(tcx, gat_args)
                    .skip_norm_wip()
                    .iter()
                    .collect();
                raw_clauses.extend(
                    tcx.predicates_of(trait_assoc_did)
                        .instantiate(tcx, gat_args)
                        .predicates
                        .into_iter()
                        .map(|p| p.skip_norm_wip()),
                );
                for clause in rustc_trait_selection::traits::elaborate(tcx, raw_clauses) {
                    let clause_kind = erase_bound_regions(
                        tcx,
                        tcx.instantiate_bound_regions_with_erased(clause.kind()),
                    );
                    self.check_clause_kind_inner(
                        tcx,
                        clause_kind,
                        0,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    let bound_tr = match clause_kind {
                        ty::ClauseKind::Trait(tr)
                            if tr.polarity == ty::PredicatePolarity::Positive =>
                        {
                            Some(tr.trait_ref)
                        }
                        ty::ClauseKind::HostEffect(he) => Some(he.trait_ref),
                        ty::ClauseKind::Projection(proj) => {
                            tcx.trait_of_assoc(proj.projection_term.def_id()).map(|td| {
                                ty::TraitRef::from_assoc(tcx, td, proj.projection_term.args)
                            })
                        }
                        _ => None,
                    };
                    if let Some(tr) = bound_tr {
                        let is_sized_builtin = Some(tr.def_id) == sized_trait
                            || Some(tr.def_id) == meta_sized_trait
                            || Some(tr.def_id) == pointee_sized_trait;
                        if is_sized_builtin {
                            continue;
                        }
                        let mentions_self_proj = tr.args.types().any(|t| {
                            t.walk().any(|g| {
                                g.as_type()
                                    .is_some_and(|nt| erase_bound_regions(tcx, nt) == self_proj_ty)
                            })
                        });
                        if mentions_self_proj {
                            return Err(format!(
                                "{context}: non-lifetime polymorphic GAT bound `{tr}` on `{}` \
                                 cannot be isolated under --extern pruning",
                                tcx.def_path_str(trait_assoc_did),
                            ));
                        }
                    }
                }
            }
        }

        let trait_preds: Vec<ty::Clause<'tcx>> = tcx
            .predicates_of(erased_trait_ref.def_id)
            .instantiate(tcx, erased_trait_ref.args)
            .predicates
            .into_iter()
            .map(|p| p.skip_norm_wip())
            .collect();
        for clause in rustc_trait_selection::traits::elaborate(tcx, trait_preds) {
            let clause_kind = erase_bound_regions(
                tcx,
                tcx.instantiate_bound_regions_with_erased(clause.kind()),
            );
            self.check_clause_kind_inner(
                tcx,
                clause_kind,
                0,
                context,
                state,
                reached_const_roots,
            )?;
            let replaced_clause = replace_projections(tcx, clause_kind, &replacements);
            if replaced_clause != clause_kind {
                self.check_clause_kind_inner(
                    tcx,
                    replaced_clause,
                    1,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
            self.check_poly_clause_obligations_under_env(
                tcx,
                header_def,
                impl_env,
                replaced_clause,
                Some(erased_trait_ref),
                in_const_eval,
                context,
                state,
                reached_const_roots,
            )?;
        }
        Ok(())
    }

    /// Resolve a concrete trait obligation (recursing through supertraits,
    /// wrapper/blanket impls, and `Builtin` `Fn`/`Clone`/tuple/array impls)
    /// and enqueue every reachable local impl method, default trait method,
    /// `FnDef`, or `Closure` into `state.reached_aux_instances` so external
    /// generic calls and shims cannot invoke unaudited pruned-extern or
    /// `ForeignMod` bodies.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn collect_callable_trait_impl_methods<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        trait_ref: ty::TraitRef<'tcx>,
        depth: usize,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        let trait_ref = erase_bound_regions(tcx, trait_ref);
        if trait_ref.args.references_error() || !is_concrete_generic_args(trait_ref.args) {
            return Err(format!(
                "{context}: non-concrete callable trait obligation `{trait_ref}` cannot be \
                 isolated under --extern pruning"
            ));
        }
        let typing_env = TypingEnv::fully_monomorphized();
        let trait_ref = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(trait_ref))
            .map_err(|_| {
                format!("{context}: failed to normalize trait obligation `{trait_ref}`")
            })?;
        if !state.visited_callable_traits.insert((trait_ref.def_id, trait_ref.args)) {
            return Ok(());
        }
        if depth >= 32 {
            return Err(format!(
                "{context}: callable trait impl chain exceeded depth limit at `{trait_ref}`"
            ));
        }
        self.check_concrete_trait_impl_chain_inner(
            tcx,
            trait_ref,
            depth,
            context,
            state,
            reached_const_roots,
        )?;
        if tcx.def_kind(trait_ref.def_id) == DefKind::Trait {
            for super_ref in
                rustc_trait_selection::traits::supertraits(tcx, ty::Binder::dummy(trait_ref))
            {
                let super_tr = tcx.instantiate_bound_regions_with_erased(super_ref);
                if (super_tr.def_id, super_tr.args) != (trait_ref.def_id, trait_ref.args) {
                    self.collect_callable_trait_impl_methods(
                        tcx,
                        super_tr,
                        depth + 1,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
            }
        }
        let (infcx, param_env) =
            tcx.infer_ctxt().ignoring_regions().build_with_typing_env(typing_env);
        let obligation = Obligation::new(
            tcx,
            ObligationCause::dummy(),
            param_env,
            ty::Binder::dummy(ty::TraitPredicate {
                trait_ref,
                polarity: ty::PredicatePolarity::Positive,
            }),
        );
        let selection = {
            let mut selcx = SelectionContext::new(&infcx);
            selcx.poly_select(&obligation)
        };
        match selection {
            Ok(Some(ImplSource::UserDefined(data))) => {
                let ocx = ObligationCtxt::new(&infcx);
                ocx.register_obligations(data.nested.iter().cloned());
                let errors = ocx.evaluate_obligations_error_on_ambiguity();
                if !errors.is_empty() {
                    return Err(format!(
                        "{context}: failed to fulfill nested callable trait obligations for \
                         `{trait_ref}`: {:?}",
                        errors[0],
                    ));
                }
                let data_args = infcx.resolve_vars_if_possible(data.args);
                if data_args.has_non_region_infer() {
                    return Err(format!(
                        "{context}: unresolved inference variable in callable trait impl args \
                         for `{trait_ref}`"
                    ));
                }
                self.check_def_id(tcx, data.impl_def_id, context)?;
                let mut overridden: HashSet<DefId> = HashSet::new();
                if let Some(local_impl) = data.impl_def_id.as_local() {
                    self.check_impl_or_trait_header(
                        tcx,
                        local_impl,
                        false,
                        state,
                        reached_const_roots,
                    )?;
                    let erased_data_args = tcx.erase_and_anonymize_regions(data_args);
                    for assoc in tcx.associated_items(data.impl_def_id).in_definition_order() {
                        if let Some(trait_item) = assoc.trait_item_def_id() {
                            overridden.insert(trait_item);
                        }
                        if assoc.is_fn() {
                            let own_params = &tcx.generics_of(assoc.def_id).own_params;
                            if own_params
                                .iter()
                                .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                            {
                                let assoc_args = tcx.mk_args_from_iter(
                                    erased_data_args.iter().chain(
                                        own_params.iter().map(|_| {
                                            ty::GenericArg::from(tcx.lifetimes.re_erased)
                                        }),
                                    ),
                                );
                                state
                                    .reached_aux_instances
                                    .push(ty::Instance::new_raw(assoc.def_id, assoc_args));
                            } else {
                                return Err(format!(
                                    "{context}: polymorphic auxiliary trait impl method `{}` with \
                                     non-lifetime generic parameters cannot be isolated under \
                                     --extern pruning",
                                    tcx.def_path_str(assoc.def_id),
                                ));
                            }
                        } else if matches!(
                            tcx.def_kind(assoc.def_id),
                            DefKind::AssocConst { .. }
                        ) && let Some(local_c) = assoc.def_id.as_local()
                        {
                            let own_params = &tcx.generics_of(assoc.def_id).own_params;
                            if own_params
                                .iter()
                                .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                            {
                                let assoc_args = tcx.mk_args_from_iter(
                                    erased_data_args.iter().chain(
                                        own_params.iter().map(|_| {
                                            ty::GenericArg::from(tcx.lifetimes.re_erased)
                                        }),
                                    ),
                                );
                                reached_const_roots.insert(local_c);
                                if !assoc_args.is_empty() {
                                    state
                                        .reached_ctfe_instances
                                        .push(ty::Instance::new_raw(assoc.def_id, assoc_args));
                                }
                                self.check_hir_tree(
                                    tcx,
                                    local_c,
                                    true,
                                    state,
                                    reached_const_roots,
                                )?;
                            } else {
                                return Err(format!(
                                    "{context}: polymorphic auxiliary trait impl associated \
                                     constant `{}` with non-lifetime generic parameters cannot be \
                                     isolated under --extern pruning",
                                    tcx.def_path_str(assoc.def_id),
                                ));
                            }
                        } else if tcx.def_kind(assoc.def_id) == DefKind::AssocTy
                            && let Some(local_ty) = assoc.def_id.as_local()
                        {
                            self.check_hir_tree(
                                tcx,
                                local_ty,
                                false,
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                }
                self.audit_trait_assoc_tys_and_item_bounds(
                    tcx,
                    trait_ref,
                    true,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
                if trait_ref.def_id.is_local() {
                    for trait_assoc in
                        tcx.associated_items(trait_ref.def_id).in_definition_order()
                    {
                        if trait_assoc.is_fn()
                            && !overridden.contains(&trait_assoc.def_id)
                            && tcx.defaultness(trait_assoc.def_id).has_value()
                        {
                            let own_params = &tcx.generics_of(trait_assoc.def_id).own_params;
                            if own_params
                                .iter()
                                .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                            {
                                let assoc_args = tcx.mk_args_from_iter(
                                    trait_ref.args.iter().chain(
                                        own_params.iter().map(|_| {
                                            ty::GenericArg::from(tcx.lifetimes.re_erased)
                                        }),
                                    ),
                                );
                                state
                                    .reached_aux_instances
                                    .push(ty::Instance::new_raw(trait_assoc.def_id, assoc_args));
                            } else {
                                return Err(format!(
                                    "{context}: polymorphic auxiliary default trait method `{}` \
                                     with non-lifetime generic parameters cannot be isolated under \
                                     --extern pruning",
                                    tcx.def_path_str(trait_assoc.def_id),
                                ));
                            }
                        } else if matches!(
                            tcx.def_kind(trait_assoc.def_id),
                            DefKind::AssocConst { .. }
                        ) && !overridden.contains(&trait_assoc.def_id)
                            && tcx.defaultness(trait_assoc.def_id).has_value()
                            && let Some(local_c) = trait_assoc.def_id.as_local()
                        {
                            let own_params = &tcx.generics_of(trait_assoc.def_id).own_params;
                            if own_params
                                .iter()
                                .all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                            {
                                let assoc_args = tcx.mk_args_from_iter(
                                    trait_ref.args.iter().chain(
                                        own_params.iter().map(|_| {
                                            ty::GenericArg::from(tcx.lifetimes.re_erased)
                                        }),
                                    ),
                                );
                                reached_const_roots.insert(local_c);
                                if !assoc_args.is_empty() {
                                    state.reached_ctfe_instances.push(ty::Instance::new_raw(
                                        trait_assoc.def_id,
                                        assoc_args,
                                    ));
                                }
                                self.check_hir_tree(
                                    tcx,
                                    local_c,
                                    true,
                                    state,
                                    reached_const_roots,
                                )?;
                            } else {
                                return Err(format!(
                                    "{context}: polymorphic auxiliary default associated \
                                     constant `{}` with non-lifetime generic parameters cannot be \
                                     isolated under --extern pruning",
                                    tcx.def_path_str(trait_assoc.def_id),
                                ));
                            }
                        }
                    }
                }
                for nested in data.nested {
                    let pred = infcx.resolve_vars_if_possible(nested.predicate);
                    if pred.has_non_region_infer() {
                        return Err(format!(
                            "{context}: unresolved inference variable in nested callable \
                             obligation `{pred}` for `{trait_ref}`"
                        ));
                    }
                    match tcx.instantiate_bound_regions_with_erased(pred.kind()) {
                        ty::PredicateKind::Clause(ty::ClauseKind::Trait(nested_tr))
                            if nested_tr.polarity == ty::PredicatePolarity::Positive =>
                        {
                            self.collect_callable_trait_impl_methods(
                                tcx,
                                nested_tr.trait_ref,
                                depth + 1,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        ty::PredicateKind::Clause(ty::ClauseKind::HostEffect(nested_he)) => {
                            self.collect_callable_trait_impl_methods(
                                tcx,
                                nested_he.trait_ref,
                                depth + 1,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        ty::PredicateKind::Ambiguous => {
                            return Err(format!(
                                "{context}: ambiguous nested callable obligation `{pred}` for \
                                 `{trait_ref}`"
                            ));
                        }
                        _ => {}
                    }
                }
                Ok(())
            }
            Ok(Some(ImplSource::Builtin(_, nested))) => {
                let ocx = ObligationCtxt::new(&infcx);
                ocx.register_obligations(nested.iter().cloned());
                let errors = ocx.evaluate_obligations_error_on_ambiguity();
                if !errors.is_empty() {
                    return Err(format!(
                        "{context}: failed to fulfill builtin callable trait obligations for \
                         `{trait_ref}`: {:?}",
                        errors[0],
                    ));
                }
                match *trait_ref.self_ty().kind() {
                    ty::FnDef(fn_did, fn_args) => {
                        if !fn_did.is_local() {
                            for arg_ty in fn_args.types() {
                                self.check_drop_ty(
                                    tcx,
                                    arg_ty,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                        }
                        if !is_concrete_generic_args(fn_args) {
                            return Err(format!(
                                "{context}: non-concrete callable FnDef `{}` cannot be isolated \
                                 under --extern pruning",
                                tcx.def_path_str_with_args(fn_did, fn_args),
                            ));
                        }
                        let inst = ty::Instance::try_resolve(tcx, typing_env, fn_did, fn_args)
                            .map_err(|_| {
                                format!(
                                    "{context}: failed to resolve callable FnDef `{}`",
                                    tcx.def_path_str_with_args(fn_did, fn_args),
                                )
                            })?
                            .ok_or_else(|| {
                                format!(
                                    "{context}: unresolved callable FnDef `{}`",
                                    tcx.def_path_str_with_args(fn_did, fn_args),
                                )
                            })?;
                        self.check_def_id(tcx, inst.def_id(), context)?;
                        if should_enqueue_aux_instance(tcx, inst) {
                            state.reached_aux_instances.push(inst);
                        }
                        if !inst.def_id().is_local() {
                            for arg_ty in inst.args.types() {
                                self.check_drop_ty(
                                    tcx,
                                    arg_ty,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                            self.check_external_callable_traits(
                                tcx,
                                inst.def_id(),
                                inst.args,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                    ty::Closure(closure_did, closure_args)
                    | ty::Coroutine(closure_did, closure_args)
                    | ty::CoroutineClosure(closure_did, closure_args) => {
                        if !is_concrete_generic_args(closure_args) {
                            return Err(format!(
                                "{context}: non-concrete callable closure/coroutine `{}` cannot \
                                 be isolated under --extern pruning",
                                tcx.def_path_str(closure_did),
                            ));
                        }
                        if closure_did.is_local() {
                            state
                                .reached_aux_instances
                                .push(ty::Instance::new_raw(closure_did, closure_args));
                        }
                    }
                    _ => {}
                }
                if tcx.is_lang_item(trait_ref.def_id, hir::LangItem::Destruct) {
                    self.check_drop_ty(
                        tcx,
                        trait_ref.self_ty(),
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                self.audit_trait_assoc_tys_and_item_bounds(
                    tcx,
                    trait_ref,
                    true,
                    depth + 1,
                    context,
                    state,
                    reached_const_roots,
                )?;
                for nested_obl in nested {
                    let pred = infcx.resolve_vars_if_possible(nested_obl.predicate);
                    if pred.has_non_region_infer() {
                        return Err(format!(
                            "{context}: unresolved inference variable in builtin callable \
                             obligation `{pred}` for `{trait_ref}`"
                        ));
                    }
                    match tcx.instantiate_bound_regions_with_erased(pred.kind()) {
                        ty::PredicateKind::Clause(ty::ClauseKind::Trait(nested_tr))
                            if nested_tr.polarity == ty::PredicatePolarity::Positive =>
                        {
                            self.collect_callable_trait_impl_methods(
                                tcx,
                                nested_tr.trait_ref,
                                depth + 1,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        ty::PredicateKind::Clause(ty::ClauseKind::HostEffect(nested_he)) => {
                            self.collect_callable_trait_impl_methods(
                                tcx,
                                nested_he.trait_ref,
                                depth + 1,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        ty::PredicateKind::Ambiguous => {
                            return Err(format!(
                                "{context}: ambiguous builtin callable obligation `{pred}` for \
                                 `{trait_ref}`"
                            ));
                        }
                        _ => {}
                    }
                }
                Ok(())
            }
            Ok(Some(ImplSource::Param(..))) => Err(format!(
                "{context}: concrete callable trait obligation `{trait_ref}` resolved via ParamEnv"
            )),
            Ok(None) | Err(_) => Err(format!(
                "{context}: failed to resolve concrete callable trait obligation `{trait_ref}`"
            )),
        }
    }

    /// Audit every concrete positive trait bound on a non-local generic
    /// callable (`callee_did` instantiated with `callee_args`), enqueuing all
    /// reachable local trait-impl methods, `FnDef`s, and closures into
    /// `state.reached_aux_instances`.
    pub(super) fn check_external_callable_traits<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        callee_did: DefId,
        callee_args: ty::GenericArgsRef<'tcx>,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() || callee_did.is_local() {
            return Ok(());
        }
        if callee_args.references_error() || !is_concrete_generic_args(callee_args) {
            return Err(format!(
                "{context}: non-concrete external callable `{}` cannot be isolated under \
                 --extern pruning",
                tcx.def_path_str_with_args(callee_did, callee_args),
            ));
        }
        let erased_args = tcx.erase_and_anonymize_regions(callee_args);
        let inst_preds: Vec<ty::Clause<'tcx>> = tcx
            .predicates_of(callee_did)
            .instantiate(tcx, erased_args)
            .predicates
            .into_iter()
            .map(|p| p.skip_norm_wip())
            .collect();
        for clause in rustc_trait_selection::traits::elaborate(tcx, inst_preds) {
            match tcx.instantiate_bound_regions_with_erased(clause.kind()) {
                ty::ClauseKind::Trait(tr) if tr.polarity == ty::PredicatePolarity::Positive => {
                    self.collect_callable_trait_impl_methods(
                        tcx,
                        tr.trait_ref,
                        0,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                ty::ClauseKind::HostEffect(pred) => {
                    self.collect_callable_trait_impl_methods(
                        tcx,
                        pred.trait_ref,
                        0,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn check_mir_body<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        body: &mir::Body<'tcx>,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        let mut seen_promoted = HashSet::new();
        self.check_mir_body_inner(
            tcx,
            typing_env,
            body,
            MirAuditMode::Selected,
            &mut seen_promoted,
            state,
            reached_const_roots,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_mir_body_inner<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        typing_env: TypingEnv<'tcx>,
        body: &mir::Body<'tcx>,
        mode: MirAuditMode,
        seen_promoted: &mut HashSet<(DefId, ty::GenericArgsRef<'tcx>, mir::Promoted)>,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        self.check_span(tcx, body.span, "selected MIR body")?;
        for scope_data in &body.source_scopes {
            self.check_span(tcx, scope_data.span, "selected MIR source scope")?;
        }
        for decl in &body.local_decls {
            self.check_span(tcx, decl.source_info.span, "selected MIR local")?;
            self.check_ty_mentions_with(
                tcx,
                decl.ty,
                "selected MIR local type",
                state,
                reached_const_roots,
            )?;
        }
        if let Some(req_consts) = body.required_consts.as_deref() {
            for const_op in req_consts {
                self.check_span(tcx, const_op.span, "selected MIR required_const")?;
                self.check_mir_const(
                    tcx,
                    typing_env,
                    const_op.const_,
                    seen_promoted,
                    state,
                    reached_const_roots,
                    "selected MIR required_const",
                )?;
            }
        }
        struct MirIsolationVisitor<'a, 'tcx> {
            check: &'a SelectedIsolationCheck,
            tcx: TyCtxt<'tcx>,
            typing_env: TypingEnv<'tcx>,
            body: &'a mir::Body<'tcx>,
            mode: MirAuditMode,
            seen_promoted: &'a mut HashSet<(DefId, ty::GenericArgsRef<'tcx>, mir::Promoted)>,
            state: &'a mut IsolationVisitState<'tcx>,
            reached_const_roots: &'a mut HashSet<LocalDefId>,
            violation: Option<String>,
        }
        impl<'tcx> MirIsolationVisitor<'_, 'tcx> {
            fn record(&mut self, res: extract::Result<()>) {
                if self.violation.is_none()
                    && let Err(msg) = res
                {
                    self.violation = Some(msg);
                }
            }
        }
        impl<'tcx> MirVisitor<'tcx> for MirIsolationVisitor<'_, 'tcx> {
            fn visit_statement(
                &mut self,
                statement: &mir::Statement<'tcx>,
                location: mir::Location,
            ) {
                if self.violation.is_some() {
                    return;
                }
                let span_res = self.check.check_span(
                    self.tcx,
                    statement.source_info.span,
                    "selected MIR statement",
                );
                self.record(span_res);
                if let mir::StatementKind::Assign(assign) = &statement.kind
                    && let mir::Rvalue::ThreadLocalRef(did) = &assign.1
                {
                    let res = self.check.check_def_id(self.tcx, *did, "selected MIR thread-local");
                    self.record(res);
                    if let Some(local) = did.as_local() {
                        self.reached_const_roots.insert(local);
                        let res = self.check.check_hir_tree(
                            self.tcx,
                            local,
                            true,
                            self.state,
                            self.reached_const_roots,
                        );
                        self.record(res);
                    }
                }
                self.super_statement(statement, location);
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
                        let res = self.check.check_unsize_cast(
                            self.tcx,
                            source_ty,
                            *target_ty,
                            "selected MIR Unsize coercion",
                            self.state,
                            self.reached_const_roots,
                        );
                        self.record(res);
                    }
                    mir::Rvalue::Cast(
                        mir::CastKind::PointerCoercion(
                            PointerCoercion::ReifyFnPointer(_)
                            | PointerCoercion::ClosureFnPointer(_),
                            _,
                        ),
                        operand,
                        _,
                    ) => {
                        let fn_ty = operand.ty(self.body, self.tcx);
                        let res = self.check.check_ty_mentions_with(
                            self.tcx,
                            fn_ty,
                            "selected MIR fn-ptr coercion",
                            self.state,
                            self.reached_const_roots,
                        );
                        self.record(res);
                        match *fn_ty.kind() {
                            ty::FnDef(did, args) => {
                                if !is_concrete_generic_args(args) {
                                    self.record(Err(format!(
                                        "selected MIR fn-ptr coercion of non-concrete `{}` cannot \
                                         be isolated under --extern pruning",
                                        self.tcx.def_path_str_with_args(did, args),
                                    )));
                                } else {
                                    match ty::Instance::try_resolve(
                                        self.tcx,
                                        self.typing_env,
                                        did,
                                        args,
                                    ) {
                                        Ok(Some(inst)) => {
                                            let r = self.check.check_def_id(
                                                self.tcx,
                                                inst.def_id(),
                                                "selected MIR fn-ptr target",
                                            );
                                            self.record(r);
                                            let r = self.check.check_generic_args_with(
                                                self.tcx,
                                                inst.args,
                                                "selected MIR fn-ptr target args",
                                                self.state,
                                                self.reached_const_roots,
                                            );
                                            self.record(r);
                                            let r = self.check.check_instantiated_predicates(
                                                self.tcx,
                                                inst.def_id(),
                                                inst.args,
                                                "selected MIR fn-ptr target predicates",
                                                self.state,
                                                self.reached_const_roots,
                                            );
                                            self.record(r);
                                            if should_enqueue_aux_instance(self.tcx, inst) {
                                                self.state.reached_aux_instances.push(inst);
                                            }
                                        }
                                        Ok(None) | Err(_) => {
                                            self.record(Err(format!(
                                                "selected MIR fn-ptr coercion failed to resolve \
                                                 `{}`",
                                                self.tcx.def_path_str_with_args(did, args),
                                            )));
                                        }
                                    }
                                    if !did.is_local() {
                                        let r = self.check.check_external_callable_traits(
                                            self.tcx,
                                            did,
                                            args,
                                            "selected MIR external fn-ptr target",
                                            self.state,
                                            self.reached_const_roots,
                                        );
                                        self.record(r);
                                        for arg_ty in args.types() {
                                            let r = self.check.check_drop_ty(
                                                self.tcx,
                                                arg_ty,
                                                "selected MIR external fn-ptr drop arg",
                                                self.state,
                                                self.reached_const_roots,
                                            );
                                            self.record(r);
                                        }
                                    }
                                }
                            }
                            ty::Closure(did, args) => {
                                if !is_concrete_generic_args(args) {
                                    self.record(Err(format!(
                                        "selected MIR fn-ptr coercion of non-concrete closure \
                                         `{}` cannot be isolated under --extern pruning",
                                        self.tcx.def_path_str(did),
                                    )));
                                } else if did.is_local() {
                                    self.state
                                        .reached_aux_instances
                                        .push(ty::Instance::new_raw(did, args));
                                }
                            }
                            _ => {
                                self.record(Err(format!(
                                    "selected MIR fn-ptr coercion of unsupported type `{fn_ty}` \
                                     cannot be isolated under --extern pruning"
                                )));
                            }
                        }
                    }
                    mir::Rvalue::Repeat(operand, count)
                        if count.try_to_target_usize(self.tcx).is_none_or(|n| n > 1) =>
                    {
                        let elem_ty = operand.ty(self.body, self.tcx);
                        let is_unevaluated_const = matches!(
                            operand,
                            mir::Operand::Constant(c)
                                if matches!(c.const_, mir::Const::Unevaluated(..))
                        );
                        if !is_unevaluated_const
                            || self.tcx.type_is_copy_modulo_regions(
                                TypingEnv::fully_monomorphized(),
                                elem_ty,
                            )
                        {
                            let res = self.check.check_copy_ty(
                                self.tcx,
                                elem_ty,
                                "selected MIR repeat",
                                self.state,
                                self.reached_const_roots,
                            );
                            self.record(res);
                        }
                    }
                    _ => {}
                }
                self.super_rvalue(rvalue, location);
            }

            fn visit_operand(&mut self, operand: &mir::Operand<'tcx>, location: mir::Location) {
                if self.violation.is_some() {
                    return;
                }
                if let mir::Operand::Copy(place) = operand {
                    let elem_ty = place.ty(self.body, self.tcx).ty;
                    let res = self.check.check_copy_ty(
                        self.tcx,
                        elem_ty,
                        "selected MIR copy",
                        self.state,
                        self.reached_const_roots,
                    );
                    self.record(res);
                }
                self.super_operand(operand, location);
            }

            fn visit_terminator(
                &mut self,
                terminator: &mir::Terminator<'tcx>,
                location: mir::Location,
            ) {
                if self.violation.is_some() {
                    return;
                }
                let span_res = self.check.check_span(
                    self.tcx,
                    terminator.source_info.span,
                    "selected MIR terminator",
                );
                self.record(span_res);
                match &terminator.kind {
                    mir::TerminatorKind::Call { func, args, target, .. } => {
                        let fn_ty = func.ty(self.body, self.tcx);
                        let res = self.check.check_ty_mentions_with(
                            self.tcx,
                            fn_ty,
                            "selected MIR call",
                            self.state,
                            self.reached_const_roots,
                        );
                        self.record(res);
                        for arg in args {
                            let arg_ty = arg.node.ty(self.body, self.tcx);
                            let res = self.check.check_ty_mentions_with(
                                self.tcx,
                                arg_ty,
                                "selected MIR call arg",
                                self.state,
                                self.reached_const_roots,
                            );
                            self.record(res);
                        }
                        if let ty::FnDef(callee_did, callee_args) = *fn_ty.kind() {
                            if !callee_did.is_local() {
                                if matches!(
                                    extract::core_def_path(self.tcx, callee_did).as_deref(),
                                    Some(
                                        "core::mem::drop"
                                            | "core::ptr::drop_in_place"
                                            | "core::mem::needs_drop"
                                            | "core::intrinsics::needs_drop"
                                    )
                                ) {
                                    for drop_arg_ty in callee_args.types() {
                                        let r = self.check.check_drop_ty(
                                            self.tcx,
                                            drop_arg_ty,
                                            "selected MIR drop call",
                                            self.state,
                                            self.reached_const_roots,
                                        );
                                        self.record(r);
                                    }
                                }
                                // External calls inside audited auxiliary or
                                // CTFE bodies, or diverging external calls in
                                // selected bodies (e.g. `panic_any(v)`,
                                // `drop(v)`, `v.clear()`, `assume_init_drop`,
                                // `ManuallyDrop::drop`, `needs_drop`,
                                // `Result::ok`, `const_destruct`) can run or
                                // query destructors without emitting a local
                                // `TerminatorKind::Drop`.
                                if matches!(
                                    self.mode,
                                    MirAuditMode::Auxiliary | MirAuditMode::Ctfe
                                ) || target.is_none()
                                {
                                    for arg in args {
                                        let arg_ty = arg.node.ty(self.body, self.tcx);
                                        let drop_candidate = match *arg_ty.kind() {
                                            ty::Ref(_, inner, mir::Mutability::Mut)
                                            | ty::RawPtr(inner, mir::Mutability::Mut) => {
                                                Some(inner)
                                            }
                                            ty::Ref(_, inner, mir::Mutability::Not)
                                            | ty::RawPtr(inner, mir::Mutability::Not) => {
                                                if !inner.is_freeze(self.tcx, self.typing_env) {
                                                    Some(inner)
                                                } else {
                                                    None
                                                }
                                            }
                                            _ => Some(arg_ty),
                                        };
                                        if let Some(cand) = drop_candidate {
                                            let r = self.check.check_drop_ty(
                                                self.tcx,
                                                cand,
                                                "external call drop arg",
                                                self.state,
                                                self.reached_const_roots,
                                            );
                                            self.record(r);
                                        }
                                    }
                                    for generic_ty in callee_args.types() {
                                        let r = self.check.check_drop_ty(
                                            self.tcx,
                                            generic_ty,
                                            "external call generic drop arg",
                                            self.state,
                                            self.reached_const_roots,
                                        );
                                        self.record(r);
                                    }
                                }
                            }
                            if !callee_did.is_local() {
                                let r = self.check.check_external_callable_traits(
                                    self.tcx,
                                    callee_did,
                                    callee_args,
                                    "selected MIR external generic call",
                                    self.state,
                                    self.reached_const_roots,
                                );
                                self.record(r);
                            }
                            let is_diverging = target.is_none();
                            if is_diverging
                                || matches!(
                                    self.mode,
                                    MirAuditMode::Ctfe | MirAuditMode::Auxiliary
                                )
                            {
                                if !is_concrete_generic_args(callee_args) {
                                    self.record(Err(format!(
                                        "non-concrete call to `{}` cannot be isolated under \
                                         --extern pruning",
                                        self.tcx.def_path_str_with_args(callee_did, callee_args),
                                    )));
                                } else {
                                    match ty::Instance::try_resolve(
                                        self.tcx,
                                        self.typing_env,
                                        callee_did,
                                        callee_args,
                                    ) {
                                        Ok(Some(inst)) => {
                                            let r = self.check.check_def_id(
                                                self.tcx,
                                                inst.def_id(),
                                                "selected MIR resolved call",
                                            );
                                            self.record(r);
                                            let r = self.check.check_generic_args_with(
                                                self.tcx,
                                                inst.args,
                                                "selected MIR resolved call args",
                                                self.state,
                                                self.reached_const_roots,
                                            );
                                            self.record(r);
                                            let r = self.check.check_instantiated_predicates(
                                                self.tcx,
                                                inst.def_id(),
                                                inst.args,
                                                "selected MIR resolved call predicates",
                                                self.state,
                                                self.reached_const_roots,
                                            );
                                            self.record(r);
                                            if self.mode == MirAuditMode::Ctfe
                                                && let Some(local) = inst.def_id().as_local()
                                                && ctfe::has_ctfe_mir(self.tcx, inst.def_id())
                                            {
                                                self.reached_const_roots.insert(local);
                                                if !inst.args.is_empty()
                                                    && is_concrete_generic_args(inst.args)
                                                {
                                                    self.state.reached_ctfe_instances.push(inst);
                                                }
                                            } else if should_enqueue_aux_instance(self.tcx, inst) {
                                                self.state.reached_aux_instances.push(inst);
                                            }
                                        }
                                        Ok(None) | Err(_) => {
                                            self.record(Err(format!(
                                                "failed to resolve call `{}` under --extern \
                                                 pruning",
                                                self.tcx
                                                    .def_path_str_with_args(callee_did, callee_args),
                                            )));
                                        }
                                    }
                                }
                            }
                        } else if (target.is_none()
                            || matches!(
                                self.mode,
                                MirAuditMode::Ctfe | MirAuditMode::Auxiliary
                            ))
                            && !matches!(*fn_ty.kind(), ty::FnPtr(..))
                        {
                            self.record(Err(format!(
                                "indirect or non-concrete call `{fn_ty}` cannot be isolated under \
                                 --extern pruning"
                            )));
                        }
                    }
                    mir::TerminatorKind::TailCall { func, args, .. } => {
                        let fn_ty = func.ty(self.body, self.tcx);
                        let res = self.check.check_ty_mentions_with(
                            self.tcx,
                            fn_ty,
                            "selected MIR call",
                            self.state,
                            self.reached_const_roots,
                        );
                        self.record(res);
                        for arg in args {
                            let arg_ty = arg.node.ty(self.body, self.tcx);
                            let res = self.check.check_ty_mentions_with(
                                self.tcx,
                                arg_ty,
                                "selected MIR call arg",
                                self.state,
                                self.reached_const_roots,
                            );
                            self.record(res);
                        }
                        if let ty::FnDef(callee_did, callee_args) = *fn_ty.kind() {
                            if !callee_did.is_local() {
                                for arg in args {
                                    let arg_ty = arg.node.ty(self.body, self.tcx);
                                    let drop_candidate = match *arg_ty.kind() {
                                        ty::Ref(_, inner, mir::Mutability::Mut)
                                        | ty::RawPtr(inner, mir::Mutability::Mut) => Some(inner),
                                        ty::Ref(_, inner, mir::Mutability::Not)
                                        | ty::RawPtr(inner, mir::Mutability::Not) => {
                                            if !inner.is_freeze(self.tcx, self.typing_env) {
                                                Some(inner)
                                            } else {
                                                None
                                            }
                                        }
                                        _ => Some(arg_ty),
                                    };
                                    if let Some(cand) = drop_candidate {
                                        let r = self.check.check_drop_ty(
                                            self.tcx,
                                            cand,
                                            "selected MIR external tailcall drop arg",
                                            self.state,
                                            self.reached_const_roots,
                                        );
                                        self.record(r);
                                    }
                                }
                                for drop_arg_ty in callee_args.types() {
                                    let r = self.check.check_drop_ty(
                                        self.tcx,
                                        drop_arg_ty,
                                        "selected MIR drop tailcall",
                                        self.state,
                                        self.reached_const_roots,
                                    );
                                    self.record(r);
                                }
                            }
                            if !callee_did.is_local() {
                                let r = self.check.check_external_callable_traits(
                                    self.tcx,
                                    callee_did,
                                    callee_args,
                                    "selected MIR external generic tailcall",
                                    self.state,
                                    self.reached_const_roots,
                                );
                                self.record(r);
                            }
                            if !is_concrete_generic_args(callee_args) {
                                self.record(Err(format!(
                                    "non-concrete tail call to `{}` cannot be isolated under \
                                     --extern pruning",
                                    self.tcx.def_path_str_with_args(callee_did, callee_args),
                                )));
                            } else {
                                match ty::Instance::try_resolve(
                                    self.tcx,
                                    self.typing_env,
                                    callee_did,
                                    callee_args,
                                ) {
                                    Ok(Some(inst)) => {
                                        let r = self.check.check_def_id(
                                            self.tcx,
                                            inst.def_id(),
                                            "selected MIR tail call",
                                        );
                                        self.record(r);
                                        let r = self.check.check_generic_args_with(
                                            self.tcx,
                                            inst.args,
                                            "selected MIR tail call args",
                                            self.state,
                                            self.reached_const_roots,
                                        );
                                        self.record(r);
                                        let r = self.check.check_instantiated_predicates(
                                            self.tcx,
                                            inst.def_id(),
                                            inst.args,
                                            "selected MIR tail call predicates",
                                            self.state,
                                            self.reached_const_roots,
                                        );
                                        self.record(r);
                                        if should_enqueue_aux_instance(self.tcx, inst) {
                                            self.state.reached_aux_instances.push(inst);
                                        }
                                    }
                                    Ok(None) | Err(_) => {
                                        self.record(Err(format!(
                                            "failed to resolve tail call `{}` under --extern \
                                             pruning",
                                            self.tcx.def_path_str_with_args(callee_did, callee_args),
                                        )));
                                    }
                                }
                            }
                        } else if !matches!(*fn_ty.kind(), ty::FnPtr(..)) {
                            self.record(Err(format!(
                                "indirect or non-concrete tail call `{fn_ty}` cannot be isolated \
                                 under --extern pruning"
                            )));
                        }
                    }
                    mir::TerminatorKind::Drop { place, .. } => {
                        let drop_ty = place.ty(self.body, self.tcx).ty;
                        let res = self.check.check_drop_ty(
                            self.tcx,
                            drop_ty,
                            "selected MIR drop",
                            self.state,
                            self.reached_const_roots,
                        );
                        self.record(res);
                    }
                    mir::TerminatorKind::InlineAsm { operands, .. } => {
                        for op in operands {
                            match op {
                                mir::InlineAsmOperand::SymFn { value } => {
                                    let sym_ty = value.const_.ty();
                                    let res = self.check.check_ty_mentions_with(
                                        self.tcx,
                                        sym_ty,
                                        "selected MIR inline asm sym fn",
                                        self.state,
                                        self.reached_const_roots,
                                    );
                                    self.record(res);
                                    match *sym_ty.kind() {
                                        ty::FnDef(did, args) => {
                                            if !is_concrete_generic_args(args) {
                                                self.record(Err(format!(
                                                    "non-concrete inline-asm SymFn `{}` cannot be \
                                                     isolated under --extern pruning",
                                                    self.tcx.def_path_str_with_args(did, args),
                                                )));
                                            } else {
                                                match ty::Instance::try_resolve(
                                                    self.tcx,
                                                    self.typing_env,
                                                    did,
                                                    args,
                                                ) {
                                                    Ok(Some(inst)) => {
                                                        let r = self.check.check_def_id(
                                                            self.tcx,
                                                            inst.def_id(),
                                                            "selected MIR inline asm sym fn target",
                                                        );
                                                        self.record(r);
                                                        let r = self.check.check_generic_args_with(
                                                            self.tcx,
                                                            inst.args,
                                                            "selected MIR inline asm sym fn args",
                                                            self.state,
                                                            self.reached_const_roots,
                                                        );
                                                        self.record(r);
                                                        let r = self
                                                            .check
                                                            .check_instantiated_predicates(
                                                                self.tcx,
                                                                inst.def_id(),
                                                                inst.args,
                                                                "selected MIR inline asm sym fn \
                                                                 predicates",
                                                                self.state,
                                                                self.reached_const_roots,
                                                            );
                                                        self.record(r);
                                                        if should_enqueue_aux_instance(
                                                            self.tcx, inst,
                                                        ) {
                                                            self.state
                                                                .reached_aux_instances
                                                                .push(inst);
                                                        }
                                                    }
                                                    Ok(None) | Err(_) => {
                                                        self.record(Err(format!(
                                                            "failed to resolve inline-asm SymFn \
                                                             `{}` under --extern pruning",
                                                            self.tcx
                                                                .def_path_str_with_args(did, args),
                                                        )));
                                                    }
                                                }
                                                if !did.is_local() {
                                                    let r =
                                                        self.check.check_external_callable_traits(
                                                            self.tcx,
                                                            did,
                                                            args,
                                                            "selected MIR inline asm external sym \
                                                             fn",
                                                            self.state,
                                                            self.reached_const_roots,
                                                        );
                                                    self.record(r);
                                                    for arg_ty in args.types() {
                                                        let r = self.check.check_drop_ty(
                                                            self.tcx,
                                                            arg_ty,
                                                            "selected MIR inline asm sym fn drop",
                                                            self.state,
                                                            self.reached_const_roots,
                                                        );
                                                        self.record(r);
                                                    }
                                                }
                                            }
                                        }
                                        ty::Closure(did, args) => {
                                            if !is_concrete_generic_args(args) {
                                                self.record(Err(format!(
                                                    "non-concrete inline-asm SymFn closure `{}` \
                                                     cannot be isolated under --extern pruning",
                                                    self.tcx.def_path_str(did),
                                                )));
                                            } else if did.is_local() {
                                                self.state
                                                    .reached_aux_instances
                                                    .push(ty::Instance::new_raw(did, args));
                                            }
                                        }
                                        _ => {
                                            self.record(Err(format!(
                                                "unsupported inline-asm SymFn type `{sym_ty}` \
                                                 cannot be isolated under --extern pruning"
                                            )));
                                        }
                                    }
                                }
                                mir::InlineAsmOperand::SymStatic { def_id } => {
                                    let res = self.check.check_def_id(
                                        self.tcx,
                                        *def_id,
                                        "selected MIR inline asm sym static",
                                    );
                                    self.record(res);
                                    if let Some(local) = def_id.as_local() {
                                        self.reached_const_roots.insert(local);
                                        let res = self.check.check_hir_tree(
                                            self.tcx,
                                            local,
                                            true,
                                            self.state,
                                            self.reached_const_roots,
                                        );
                                        self.record(res);
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    _ => {}
                }
                self.super_terminator(terminator, location);
            }

            fn visit_const_operand(
                &mut self,
                constant: &mir::ConstOperand<'tcx>,
                location: mir::Location,
            ) {
                if self.violation.is_some() {
                    return;
                }
                let span_res =
                    self.check.check_span(self.tcx, constant.span, "selected MIR constant");
                self.record(span_res);
                let res = self.check.check_mir_const(
                    self.tcx,
                    self.typing_env,
                    constant.const_,
                    self.seen_promoted,
                    self.state,
                    self.reached_const_roots,
                    "selected MIR constant",
                );
                self.record(res);
                self.super_const_operand(constant, location);
            }

            fn visit_ty(&mut self, ty: ty::Ty<'tcx>, _ctx: mir::visit::TyContext) {
                if self.violation.is_some() {
                    return;
                }
                let res = self.check.check_ty_mentions_with(
                    self.tcx,
                    ty,
                    "selected MIR type",
                    self.state,
                    self.reached_const_roots,
                );
                self.record(res);
            }
        }
        let mut visitor = MirIsolationVisitor {
            check: self,
            tcx,
            typing_env,
            body,
            mode,
            seen_promoted,
            state,
            reached_const_roots,
            violation: None,
        };
        visitor.visit_body(body);
        if let Some(msg) = visitor.violation {
            return Err(msg);
        }
        Ok(())
    }

    /// Returns `true` if `tail` (the source text immediately following a
    /// pruned-extern macro span up to an item's `hir_span.lo()`) closes an
    /// outer attribute `#[...]` and contains only whitespace, comments, and
    /// additional outer attributes up to the item header.
    ///
    /// Uses `rustc_lexer::tokenize` so raw strings (`r#"..."#`, `br#"..."#`,
    /// `cr#"..."#`), char literals (`']'`, `'}'`, `';'`), doc comments, and
    /// nested block comments are lexed identically to `rustc`.
    fn tail_is_outer_attr_attachment(tail: &str) -> bool {
        use rustc_lexer::{FrontmatterAllowed, TokenKind};

        let mut tokens = rustc_lexer::tokenize(tail, FrontmatterAllowed::No).filter(|t| {
            !matches!(
                t.kind,
                TokenKind::Whitespace
                    | TokenKind::LineComment { .. }
                    | TokenKind::BlockComment { terminated: true, .. }
            )
        });
        // Step 1: advance from inside the outer attribute containing the macro
        // invocation to its closing `]`, forbidding top-level `;` or `}` that
        // belong to a preceding item/statement instead.
        let mut nested_brackets = 0usize;
        let mut nested_braces = 0usize;
        let mut nested_parens = 0usize;
        let mut closed_attr = false;
        for tok in tokens.by_ref() {
            match tok.kind {
                TokenKind::BlockComment { terminated: false, .. } => return false,
                TokenKind::OpenBracket => nested_brackets += 1,
                TokenKind::CloseBracket => {
                    if nested_brackets == 0 && nested_braces == 0 && nested_parens == 0 {
                        closed_attr = true;
                        break;
                    }
                    nested_brackets = nested_brackets.saturating_sub(1);
                }
                TokenKind::OpenBrace => nested_braces += 1,
                TokenKind::CloseBrace => {
                    if nested_braces == 0 {
                        return false;
                    }
                    nested_braces -= 1;
                }
                TokenKind::OpenParen => nested_parens += 1,
                TokenKind::CloseParen => {
                    nested_parens = nested_parens.saturating_sub(1);
                }
                TokenKind::Semi
                    if nested_brackets == 0 && nested_braces == 0 && nested_parens == 0 =>
                {
                    return false;
                }
                _ => {}
            }
        }
        if !closed_attr {
            return false;
        }
        // Step 2: everything between that `]` and `item_span.lo()` must be
        // whitespace, comments, or additional balanced `#[...]` outer
        // attributes.
        while let Some(tok) = tokens.next() {
            if tok.kind != TokenKind::Pound {
                return false;
            }
            let Some(next) = tokens.next() else {
                return false;
            };
            if next.kind != TokenKind::OpenBracket {
                return false;
            }
            let mut depth = 1usize;
            for inner in tokens.by_ref() {
                match inner.kind {
                    TokenKind::BlockComment { terminated: false, .. } => return false,
                    TokenKind::OpenBracket => depth += 1,
                    TokenKind::CloseBracket => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if depth != 0 {
                return false;
            }
        }
        true
    }

    /// Returns `true` if `head` (the source text from the start of an item's
    /// inner-attribute region up to a pruned-extern macro span's `lo()`)
    /// consists solely of an optional shebang, whitespace, comments, zero or
    /// more complete `#![...]` inner attributes, and an unclosed `#![...`
    /// inner attribute containing the macro invocation.
    fn head_is_inner_attr_attachment(head: &str) -> bool {
        use rustc_lexer::{FrontmatterAllowed, TokenKind};

        let rest = if let Some(off) = rustc_lexer::strip_shebang(head) {
            &head[off..]
        } else {
            head
        };
        let mut tokens = rustc_lexer::tokenize(rest, FrontmatterAllowed::No).filter(|t| {
            !matches!(
                t.kind,
                TokenKind::Whitespace
                    | TokenKind::LineComment { .. }
                    | TokenKind::BlockComment { terminated: true, .. }
            )
        });
        while let Some(tok) = tokens.next() {
            if tok.kind != TokenKind::Pound {
                return false;
            }
            let Some(bang) = tokens.next() else {
                return false;
            };
            if bang.kind != TokenKind::Bang {
                return false;
            }
            let Some(open) = tokens.next() else {
                return false;
            };
            if open.kind != TokenKind::OpenBracket {
                return false;
            }
            let mut depth = 1usize;
            for inner in tokens.by_ref() {
                match inner.kind {
                    TokenKind::BlockComment { terminated: false, .. } => return false,
                    TokenKind::OpenBracket => depth += 1,
                    TokenKind::CloseBracket => {
                        depth -= 1;
                        if depth == 0 {
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if depth > 0 {
                return true;
            }
        }
        false
    }

    fn is_macro_invocation_ident(kind: rustc_lexer::TokenKind, text: &str) -> bool {
        use rustc_lexer::TokenKind;
        match kind {
            TokenKind::RawIdent => true,
            TokenKind::Ident => !matches!(
                text,
                "as" | "async"
                    | "await"
                    | "break"
                    | "const"
                    | "continue"
                    | "crate"
                    | "dyn"
                    | "else"
                    | "enum"
                    | "extern"
                    | "false"
                    | "fn"
                    | "for"
                    | "if"
                    | "impl"
                    | "in"
                    | "let"
                    | "loop"
                    | "match"
                    | "mod"
                    | "move"
                    | "mut"
                    | "pub"
                    | "ref"
                    | "return"
                    | "self"
                    | "Self"
                    | "static"
                    | "struct"
                    | "super"
                    | "trait"
                    | "true"
                    | "type"
                    | "unsafe"
                    | "use"
                    | "where"
                    | "while"
            ),
            _ => false,
        }
    }

    /// Given `head` starting at a block's opening `{` (or an `impl`/`trait`/
    /// `extern` item header before its opening `{`), skip past the item body's
    /// opening `{` and check [`Self::head_is_inner_attr_attachment`].
    fn header_head_is_inner_attr_attachment(head: &str, expect_leading_brace: bool) -> bool {
        use rustc_lexer::{FrontmatterAllowed, TokenKind};

        let mut offset = 0usize;
        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut brace_depth = 0usize;
        let mut angle_depth = 0usize;
        let mut prev_kind: Option<TokenKind> = None;
        let mut prev_was_macro_ident = false;
        let mut after_macro_bang = false;
        for tok in rustc_lexer::tokenize(head, FrontmatterAllowed::No) {
            let next_offset = offset + tok.len as usize;
            match tok.kind {
                TokenKind::Whitespace
                | TokenKind::LineComment { .. }
                | TokenKind::BlockComment { terminated: true, .. } => {
                    offset = next_offset;
                    continue;
                }
                TokenKind::BlockComment { terminated: false, .. } => return false,
                TokenKind::OpenBrace if expect_leading_brace => {
                    return Self::head_is_inner_attr_attachment(&head[next_offset..]);
                }
                _ if expect_leading_brace => return false,
                TokenKind::OpenBrace
                    if paren_depth == 0
                        && bracket_depth == 0
                        && brace_depth == 0
                        && angle_depth == 0 =>
                {
                    if after_macro_bang {
                        // Curly-brace macro invocation in the item header
                        // (e.g. `impl id!{ S } { ... }` or
                        // `trait T where id!{ u8 }: Sized { ... }`): track its
                        // balanced `{ ... }` delimiters instead of mistaking
                        // it for the item body's opening brace.
                        brace_depth += 1;
                    } else {
                        return Self::head_is_inner_attr_attachment(&head[next_offset..]);
                    }
                }
                TokenKind::OpenBrace => brace_depth += 1,
                TokenKind::CloseBrace => brace_depth = brace_depth.saturating_sub(1),
                TokenKind::OpenParen => paren_depth += 1,
                TokenKind::CloseParen => paren_depth = paren_depth.saturating_sub(1),
                TokenKind::OpenBracket => bracket_depth += 1,
                TokenKind::CloseBracket => bracket_depth = bracket_depth.saturating_sub(1),
                TokenKind::Lt
                    if paren_depth == 0 && bracket_depth == 0 && brace_depth == 0 =>
                {
                    angle_depth += 1;
                }
                TokenKind::Gt
                    if paren_depth == 0
                        && bracket_depth == 0
                        && brace_depth == 0
                        && !matches!(prev_kind, Some(TokenKind::Minus | TokenKind::Eq)) =>
                {
                    angle_depth = angle_depth.saturating_sub(1);
                }
                TokenKind::Semi
                    if paren_depth == 0
                        && bracket_depth == 0
                        && brace_depth == 0
                        && angle_depth == 0 =>
                {
                    return false;
                }
                _ => {}
            }
            if tok.kind == TokenKind::Bang {
                after_macro_bang = prev_was_macro_ident;
                prev_was_macro_ident = false;
            } else {
                after_macro_bang = false;
                prev_was_macro_ident =
                    Self::is_macro_invocation_ident(tok.kind, &head[offset..next_offset]);
            }
            prev_kind = Some(tok.kind);
            offset = next_offset;
        }
        false
    }

    // RUSTC-WORKAROUND(#793): hir::Attribute::span panics on spanless attrs.
    /// Safely audit spans of all HIR attributes on `hir_id` without invoking
    /// `hir::Attribute::span`, which panics on spanless parsed attributes such
    /// as `AutomaticallyDerived` (emitted by `#[derive(...)]`), `Cold`, or
    /// `LinkSection`. Whenever any pruned-extern macro invocation exists in
    /// the crate, also check whether a pruned-extern macro or derive
    /// invocation sits inside an outer or inner attribute attached directly to
    /// `hir_id` (covering both spanless parsed attributes and macro attributes
    /// such as `#[derive(...)]` stripped during expansion).
    fn check_hir_attrs(
        &self,
        tcx: TyCtxt<'_>,
        hir_id: hir::HirId,
        context: &str,
    ) -> extract::Result<()> {
        for attr in tcx.hir_attrs(hir_id) {
            match attr {
                hir::Attribute::Unparsed(u) => {
                    self.check_span(tcx, u.span, context)?;
                }
                hir::Attribute::Parsed(AttributeKind::DocComment { span, .. })
                | hir::Attribute::Parsed(AttributeKind::Deprecated { span, .. })
                | hir::Attribute::Parsed(AttributeKind::Inline(_, span))
                | hir::Attribute::Parsed(AttributeKind::ExportName { span, .. })
                | hir::Attribute::Parsed(AttributeKind::Link(_, span))
                | hir::Attribute::Parsed(AttributeKind::LinkName { span, .. })
                | hir::Attribute::Parsed(AttributeKind::LinkOrdinal { span, .. })
                | hir::Attribute::Parsed(AttributeKind::Linkage(_, span))
                | hir::Attribute::Parsed(AttributeKind::MustUse { span, .. })
                | hir::Attribute::Parsed(AttributeKind::Optimize(_, span))
                | hir::Attribute::Parsed(AttributeKind::Ignore { span, .. })
                | hir::Attribute::Parsed(AttributeKind::MacroExport { span, .. })
                | hir::Attribute::Parsed(AttributeKind::MacroUse { span, .. })
                | hir::Attribute::Parsed(AttributeKind::Naked(span))
                | hir::Attribute::Parsed(AttributeKind::MayDangle(span))
                | hir::Attribute::Parsed(AttributeKind::LoopMatch(span))
                | hir::Attribute::Parsed(AttributeKind::FfiPure(span)) => {
                    self.check_span(tcx, *span, context)?;
                }
                hir::Attribute::Parsed(AttributeKind::Feature(idents, span)) => {
                    self.check_span(tcx, *span, context)?;
                    for ident in idents {
                        self.check_span(tcx, ident.span, context)?;
                    }
                }
                hir::Attribute::Parsed(AttributeKind::Repr { reprs, first_span }) => {
                    self.check_span(tcx, *first_span, context)?;
                    for (_, span) in reprs {
                        self.check_span(tcx, *span, context)?;
                    }
                }
                hir::Attribute::Parsed(AttributeKind::TargetFeature {
                    features,
                    attr_span,
                    ..
                }) => {
                    self.check_span(tcx, *attr_span, context)?;
                    for (_, span) in features {
                        self.check_span(tcx, *span, context)?;
                    }
                }
                hir::Attribute::Parsed(AttributeKind::CfgTrace(cfgs)) => {
                    for (_, span) in cfgs {
                        self.check_span(tcx, *span, context)?;
                    }
                }
                hir::Attribute::Parsed(_) => {}
            }
        }
        if !self.pruned_expn_source_spans.is_empty() {
            let item_span = tcx.hir_span(hir_id).source_callsite();
            let sm = tcx.sess.source_map();
            if !item_span.is_dummy() {
                for (pruned_span, cnum, desc) in &self.pruned_expn_source_spans {
                    if pruned_span.hi() <= item_span.lo()
                        && let Ok(tail) = sm.span_to_snippet(pruned_span.between(item_span))
                        && Self::tail_is_outer_attr_attachment(&tail)
                    {
                        return Err(format!(
                            "{context}: outer attribute references pruned external crate `{}` \
                             ({desc})",
                            tcx.crate_name(*cnum),
                        ));
                    }
                }
            }
            enum InnerAttrRegion {
                Direct(Span),
                AfterLeadingBrace(Span),
                AfterHeaderBrace(Span),
            }
            let inner_region = match tcx.hir_node(hir_id) {
                hir::Node::Crate(m) => {
                    Some(InnerAttrRegion::Direct(m.spans.inner_span.source_callsite()))
                }
                hir::Node::Item(hir::Item { kind: hir::ItemKind::Mod(_, m), .. }) => {
                    Some(InnerAttrRegion::Direct(m.spans.inner_span.source_callsite()))
                }
                hir::Node::Item(hir::Item {
                    kind: hir::ItemKind::Fn { body, has_body: true, .. },
                    ..
                })
                | hir::Node::ImplItem(hir::ImplItem {
                    kind: hir::ImplItemKind::Fn(_, body),
                    ..
                })
                | hir::Node::TraitItem(hir::TraitItem {
                    kind: hir::TraitItemKind::Fn(_, hir::TraitFn::Provided(body)),
                    ..
                }) => Some(InnerAttrRegion::AfterLeadingBrace(
                    tcx.hir_body(*body).value.span.source_callsite(),
                )),
                hir::Node::Item(
                    item @ hir::Item {
                        kind:
                            hir::ItemKind::Impl(_)
                            | hir::ItemKind::Trait { .. }
                            | hir::ItemKind::ForeignMod { .. },
                        ..
                    },
                ) => {
                    let full_span = item.span.source_callsite();
                    (!full_span.is_dummy()).then_some(InnerAttrRegion::AfterHeaderBrace(full_span))
                }
                _ => None,
            };
            if let Some(region) = inner_region {
                let region_span = match region {
                    InnerAttrRegion::Direct(s)
                    | InnerAttrRegion::AfterLeadingBrace(s)
                    | InnerAttrRegion::AfterHeaderBrace(s) => s,
                };
                if !region_span.is_dummy() {
                    for (pruned_span, cnum, desc) in &self.pruned_expn_source_spans {
                        if region_span.lo() <= pruned_span.lo()
                            && pruned_span.hi() <= region_span.hi()
                            && let Ok(head) = sm.span_to_snippet(
                                region_span.shrink_to_lo().to(pruned_span.shrink_to_lo()),
                            )
                        {
                            let attached = match region {
                                InnerAttrRegion::Direct(_) => {
                                    Self::head_is_inner_attr_attachment(&head)
                                }
                                InnerAttrRegion::AfterLeadingBrace(_) => {
                                    Self::header_head_is_inner_attr_attachment(&head, true)
                                }
                                InnerAttrRegion::AfterHeaderBrace(_) => {
                                    Self::header_head_is_inner_attr_attachment(&head, false)
                                }
                            };
                            if attached {
                                return Err(format!(
                                    "{context}: inner attribute references pruned external crate \
                                     `{}` ({desc})",
                                    tcx.crate_name(*cnum),
                                ));
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Audit an `impl`, `trait`, or `trait alias` header (generics, `where`
    /// clauses, `of_trait` + supertraits, `self_ty`, attributes, and
    /// elaborated predicates) without walking unrelated sibling methods/items.
    pub(super) fn check_impl_or_trait_header<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        header_def: LocalDefId,
        in_const_eval: bool,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active()
            || !matches!(
                tcx.def_kind(header_def),
                DefKind::Impl { .. } | DefKind::Trait | DefKind::TraitAlias
            )
            || !state.visited_headers.insert(header_def.local_def_index.as_u32())
        {
            return Ok(());
        }
        self.check_def_id(tcx, header_def.to_def_id(), "enclosing impl/trait header")?;
        self.check_enclosing_ancestors(
            tcx,
            header_def,
            in_const_eval,
            state,
            reached_const_roots,
        )?;
        // Use `check_span_expns_only` on the whole `impl`/`trait` span so
        // unselected sibling methods inside the same block do not trigger
        // source-range containment false positives.
        self.check_span_expns_only(
            tcx,
            tcx.def_span(header_def),
            "enclosing impl/trait header span",
        )?;
        if let Some(hir_id) = opt_local_hir_id(tcx, header_def) {
            self.check_hir_attrs(tcx, hir_id, "enclosing impl/trait attribute")?;
        }
        self.check_clauses_of(
            tcx,
            header_def,
            "enclosing impl/trait predicate",
            state,
            reached_const_roots,
        )?;
        match tcx.def_kind(header_def) {
            DefKind::Impl { of_trait } => {
                if of_trait {
                    let impl_header = tcx.impl_trait_header(header_def);
                    let trait_ref = impl_header.trait_ref.instantiate_identity().skip_norm_wip();
                    self.check_trait_def_and_supertraits(
                        tcx,
                        trait_ref.def_id,
                        "enclosing impl trait",
                        state,
                        reached_const_roots,
                    )?;
                    self.check_generic_args_with(
                        tcx,
                        trait_ref.args,
                        "enclosing impl trait arguments",
                        state,
                        reached_const_roots,
                    )?;
                    if matches!(impl_header.polarity, ty::ImplPolarity::Positive) {
                        for assoc in tcx.associated_items(header_def).in_definition_order() {
                            if tcx.def_kind(assoc.def_id) == DefKind::AssocTy
                                && let Some(local_assoc) = assoc.def_id.as_local()
                            {
                                self.check_hir_tree(
                                    tcx,
                                    local_assoc,
                                    in_const_eval,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                        }
                        let erased_trait_ref = erase_bound_regions(tcx, trait_ref);
                        if is_concrete_generic_args(erased_trait_ref.args) {
                            self.audit_trait_assoc_tys_and_item_bounds(
                                tcx,
                                erased_trait_ref,
                                false,
                                0,
                                "enclosing impl associated type",
                                state,
                                reached_const_roots,
                            )?;
                            if tcx.def_kind(erased_trait_ref.def_id) == DefKind::Trait {
                                self.check_instantiated_predicates(
                                    tcx,
                                    erased_trait_ref.def_id,
                                    erased_trait_ref.args,
                                    "enclosing impl trait predicate",
                                    state,
                                    reached_const_roots,
                                )?;
                                for super_ref in rustc_trait_selection::traits::supertraits(
                                    tcx,
                                    ty::Binder::dummy(erased_trait_ref),
                                ) {
                                    let super_tr =
                                        tcx.instantiate_bound_regions_with_erased(super_ref);
                                    if (super_tr.def_id, super_tr.args)
                                        != (erased_trait_ref.def_id, erased_trait_ref.args)
                                    {
                                        self.check_concrete_trait_impl_chain(
                                            tcx,
                                            super_tr,
                                            "enclosing impl supertrait obligation",
                                            state,
                                            reached_const_roots,
                                        )?;
                                    }
                                }
                            }
                        } else if tcx.def_kind(trait_ref.def_id) == DefKind::Trait {
                            let impl_env = TypingEnv::non_body_analysis(tcx, header_def);
                            self.audit_poly_impl_assoc_tys_and_item_bounds(
                                tcx,
                                header_def,
                                impl_env,
                                erased_trait_ref,
                                in_const_eval,
                                "enclosing polymorphic impl",
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                    let impl_env = TypingEnv::non_body_analysis(tcx, header_def);
                    for arg_ty in trait_ref.args.types() {
                        self.check_poly_ty_obligations_under_env(
                            tcx,
                            header_def,
                            impl_env,
                            arg_ty,
                            in_const_eval,
                            "enclosing impl trait argument obligation",
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
                let self_ty = tcx.type_of(header_def).instantiate_identity().skip_norm_wip();
                self.check_ty_mentions_with(
                    tcx,
                    self_ty,
                    "enclosing impl self type",
                    state,
                    reached_const_roots,
                )?;
                self.check_poly_ty_obligations_under_env(
                    tcx,
                    header_def,
                    TypingEnv::non_body_analysis(tcx, header_def),
                    self_ty,
                    in_const_eval,
                    "enclosing impl self type obligation",
                    state,
                    reached_const_roots,
                )?;
            }
            DefKind::Trait => {
                self.check_trait_def_and_supertraits(
                    tcx,
                    header_def.to_def_id(),
                    "enclosing trait supertrait",
                    state,
                    reached_const_roots,
                )?;
            }
            _ => {}
        }
        if let Some(hid) = opt_local_hir_id(tcx, header_def)
            && let hir::Node::Item(parent_item) = tcx.hir_node(hid)
        {
            // `intravisit::Visitor::visit_item` walks `generics`, `of_trait`,
            // `self_ty`, and supertrait bounds while leaving sibling
            // `visit_nested_impl_item` / `visit_nested_trait_item` as no-ops.
            self.walk_hir_node(tcx, header_def, in_const_eval, false, state, reached_const_roots)?;
            let _ = parent_item;
        }
        Ok(())
    }

    fn check_enclosing_impl_or_trait_header<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        child: LocalDefId,
        in_const_eval: bool,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        let Some(parent) = tcx.opt_local_parent(child) else {
            return Ok(());
        };
        self.check_impl_or_trait_header(tcx, parent, in_const_eval, state, reached_const_roots)
    }

    fn check_enclosing_ancestors<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def: LocalDefId,
        in_const_eval: bool,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        let mut cur = tcx.opt_local_parent(def);
        while let Some(anc) = cur {
            self.check_def_id(tcx, anc.to_def_id(), "enclosing ancestor")?;
            self.check_span_expns_only(tcx, tcx.def_span(anc), "enclosing ancestor span")?;
            if let Some(ident_span) = tcx.def_ident_span(anc) {
                self.check_span(tcx, ident_span, "enclosing ancestor identifier")?;
            }
            if let Some(hir_id) = opt_local_hir_id(tcx, anc) {
                self.check_hir_attrs(tcx, hir_id, "enclosing ancestor attribute")?;
            }
            match tcx.def_kind(anc) {
                DefKind::Impl { .. } | DefKind::Trait | DefKind::TraitAlias => {
                    self.check_impl_or_trait_header(
                        tcx,
                        anc,
                        in_const_eval,
                        state,
                        reached_const_roots,
                    )?;
                }
                DefKind::Fn | DefKind::AssocFn => {
                    self.check_fn_signature(
                        tcx,
                        anc,
                        "enclosing function",
                        state,
                        reached_const_roots,
                    )?;
                }
                DefKind::Const { .. } | DefKind::AssocConst { .. } | DefKind::Static { .. } => {
                    self.check_clauses_of(
                        tcx,
                        anc,
                        "enclosing constant or static predicate",
                        state,
                        reached_const_roots,
                    )?;
                    let anc_ty = tcx.type_of(anc).instantiate_identity().skip_norm_wip();
                    self.check_ty_mentions_with(
                        tcx,
                        anc_ty,
                        "enclosing constant or static type",
                        state,
                        reached_const_roots,
                    )?;
                }
                _ => {}
            }
            cur = tcx.opt_local_parent(anc);
        }
        Ok(())
    }

    /// Signature-only isolation check for a local `Fn`/`AssocFn` (including
    /// `--assume-stub` items and one-hop helpers referenced inside an RPIT
    /// stub): audits the item's HIR signature, generics, `where` clauses,
    /// attributes, enclosing ancestors and impl/trait header, `tcx.fn_sig`,
    /// and elaborated predicates without walking the function body.
    fn check_fn_signature<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        target: LocalDefId,
        label: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        let idx = target.local_def_index.as_u32();
        if state.visited_const_eval.contains(&idx)
            || state.visited_non_const.contains(&idx)
            || !state.visited_fn_sigs.insert(idx)
        {
            return Ok(());
        }
        self.check_def_id(tcx, target.to_def_id(), label)?;
        self.check_enclosing_ancestors(tcx, target, false, state, reached_const_roots)?;
        self.check_span_expns_only(tcx, tcx.def_span(target), &format!("{label} span"))?;
        if let Some(ident_span) = tcx.def_ident_span(target) {
            self.check_span(tcx, ident_span, &format!("{label} identifier"))?;
        }
        if let Some(hir_id) = opt_local_hir_id(tcx, target) {
            self.check_hir_attrs(tcx, hir_id, &format!("{label} attribute"))?;
        }
        self.check_clauses_of(
            tcx,
            target,
            &format!("{label} predicate"),
            state,
            reached_const_roots,
        )?;
        self.check_trait_item_for_impl_assoc(
            tcx,
            target,
            false,
            &format!("{label} trait item"),
            state,
            reached_const_roots,
        )?;
        let fn_sig = tcx.instantiate_bound_regions_with_erased(
            tcx.fn_sig(target).instantiate_identity().skip_norm_wip(),
        );
        let sig_env = TypingEnv::non_body_analysis(tcx, target);
        for ty in fn_sig.inputs_and_output.iter() {
            self.check_ty_mentions_with(
                tcx,
                ty,
                &format!("{label} signature type"),
                state,
                reached_const_roots,
            )?;
            self.check_poly_ty_obligations_under_env(
                tcx,
                target,
                sig_env,
                ty,
                false,
                &format!("{label} signature obligation"),
                state,
                reached_const_roots,
            )?;
        }
        self.walk_hir_node(tcx, target, false, false, state, reached_const_roots)
    }

    /// Signature-only isolation check for `--assume-stub` items.
    pub(super) fn check_stub_signature<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        target: LocalDefId,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        self.check_fn_signature(tcx, target, "stubbed item", state, reached_const_roots)
    }

    fn check_trait_assoc_ty_item_bounds_and_default<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        trait_assoc_did: DefId,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active()
            || tcx.def_kind(trait_assoc_did) != DefKind::AssocTy
            || !state.visited_trait_assoc_item_bounds.insert(trait_assoc_did)
        {
            return Ok(());
        }
        self.check_def_id(tcx, trait_assoc_did, context)?;
        if let Some(local_trait_assoc) = trait_assoc_did.as_local() {
            self.check_hir_tree(tcx, local_trait_assoc, false, state, reached_const_roots)?;
        }
        let bounds: Vec<ty::Clause<'tcx>> = tcx
            .item_bounds(trait_assoc_did)
            .instantiate_identity()
            .skip_norm_wip()
            .iter()
            .collect();
        for clause in rustc_trait_selection::traits::elaborate(tcx, bounds) {
            let clause_kind = tcx.instantiate_bound_regions_with_erased(clause.kind());
            self.check_clause_kind_inner(
                tcx,
                clause_kind,
                0,
                context,
                state,
                reached_const_roots,
            )?;
        }
        if tcx.defaultness(trait_assoc_did).has_value() {
            let default_ty = tcx.type_of(trait_assoc_did).instantiate_identity().skip_norm_wip();
            self.check_ty_mentions_with(tcx, default_ty, context, state, reached_const_roots)?;
        }
        Ok(())
    }

    fn check_trait_item_for_impl_assoc<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        impl_item_def: LocalDefId,
        in_const_eval: bool,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        let Some(assoc) = tcx.opt_associated_item(impl_item_def.to_def_id()) else {
            return Ok(());
        };
        let Some(trait_item_did) = assoc.trait_item_def_id() else {
            return Ok(());
        };
        self.check_def_id(tcx, trait_item_did, context)?;
        match tcx.def_kind(trait_item_did) {
            DefKind::AssocFn => {
                if let Some(local_trait_item) = trait_item_did.as_local() {
                    self.check_fn_signature(
                        tcx,
                        local_trait_item,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
            }
            DefKind::AssocTy => {
                self.check_trait_assoc_ty_item_bounds_and_default(
                    tcx,
                    trait_item_did,
                    context,
                    state,
                    reached_const_roots,
                )?;
            }
            DefKind::AssocConst { .. } => {
                if let Some(local_trait_item) = trait_item_did.as_local()
                    && state.visited_trait_assoc_consts.insert(local_trait_item.local_def_index.as_u32())
                {
                    self.check_enclosing_ancestors(
                        tcx,
                        local_trait_item,
                        in_const_eval,
                        state,
                        reached_const_roots,
                    )?;
                    self.check_span_expns_only(tcx, tcx.def_span(local_trait_item), context)?;
                    if let Some(ident_span) = tcx.def_ident_span(local_trait_item) {
                        self.check_span(tcx, ident_span, context)?;
                    }
                    if let Some(hir_id) = opt_local_hir_id(tcx, local_trait_item) {
                        self.check_hir_attrs(tcx, hir_id, context)?;
                    }
                    self.check_clauses_of(
                        tcx,
                        local_trait_item,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    let item_ty =
                        tcx.type_of(local_trait_item).instantiate_identity().skip_norm_wip();
                    self.check_ty_mentions_with(
                        tcx,
                        item_ty,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                    self.walk_hir_node(
                        tcx,
                        local_trait_item,
                        in_const_eval,
                        false,
                        state,
                        reached_const_roots,
                    )?;
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn check_local_mod_header<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        local_mod: LocalDefId,
        const_eval: bool,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        self.check_def_id(tcx, local_mod.to_def_id(), context)?;
        self.check_enclosing_ancestors(tcx, local_mod, const_eval, state, reached_const_roots)?;
        self.check_span_expns_only(tcx, tcx.def_span(local_mod), context)?;
        if let Some(ident_span) = tcx.def_ident_span(local_mod) {
            self.check_span(tcx, ident_span, context)?;
        }
        if let Some(hid) = opt_local_hir_id(tcx, local_mod) {
            self.check_hir_attrs(tcx, hid, context)?;
        }
        Ok(())
    }

    pub(super) fn check_traversed_path_def<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        did: DefId,
        const_eval: bool,
        context: &str,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        self.check_def_id(tcx, did, context)?;
        if let Some(local) = did.as_local() {
            if matches!(tcx.def_kind(did), DefKind::Mod) {
                self.check_local_mod_header(
                    tcx,
                    local,
                    const_eval,
                    context,
                    state,
                    reached_const_roots,
                )?;
            } else {
                self.check_hir_tree(tcx, local, const_eval, state, reached_const_roots)?;
            }
        }
        Ok(())
    }

    pub(super) fn check_hir_tree<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def: LocalDefId,
        in_const_eval: bool,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        let const_eval = in_const_eval || is_const_or_static_def(tcx, def);
        if is_const_or_static_def(tcx, def) {
            reached_const_roots.insert(def);
        }
        let idx = def.local_def_index.as_u32();
        if const_eval {
            if !state.visited_const_eval.insert(idx) {
                return Ok(());
            }
        } else if state.visited_const_eval.contains(&idx) || !state.visited_non_const.insert(idx) {
            return Ok(());
        }
        let def_kind = tcx.def_kind(def);
        if matches!(def_kind, DefKind::Mod) {
            self.check_local_mod_header(
                tcx,
                def,
                const_eval,
                "selected module",
                state,
                reached_const_roots,
            )?;
        } else {
            self.check_def_id(tcx, def.to_def_id(), "selected definition")?;
            self.check_enclosing_ancestors(tcx, def, const_eval, state, reached_const_roots)?;
            if matches!(def_kind, DefKind::Impl { .. } | DefKind::Trait) {
                self.check_span_expns_only(tcx, tcx.def_span(def), "selected definition span")?;
            } else {
                self.check_span(tcx, tcx.def_span(def), "selected definition span")?;
            }
            if let Some(hir_id) = opt_local_hir_id(tcx, def) {
                self.check_hir_attrs(tcx, hir_id, "selected definition attribute")?;
            }
        }
        if matches!(
            def_kind,
            DefKind::Fn
                | DefKind::AssocFn
                | DefKind::Struct
                | DefKind::Enum
                | DefKind::Union
                | DefKind::TyAlias
                | DefKind::AssocTy
                | DefKind::Trait
                | DefKind::TraitAlias
                | DefKind::Impl { .. }
                | DefKind::Const { .. }
                | DefKind::AssocConst { .. }
        ) {
            self.check_clauses_of(
                tcx,
                def,
                "selected definition predicate",
                state,
                reached_const_roots,
            )?;
        }
        if matches!(
            def_kind,
            DefKind::AssocFn | DefKind::AssocTy | DefKind::AssocConst { .. }
        ) {
            self.check_trait_item_for_impl_assoc(
                tcx,
                def,
                const_eval,
                "trait item for selected impl associated item",
                state,
                reached_const_roots,
            )?;
        }
        match def_kind {
            DefKind::Fn | DefKind::AssocFn => {
                let fn_sig = tcx.instantiate_bound_regions_with_erased(
                    tcx.fn_sig(def).instantiate_identity().skip_norm_wip(),
                );
                let sig_env = TypingEnv::non_body_analysis(tcx, def);
                for ty in fn_sig.inputs_and_output.iter() {
                    self.check_ty_mentions_with(
                        tcx,
                        ty,
                        "selected function signature type",
                        state,
                        reached_const_roots,
                    )?;
                    self.check_poly_ty_obligations_under_env(
                        tcx,
                        def,
                        sig_env,
                        ty,
                        const_eval,
                        "selected function signature obligation",
                        state,
                        reached_const_roots,
                    )?;
                }
            }
            DefKind::Struct | DefKind::Enum | DefKind::Union => {
                let adt = tcx.adt_def(def.to_def_id());
                let def_env = TypingEnv::non_body_analysis(tcx, def);
                for field in adt.all_fields() {
                    let field_ty =
                        tcx.type_of(field.did).instantiate_identity().skip_norm_wip();
                    self.check_ty_mentions_with(
                        tcx,
                        field_ty,
                        "selected ADT field type",
                        state,
                        reached_const_roots,
                    )?;
                    self.check_poly_ty_obligations_under_env(
                        tcx,
                        def,
                        def_env,
                        field_ty,
                        const_eval,
                        "selected ADT field obligation",
                        state,
                        reached_const_roots,
                    )?;
                    if adt.is_union() {
                        self.check_union_field_wf_ty(
                            tcx,
                            Some(def),
                            def_env,
                            field_ty,
                            "selected union field Copy well-formedness",
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
            }
            DefKind::Const { .. }
            | DefKind::AssocConst { .. }
            | DefKind::Static { .. }
            | DefKind::TyAlias => {
                let item_ty = tcx.type_of(def).instantiate_identity().skip_norm_wip();
                self.check_ty_mentions_with(
                    tcx,
                    item_ty,
                    "selected item type",
                    state,
                    reached_const_roots,
                )?;
                if !matches!(def_kind, DefKind::TyAlias) {
                    self.check_poly_ty_obligations_under_env(
                        tcx,
                        def,
                        TypingEnv::non_body_analysis(tcx, def),
                        item_ty,
                        const_eval,
                        "selected item type obligation",
                        state,
                        reached_const_roots,
                    )?;
                }
            }
            DefKind::AssocTy => {
                let assoc = tcx.associated_item(def);
                if assoc.container == ty::AssocContainer::Trait {
                    self.check_trait_assoc_ty_item_bounds_and_default(
                        tcx,
                        def.to_def_id(),
                        "selected trait associated type",
                        state,
                        reached_const_roots,
                    )?;
                } else if assoc.container == ty::AssocContainer::InherentImpl
                    || tcx.defaultness(def).has_value()
                {
                    let item_ty = tcx.type_of(def).instantiate_identity().skip_norm_wip();
                    self.check_ty_mentions_with(
                        tcx,
                        item_ty,
                        "selected associated type",
                        state,
                        reached_const_roots,
                    )?;
                    self.check_poly_ty_obligations_under_env(
                        tcx,
                        def,
                        TypingEnv::non_body_analysis(tcx, def),
                        item_ty,
                        const_eval,
                        "selected associated type obligation",
                        state,
                        reached_const_roots,
                    )?;
                }
            }
            _ => {}
        }
        self.walk_hir_node(tcx, def, const_eval, true, state, reached_const_roots)
    }

    fn walk_hir_node<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def: LocalDefId,
        const_eval: bool,
        visit_body: bool,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        // Synthetic definitions with `hir::MaybeOwner::Phantom` (such as RPITIT
        // associated types and `SyntheticCoroutineBody`) have no HIR node;
        // `check_hir_tree` has already audited their `DefId`, enclosing
        // ancestors, predicates, and `type_of`.
        let Some(start_hir_id) = opt_local_hir_id(tcx, def) else {
            return self.check_enclosing_impl_or_trait_header(
                tcx,
                def,
                const_eval,
                state,
                reached_const_roots,
            );
        };
        let body = visit_body.then(|| tcx.hir_maybe_body_owned_by(def)).flatten();
        let typeck_root = tcx.typeck_root_def_id_local(def);
        let typeck = tcx.has_typeck_results(typeck_root).then(|| tcx.typeck(typeck_root));
        struct HirIsolationVisitor<'a, 'tcx> {
            check: &'a SelectedIsolationCheck,
            tcx: TyCtxt<'tcx>,
            owner_def: LocalDefId,
            const_eval: bool,
            typeck: Option<&'tcx ty::TypeckResults<'tcx>>,
            state: &'a mut IsolationVisitState<'tcx>,
            reached_const_roots: &'a mut HashSet<LocalDefId>,
            skip_path_id: Option<hir::HirId>,
            skip_segment_hir_id: Option<hir::HirId>,
            nested_glob_mods: Vec<LocalDefId>,
        }
        impl<'tcx> HirIsolationVisitor<'_, 'tcx> {
            fn wrap(res: extract::Result<()>) -> ControlFlow<String> {
                match res {
                    Ok(()) => ControlFlow::Continue(()),
                    Err(msg) => ControlFlow::Break(msg),
                }
            }

            fn typeck_for(&self, hir_id: hir::HirId) -> Option<&'tcx ty::TypeckResults<'tcx>> {
                self.typeck.filter(|t| t.hir_owner == hir_id.owner)
            }

            fn check_referenced_def(
                &mut self,
                did: DefId,
                hir_id: Option<hir::HirId>,
                qself_adt: Option<DefId>,
                context: &str,
            ) -> ControlFlow<String> {
                Self::wrap(self.check.check_def_id(self.tcx, did, context))?;
                let kind = self.tcx.def_kind(did);
                if matches!(kind, DefKind::Trait | DefKind::TraitAlias) {
                    Self::wrap(self.check.check_trait_def_and_supertraits(
                        self.tcx,
                        did,
                        context,
                        self.state,
                        self.reached_const_roots,
                    ))?;
                }
                let is_trait_assoc_const_or_fn = matches!(
                    kind,
                    DefKind::AssocConst { .. } | DefKind::AssocFn
                ) && self
                    .tcx
                    .opt_associated_item(did)
                    .is_some_and(|item| item.container == ty::AssocContainer::Trait);
                let is_ctfe_item = matches!(
                    kind,
                    DefKind::Const { .. } | DefKind::AssocConst { .. }
                ) || (self.const_eval && matches!(kind, DefKind::Fn | DefKind::AssocFn));
                let mut resolved_assoc_concretely = false;
                let mut enqueued_concrete_ctfe = false;
                if matches!(
                    kind,
                    DefKind::Const { .. }
                        | DefKind::AssocConst { .. }
                        | DefKind::Fn
                        | DefKind::AssocFn
                ) && let Some(hid) = hir_id
                    && let Some(typeck) = self.typeck_for(hid)
                    && let Some(args) = typeck.node_args_opt(hid)
                {
                    if is_concrete_generic_args(args) {
                        Self::wrap(self.check.check_assoc_item_concrete_trait_impl_chain(
                            self.tcx,
                            did,
                            args,
                            context,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                        Self::wrap(self.check.check_instantiated_predicates(
                            self.tcx,
                            did,
                            args,
                            context,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                        match ty::Instance::try_resolve(
                            self.tcx,
                            TypingEnv::post_analysis(self.tcx, self.owner_def),
                            did,
                            args,
                        ) {
                            Ok(Some(inst)) => {
                                resolved_assoc_concretely = true;
                                Self::wrap(self.check.check_def_id(
                                    self.tcx,
                                    inst.def_id(),
                                    context,
                                ))?;
                                Self::wrap(self.check.check_generic_args_with(
                                    self.tcx,
                                    inst.args,
                                    context,
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                                Self::wrap(self.check.check_instantiated_predicates(
                                    self.tcx,
                                    inst.def_id(),
                                    inst.args,
                                    context,
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                                if is_ctfe_item
                                    && inst.def_id().is_local()
                                    && ctfe::has_ctfe_mir(self.tcx, inst.def_id())
                                {
                                    if !is_concrete_generic_args(inst.args) {
                                        return ControlFlow::Break(format!(
                                            "{context}: resolved CTFE instance `{}` has \
                                             non-concrete generic arguments",
                                            self.tcx.def_path_str_with_args(
                                                inst.def_id(),
                                                inst.args,
                                            ),
                                        ));
                                    }
                                    self.state.reached_ctfe_instances.push(inst);
                                    enqueued_concrete_ctfe = true;
                                }
                                if inst.def_id() != did {
                                    self.check_referenced_def(
                                        inst.def_id(),
                                        None,
                                        None,
                                        context,
                                    )?;
                                }
                            }
                            Ok(None) | Err(_) => {
                                if is_ctfe_item {
                                    return ControlFlow::Break(format!(
                                        "{context}: failed to resolve concrete CTFE item `{}`",
                                        self.tcx.def_path_str_with_args(did, args),
                                    ));
                                }
                            }
                        }
                    } else {
                        Self::wrap(self.check.check_poly_assoc_item_under_env(
                            self.tcx,
                            self.owner_def,
                            TypingEnv::post_analysis(self.tcx, self.owner_def),
                            did,
                            args,
                            self.const_eval,
                            context,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                    }
                }
                if is_ctfe_item
                    && !enqueued_concrete_ctfe
                    && hir_id.is_some()
                    && let Some(local) = did.as_local()
                    && ctfe::has_ctfe_mir(self.tcx, did)
                {
                    let did_identity = ty::GenericArgs::identity_for_item(self.tcx, did);
                    let owner_identity =
                        ty::GenericArgs::identity_for_item(self.tcx, self.owner_def.to_def_id());
                    if !is_concrete_generic_args(did_identity)
                        && is_concrete_generic_args(owner_identity)
                    {
                        self.state
                            .uninstantiated_poly_ctfe_locals
                            .insert(local.local_def_index.as_u32(), local);
                        return ControlFlow::Break(format!(
                            "{context}: polymorphic CTFE item `{}` referenced in concrete item \
                             `{}` without concrete generic arguments",
                            self.tcx.def_path_str(did),
                            self.tcx.def_path_str(self.owner_def.to_def_id()),
                        ));
                    }
                }
                if self.const_eval && is_trait_assoc_const_or_fn && !resolved_assoc_concretely {
                    // Polymorphic trait `AssocConst`/`AssocFn` inside a
                    // constant or `const fn`: conservatively audit all
                    // crate-local impl items for this trait item and all
                    // crate-local trait impl blocks for its trait (catching
                    // empty impls inheriting default assoc consts/fns) so
                    // rustc query memoization cannot hide a pruned-extern impl.
                    let trait_did = self.tcx.trait_of_assoc(did);
                    for local_def in self.tcx.hir_crate_items(()).definitions() {
                        match self.tcx.def_kind(local_def) {
                            DefKind::AssocConst { .. } | DefKind::AssocFn
                                if self
                                    .tcx
                                    .associated_item(local_def.to_def_id())
                                    .trait_item_def_id()
                                    == Some(did) =>
                            {
                                Self::wrap(self.check.check_hir_tree(
                                    self.tcx,
                                    local_def,
                                    true,
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                            }
                            DefKind::Impl { of_trait: true }
                                if trait_did.is_some_and(|td| {
                                    self.tcx
                                        .impl_trait_header(local_def)
                                        .trait_ref
                                        .instantiate_identity()
                                        .skip_norm_wip()
                                        .def_id
                                        == td
                                }) =>
                            {
                                Self::wrap(self.check.check_impl_or_trait_header(
                                    self.tcx,
                                    local_def,
                                    true,
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                            }
                            _ => {}
                        }
                    }
                }
                if matches!(kind, DefKind::AssocTy) {
                    let mut resolved_precisely = false;
                    if let Some(hid) = hir_id
                        && let Some(typeck) = self.typeck_for(hid)
                    {
                        let concrete_args = typeck.node_args_opt(hid).or_else(|| {
                            typeck.node_type_opt(hid).and_then(|t| match *t.kind() {
                                ty::Alias(alias_ty) if alias_ty.kind.def_id() == did => {
                                    Some(alias_ty.args)
                                }
                                _ => None,
                            })
                        });
                        if let Some(args) = concrete_args {
                            resolved_precisely = match self.check.try_check_concrete_assoc_ty_impl(
                                self.tcx,
                                did,
                                args,
                                context,
                                self.state,
                                self.reached_const_roots,
                            ) {
                                Ok(done) => done,
                                Err(msg) => return ControlFlow::Break(msg),
                            };
                        }
                    }
                    if !resolved_precisely {
                        let trait_did = self.tcx.trait_of_assoc(did);
                        for local_def in self.tcx.hir_crate_items(()).definitions() {
                            match self.tcx.def_kind(local_def) {
                                DefKind::AssocTy
                                    if self
                                        .tcx
                                        .associated_item(local_def.to_def_id())
                                        .trait_item_def_id()
                                        == Some(did) =>
                                {
                                    if let Some(self_did) = qself_adt
                                        && let Some(impl_def) = self.tcx.opt_local_parent(local_def)
                                        && !impl_self_ty_may_match(self.tcx, impl_def, self_did)
                                    {
                                        continue;
                                    }
                                    Self::wrap(self.check.check_hir_tree(
                                        self.tcx,
                                        local_def,
                                        self.const_eval,
                                        self.state,
                                        self.reached_const_roots,
                                    ))?;
                                }
                                DefKind::Impl { of_trait: true }
                                    if trait_did.is_some_and(|td| {
                                        self.tcx
                                            .impl_trait_header(local_def)
                                            .trait_ref
                                            .instantiate_identity()
                                            .skip_norm_wip()
                                            .def_id
                                            == td
                                    }) =>
                                {
                                    if let Some(self_did) = qself_adt
                                        && !impl_self_ty_may_match(self.tcx, local_def, self_did)
                                    {
                                        continue;
                                    }
                                    Self::wrap(self.check.check_impl_or_trait_header(
                                        self.tcx,
                                        local_def,
                                        self.const_eval,
                                        self.state,
                                        self.reached_const_roots,
                                    ))?;
                                }
                                _ => {}
                            }
                        }
                    }
                }
                if let Some(local) = did.as_local() {
                    match self.tcx.def_kind(local) {
                        DefKind::Const { .. }
                        | DefKind::AssocConst { .. }
                        | DefKind::Static { .. }
                        | DefKind::AnonConst
                        | DefKind::InlineConst => {
                            Self::wrap(self.check.check_hir_tree(
                                self.tcx,
                                local,
                                true,
                                self.state,
                                self.reached_const_roots,
                            ))?;
                        }
                        DefKind::Fn | DefKind::AssocFn => {
                            if self.const_eval {
                                Self::wrap(self.check.check_hir_tree(
                                    self.tcx,
                                    local,
                                    true,
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                            } else {
                                Self::wrap(self.check.check_fn_signature(
                                    self.tcx,
                                    local,
                                    "referenced function",
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                            }
                        }
                        DefKind::TyAlias
                        | DefKind::AssocTy
                        | DefKind::Struct
                        | DefKind::Enum
                        | DefKind::Union => {
                            Self::wrap(self.check.check_hir_tree(
                                self.tcx,
                                local,
                                false,
                                self.state,
                                self.reached_const_roots,
                            ))?;
                        }
                        DefKind::Mod => {
                            Self::wrap(self.check.check_local_mod_header(
                                self.tcx,
                                local,
                                self.const_eval,
                                context,
                                self.state,
                                self.reached_const_roots,
                            ))?;
                        }
                        DefKind::Variant | DefKind::Ctor(..) => {
                            if let Some(parent) = self.tcx.opt_local_parent(local) {
                                Self::wrap(self.check.check_hir_tree(
                                    self.tcx,
                                    parent,
                                    false,
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                            }
                        }
                        _ => {}
                    }
                }
                ControlFlow::Continue(())
            }
            fn check_mod_child_reexports(
                &mut self,
                mod_def: LocalDefId,
                seg_name: rustc_span::Symbol,
                target_reses: &[Res],
                context: &str,
            ) -> ControlFlow<String, bool> {
                if self.tcx.def_kind(mod_def) != DefKind::Mod {
                    return ControlFlow::Continue(false);
                }
                let mut matched = false;
                for child in self.tcx.module_children_local(mod_def) {
                    if child.ident.name != seg_name {
                        continue;
                    }
                    let matches_target = target_reses.iter().any(|&tr| match (child.res, tr) {
                        (Res::Def(_, child_did), Res::Def(_, td)) => {
                            child_did == td
                                || (matches!(self.tcx.def_kind(td), DefKind::Ctor(..))
                                    && self.tcx.opt_parent(td) == Some(child_did))
                        }
                        (Res::PrimTy(a), Res::PrimTy(b)) => a == b,
                        (Res::ToolMod, Res::ToolMod) => true,
                        (Res::NonMacroAttr(a), Res::NonMacroAttr(b)) => a == b,
                        _ => false,
                    });
                    if !matches_target {
                        continue;
                    }
                    matched = true;
                    for reexport in &child.reexport_chain {
                        if let Some(reexport_did) = reexport.id() {
                            Self::wrap(self.check.check_traversed_path_def(
                                self.tcx,
                                reexport_did,
                                self.const_eval,
                                context,
                                self.state,
                                self.reached_const_roots,
                            ))?;
                        }
                    }
                }
                ControlFlow::Continue(matched)
            }

            fn check_trait_import_reexports(
                &mut self,
                trait_did: DefId,
                context: &str,
            ) -> ControlFlow<String> {
                let mut mods_to_check = Vec::with_capacity(self.nested_glob_mods.len() + 1);
                mods_to_check
                    .push(self.tcx.parent_module_from_def_id(self.owner_def).to_local_def_id());
                for &glob_mod in &self.nested_glob_mods {
                    if !mods_to_check.contains(&glob_mod) {
                        mods_to_check.push(glob_mod);
                    }
                }
                for mod_def in mods_to_check {
                    if self.tcx.def_kind(mod_def) != DefKind::Mod {
                        continue;
                    }
                    for child in self.tcx.module_children_local(mod_def) {
                        if child.res.opt_def_id() != Some(trait_did) {
                            continue;
                        }
                        for reexport in &child.reexport_chain {
                            if let Some(reexport_did) = reexport.id() {
                                Self::wrap(self.check.check_traversed_path_def(
                                    self.tcx,
                                    reexport_did,
                                    self.const_eval,
                                    context,
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                            }
                        }
                    }
                }
                ControlFlow::Continue(())
            }

            fn collect_block_glob_mods(&mut self, block: &hir::Block<'_>) {
                for stmt in block.stmts {
                    if let hir::StmtKind::Item(item_id) = stmt.kind {
                        let stmt_def = item_id.owner_id.def_id;
                        if self.tcx.def_kind(stmt_def) == DefKind::Use
                            && let Some(hid) = opt_local_hir_id(self.tcx, stmt_def)
                            && let hir::Node::Item(item) = self.tcx.hir_node(hid)
                            && let hir::ItemKind::Use(use_path, hir::UseKind::Glob) = item.kind
                        {
                            for res in [
                                use_path.res.type_ns,
                                use_path.res.value_ns,
                                use_path.res.macro_ns,
                            ]
                            .into_iter()
                            .flatten()
                            {
                                if let Some(did) = res.opt_def_id()
                                    && let Some(local_mod) = did.as_local()
                                    && self.tcx.def_kind(local_mod) == DefKind::Mod
                                    && !self.nested_glob_mods.contains(&local_mod)
                                {
                                    self.nested_glob_mods.push(local_mod);
                                }
                            }
                        }
                    }
                }
            }

            fn check_path_reexports(
                &mut self,
                segments: &[hir::PathSegment<'_>],
                final_reses: &[Res],
                context: &str,
            ) -> ControlFlow<String> {
                fn is_reexportable_res(res: Res) -> bool {
                    matches!(
                        res,
                        Res::Def(..) | Res::PrimTy(..) | Res::ToolMod | Res::NonMacroAttr(..)
                    )
                }
                if segments.is_empty() {
                    return ControlFlow::Continue(());
                }
                let seg0 = &segments[0];
                let seg0_name = seg0.ident.name;
                if seg0_name != rustc_span::symbol::kw::PathRoot
                    && seg0_name != rustc_span::symbol::kw::Crate
                    && seg0_name != rustc_span::symbol::kw::SelfLower
                    && seg0_name != rustc_span::symbol::kw::Super
                {
                    let seg0_targets: Vec<Res> = if segments.len() == 1 {
                        if is_reexportable_res(seg0.res) {
                            vec![seg0.res]
                        } else {
                            final_reses.iter().copied().filter(|&r| is_reexportable_res(r)).collect()
                        }
                    } else {
                        is_reexportable_res(seg0.res).then_some(seg0.res).into_iter().collect()
                    };
                    if !seg0_targets.is_empty() {
                        let active_globs = self.nested_glob_mods.clone();
                        for glob_mod in active_globs {
                            let _ = match self.check_mod_child_reexports(
                                glob_mod,
                                seg0_name,
                                &seg0_targets,
                                context,
                            ) {
                                ControlFlow::Continue(m) => m,
                                ControlFlow::Break(err) => return ControlFlow::Break(err),
                            };
                        }
                        let mut cur_mod = Some(
                            self.tcx.parent_module_from_def_id(self.owner_def).to_local_def_id(),
                        );
                        while let Some(mod_def) = cur_mod {
                            let matched = match self.check_mod_child_reexports(
                                mod_def,
                                seg0_name,
                                &seg0_targets,
                                context,
                            ) {
                                ControlFlow::Continue(m) => m,
                                ControlFlow::Break(err) => return ControlFlow::Break(err),
                            };
                            if matched {
                                break;
                            }
                            let next = (mod_def != CRATE_DEF_ID).then(|| {
                                self.tcx.parent_module_from_def_id(mod_def).to_local_def_id()
                            });
                            if next == Some(mod_def) {
                                break;
                            }
                            cur_mod = next;
                        }
                    }
                }
                for idx in 1..segments.len() {
                    let prev_seg = &segments[idx - 1];
                    let Some(prev_did) = prev_seg.res.opt_def_id() else {
                        continue;
                    };
                    let Some(prev_local) = prev_did.as_local() else {
                        continue;
                    };
                    if self.tcx.def_kind(prev_local) != DefKind::Mod {
                        continue;
                    }
                    let seg = &segments[idx];
                    let targets: Vec<Res> = if idx + 1 == segments.len() {
                        if is_reexportable_res(seg.res) {
                            vec![seg.res]
                        } else {
                            final_reses.iter().copied().filter(|&r| is_reexportable_res(r)).collect()
                        }
                    } else {
                        is_reexportable_res(seg.res).then_some(seg.res).into_iter().collect()
                    };
                    if !targets.is_empty() {
                        let _ = match self.check_mod_child_reexports(
                            prev_local,
                            seg.ident.name,
                            &targets,
                            context,
                        ) {
                            ControlFlow::Continue(m) => m,
                            ControlFlow::Break(err) => return ControlFlow::Break(err),
                        };
                    }
                }
                ControlFlow::Continue(())
            }
        }
        impl<'v, 'tcx> intravisit::Visitor<'v> for HirIsolationVisitor<'_, 'tcx> {
            type Result = ControlFlow<String>;

            fn visit_id(&mut self, hir_id: hir::HirId) -> Self::Result {
                if let Some(typeck) = self.typeck_for(hir_id) {
                    let body_env = TypingEnv::post_analysis(self.tcx, self.owner_def);
                    if let Some(ty) = typeck.node_type_opt(hir_id) {
                        Self::wrap(self.check.check_ty_mentions_with(
                            self.tcx,
                            ty,
                            "selected HIR node type",
                            self.state,
                            self.reached_const_roots,
                        ))?;
                        Self::wrap(self.check.check_poly_ty_obligations_under_env(
                            self.tcx,
                            self.owner_def,
                            body_env,
                            ty,
                            self.const_eval,
                            "selected HIR node type obligation",
                            self.state,
                            self.reached_const_roots,
                        ))?;
                    }
                    if let Some(args) = typeck.node_args_opt(hir_id) {
                        Self::wrap(self.check.check_generic_args_with(
                            self.tcx,
                            args,
                            "selected HIR node generic arguments",
                            self.state,
                            self.reached_const_roots,
                        ))?;
                        for arg_ty in args.types() {
                            Self::wrap(self.check.check_poly_ty_obligations_under_env(
                                self.tcx,
                                self.owner_def,
                                body_env,
                                arg_ty,
                                self.const_eval,
                                "selected HIR node generic argument obligation",
                                self.state,
                                self.reached_const_roots,
                            ))?;
                        }
                    }
                    if let Some(user_ty) = typeck.user_provided_types().get(hir_id) {
                        match user_ty.value.kind {
                            ty::UserTypeKind::Ty(raw_ty) => {
                                let ty = erase_bound_regions(self.tcx, raw_ty);
                                Self::wrap(self.check.check_ty_mentions_with(
                                    self.tcx,
                                    ty,
                                    "selected HIR user-provided type",
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                            }
                            ty::UserTypeKind::TypeOf(did, user_args) => {
                                let args = erase_bound_regions(self.tcx, user_args.args);
                                Self::wrap(self.check.check_def_id(
                                    self.tcx,
                                    did,
                                    "selected HIR user-provided type_of",
                                ))?;
                                Self::wrap(self.check.check_generic_args_with(
                                    self.tcx,
                                    args,
                                    "selected HIR user-provided type_of args",
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                                Self::wrap(
                                    self.check.check_assoc_item_concrete_trait_impl_chain(
                                        self.tcx,
                                        did,
                                        args,
                                        "selected HIR user-provided trait impl",
                                        self.state,
                                        self.reached_const_roots,
                                    ),
                                )?;
                                Self::wrap(self.check.check_instantiated_predicates(
                                    self.tcx,
                                    did,
                                    args,
                                    "selected HIR user-provided predicates",
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                                if let Some(self_ty) = user_args.user_self_ty {
                                    Self::wrap(self.check.check_def_id(
                                        self.tcx,
                                        self_ty.impl_def_id,
                                        "selected HIR user-provided impl",
                                    ))?;
                                    if let Some(local_impl) = self_ty.impl_def_id.as_local() {
                                        Self::wrap(self.check.check_impl_or_trait_header(
                                            self.tcx,
                                            local_impl,
                                            self.const_eval,
                                            self.state,
                                            self.reached_const_roots,
                                        ))?;
                                    }
                                    let folded_self =
                                        erase_bound_regions(self.tcx, self_ty.self_ty);
                                    Self::wrap(self.check.check_ty_mentions_with(
                                        self.tcx,
                                        folded_self,
                                        "selected HIR user-provided self type",
                                        self.state,
                                        self.reached_const_roots,
                                    ))?;
                                }
                            }
                        }
                    }
                    if let Some(did) = typeck.type_dependent_def_id(hir_id) {
                        if let Some(trait_did) = self.tcx.trait_of_assoc(did) {
                            self.check_trait_import_reexports(
                                trait_did,
                                "selected HIR method-call trait import",
                            )?;
                        }
                        self.check_referenced_def(
                            did,
                            Some(hir_id),
                            None,
                            "selected HIR method or associated item",
                        )?;
                    }
                }
                ControlFlow::Continue(())
            }

            fn visit_path_segment(
                &mut self,
                path_segment: &'v hir::PathSegment<'v>,
            ) -> Self::Result {
                Self::wrap(self.check.check_span(
                    self.tcx,
                    path_segment.ident.span,
                    "selected HIR path segment",
                ))?;
                if self.skip_segment_hir_id != Some(path_segment.hir_id)
                    && let Some(did) = path_segment.res.opt_def_id()
                {
                    self.check_referenced_def(
                        did,
                        None,
                        None,
                        "selected HIR path segment",
                    )?;
                    if let Some(local) = did.as_local()
                        && matches!(self.tcx.def_kind(did), DefKind::Mod)
                    {
                        Self::wrap(self.check.check_local_mod_header(
                            self.tcx,
                            local,
                            self.const_eval,
                            "selected HIR path module segment",
                            self.state,
                            self.reached_const_roots,
                        ))?;
                    }
                }
                intravisit::walk_path_segment(self, path_segment)
            }

            fn visit_path(&mut self, path: &hir::Path<'v>, id: hir::HirId) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, path.span, "selected HIR path"))?;
                self.check_path_reexports(
                    path.segments,
                    &[path.res],
                    "selected HIR path re-export",
                )?;
                if self.skip_path_id != Some(id)
                    && let Some(did) = path.res.opt_def_id()
                {
                    self.check_referenced_def(did, Some(id), None, "selected HIR path resolution")?;
                }
                let prev_seg = self.skip_segment_hir_id;
                self.skip_segment_hir_id = path
                    .segments
                    .last()
                    .filter(|s| {
                        path.res.opt_def_id().is_some()
                            && s.res.opt_def_id() == path.res.opt_def_id()
                    })
                    .map(|s| s.hir_id);
                let res = intravisit::walk_path(self, path);
                self.skip_segment_hir_id = prev_seg;
                res
            }

            fn visit_qpath(
                &mut self,
                qpath: &'v hir::QPath<'v>,
                id: hir::HirId,
                span: Span,
            ) -> Self::Result {
                Self::wrap(self.check.check_span(
                    self.tcx,
                    span,
                    "selected HIR qualified path",
                ))?;
                let qself_adt = match qpath {
                    hir::QPath::Resolved(Some(qself), _) | hir::QPath::TypeRelative(qself, _) => {
                        hir_ty_simple_adt_def_id(self.tcx, qself)
                    }
                    hir::QPath::Resolved(None, _) => None,
                };
                let resolved_did =
                    self.typeck_for(id).and_then(|typeck| typeck.qpath_res(qpath, id).opt_def_id());
                if let Some(did) = resolved_did {
                    self.check_referenced_def(
                        did,
                        Some(id),
                        qself_adt,
                        "selected HIR qualified path resolution",
                    )?;
                } else if let hir::QPath::Resolved(_, path) = qpath
                    && let Some(did) = path.res.opt_def_id()
                {
                    self.check_referenced_def(
                        did,
                        Some(id),
                        qself_adt,
                        "selected HIR qualified path resolution",
                    )?;
                } else if let hir::QPath::TypeRelative(_, seg) = qpath {
                    for local_def in self.tcx.hir_crate_items(()).definitions() {
                        if self.tcx.def_kind(local_def) == DefKind::AssocTy
                            && self.tcx.item_name(local_def.to_def_id()) == seg.ident.name
                        {
                            if let Some(self_did) = qself_adt {
                                if self.tcx.associated_item(local_def.to_def_id()).container
                                    == ty::AssocContainer::Trait
                                {
                                    let trait_did = self.tcx.parent(local_def.to_def_id());
                                    let mut matched_impls = Vec::new();
                                    for cand in self.tcx.hir_crate_items(()).definitions() {
                                        if matches!(
                                            self.tcx.def_kind(cand),
                                            DefKind::Impl { of_trait: true }
                                        ) && self
                                            .tcx
                                            .impl_trait_header(cand)
                                            .trait_ref
                                            .instantiate_identity()
                                            .skip_norm_wip()
                                            .def_id
                                            == trait_did
                                            && impl_self_ty_may_match(self.tcx, cand, self_did)
                                        {
                                            matched_impls.push(cand);
                                        }
                                    }
                                    if matched_impls.is_empty() {
                                        continue;
                                    }
                                    Self::wrap(self.check.check_hir_tree(
                                        self.tcx,
                                        local_def,
                                        self.const_eval,
                                        self.state,
                                        self.reached_const_roots,
                                    ))?;
                                    for impl_def in matched_impls {
                                        Self::wrap(self.check.check_impl_or_trait_header(
                                            self.tcx,
                                            impl_def,
                                            self.const_eval,
                                            self.state,
                                            self.reached_const_roots,
                                        ))?;
                                    }
                                    continue;
                                }
                                if let Some(impl_def) = self.tcx.opt_local_parent(local_def)
                                    && !impl_self_ty_may_match(self.tcx, impl_def, self_did)
                                {
                                    continue;
                                }
                            }
                            Self::wrap(self.check.check_hir_tree(
                                self.tcx,
                                local_def,
                                self.const_eval,
                                self.state,
                                self.reached_const_roots,
                            ))?;
                        }
                    }
                }
                // Walk `qself` and path segments via `walk_qpath` while
                // skipping the redundant outer `visit_path` resolution check
                // (which would drop `qself_adt` and trigger a crate-wide
                // `AssocTy` scan).
                let prev = self.skip_path_id.replace(id);
                let res = intravisit::walk_qpath(self, qpath, id);
                self.skip_path_id = prev;
                res
            }

            fn visit_expr(&mut self, ex: &'v hir::Expr<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, ex.span, "selected HIR expression"))?;
                Self::wrap(self.check.check_hir_attrs(
                    self.tcx,
                    ex.hir_id,
                    "selected HIR expression attribute",
                ))?;
                match ex.kind {
                    hir::ExprKind::Closure(c) => {
                        Self::wrap(self.check.check_hir_tree(
                            self.tcx,
                            c.def_id,
                            self.const_eval,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                    }
                    hir::ExprKind::ConstBlock(cb) => {
                        Self::wrap(self.check.check_hir_tree(
                            self.tcx,
                            cb.def_id,
                            true,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                    }
                    _ => {}
                }
                intravisit::walk_expr(self, ex)
            }

            fn visit_anon_const(&mut self, c: &'v hir::AnonConst) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, c.span, "selected HIR anon const"))?;
                Self::wrap(self.check.check_hir_tree(
                    self.tcx,
                    c.def_id,
                    true,
                    self.state,
                    self.reached_const_roots,
                ))?;
                intravisit::walk_anon_const(self, c)
            }

            fn visit_inline_const(&mut self, c: &'v hir::ConstBlock) -> Self::Result {
                Self::wrap(self.check.check_hir_tree(
                    self.tcx,
                    c.def_id,
                    true,
                    self.state,
                    self.reached_const_roots,
                ))?;
                intravisit::walk_inline_const(self, c)
            }

            fn visit_pat(&mut self, p: &'v hir::Pat<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, p.span, "selected HIR pattern"))?;
                intravisit::walk_pat(self, p)
            }

            fn visit_ty(&mut self, t: &'v hir::Ty<'v, hir::AmbigArg>) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, t.span, "selected HIR type"))?;
                intravisit::walk_ty(self, t)
            }

            fn visit_block(&mut self, b: &'v hir::Block<'v>) -> Self::Result {
                let prev_len = self.nested_glob_mods.len();
                self.collect_block_glob_mods(b);
                let res = intravisit::walk_block(self, b);
                self.nested_glob_mods.truncate(prev_len);
                res
            }

            fn visit_stmt(&mut self, s: &'v hir::Stmt<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, s.span, "selected HIR statement"))?;
                Self::wrap(self.check.check_hir_attrs(
                    self.tcx,
                    s.hir_id,
                    "selected HIR statement attribute",
                ))?;
                intravisit::walk_stmt(self, s)
            }

            fn visit_arm(&mut self, arm: &'v hir::Arm<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, arm.span, "selected HIR match arm"))?;
                Self::wrap(self.check.check_hir_attrs(
                    self.tcx,
                    arm.hir_id,
                    "selected HIR match arm attribute",
                ))?;
                intravisit::walk_arm(self, arm)
            }

            fn visit_param(&mut self, param: &'v hir::Param<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, param.span, "selected HIR parameter"))?;
                Self::wrap(self.check.check_hir_attrs(
                    self.tcx,
                    param.hir_id,
                    "selected HIR parameter attribute",
                ))?;
                intravisit::walk_param(self, param)
            }

            fn visit_generic_param(&mut self, param: &'v hir::GenericParam<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(
                    self.tcx,
                    param.span,
                    "selected HIR generic parameter",
                ))?;
                Self::wrap(self.check.check_hir_attrs(
                    self.tcx,
                    param.hir_id,
                    "selected HIR generic parameter attribute",
                ))?;
                intravisit::walk_generic_param(self, param)
            }

            fn visit_field_def(&mut self, field: &'v hir::FieldDef<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(
                    self.tcx,
                    field.span,
                    "selected HIR struct field",
                ))?;
                Self::wrap(self.check.check_hir_attrs(
                    self.tcx,
                    field.hir_id,
                    "selected HIR struct field attribute",
                ))?;
                intravisit::walk_field_def(self, field)
            }

            fn visit_variant(&mut self, variant: &'v hir::Variant<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(
                    self.tcx,
                    variant.span,
                    "selected HIR enum variant",
                ))?;
                Self::wrap(self.check.check_hir_attrs(
                    self.tcx,
                    variant.hir_id,
                    "selected HIR enum variant attribute",
                ))?;
                intravisit::walk_variant(self, variant)
            }

            fn visit_nested_item(&mut self, id: hir::ItemId) -> Self::Result {
                let nested_def = id.owner_id.def_id;
                let kind = self.tcx.def_kind(nested_def);
                Self::wrap(self.check.check_def_id(
                    self.tcx,
                    nested_def.to_def_id(),
                    "nested item inside selected body",
                ))?;
                Self::wrap(self.check.check_span(
                    self.tcx,
                    self.tcx.def_span(nested_def),
                    "nested item span inside selected body",
                ))?;
                if let Some(hir_id) = opt_local_hir_id(self.tcx, nested_def) {
                    Self::wrap(self.check.check_hir_attrs(
                        self.tcx,
                        hir_id,
                        "nested item attribute inside selected body",
                    ))?;
                }
                match kind {
                    DefKind::ExternCrate => {
                        if let Some(hid) = opt_local_hir_id(self.tcx, nested_def)
                            && let hir::Node::Item(item) = self.tcx.hir_node(hid)
                            && let hir::ItemKind::ExternCrate(orig_name, ident) = item.kind
                        {
                            let target = orig_name.unwrap_or(ident.name);
                            let target_str = target.as_str();
                            if self.check.declared_extern_names.contains(target_str)
                                || self
                                    .check
                                    .pruned_cnums
                                    .iter()
                                    .any(|&cnum| self.tcx.crate_name(cnum) == target)
                            {
                                return ControlFlow::Break(format!(
                                    "nested `extern crate` inside selected body references pruned \
                                     external crate `{target_str}`"
                                ));
                            }
                        }
                    }
                    DefKind::Use => {
                        if let Some(hid) = opt_local_hir_id(self.tcx, nested_def)
                            && let hir::Node::Item(item) = self.tcx.hir_node(hid)
                            && let hir::ItemKind::Use(use_path, use_kind) = item.kind
                        {
                            let use_final_reses: Vec<Res> = [
                                use_path.res.type_ns,
                                use_path.res.value_ns,
                                use_path.res.macro_ns,
                            ]
                            .into_iter()
                            .flatten()
                            .collect();
                            let use_final_dids: Vec<DefId> =
                                use_final_reses.iter().filter_map(|res| res.opt_def_id()).collect();
                            if matches!(use_kind, hir::UseKind::Glob) {
                                for &did in &use_final_dids {
                                    if let Some(local_mod) = did.as_local()
                                        && self.tcx.def_kind(local_mod) == DefKind::Mod
                                        && !self.nested_glob_mods.contains(&local_mod)
                                    {
                                        self.nested_glob_mods.push(local_mod);
                                    }
                                }
                            }
                            self.check_path_reexports(
                                use_path.segments,
                                &use_final_reses,
                                "nested `use` re-export inside selected body",
                            )?;
                            for seg in use_path.segments {
                                Self::wrap(self.check.check_span(
                                    self.tcx,
                                    seg.ident.span,
                                    "nested `use` segment inside selected body",
                                ))?;
                                if let Some(did) = seg.res.opt_def_id() {
                                    self.check_referenced_def(
                                        did,
                                        None,
                                        None,
                                        "nested `use` segment inside selected body",
                                    )?;
                                    if let Some(local) = did.as_local()
                                        && matches!(self.tcx.def_kind(did), DefKind::Mod)
                                    {
                                        Self::wrap(self.check.check_local_mod_header(
                                            self.tcx,
                                            local,
                                            self.const_eval,
                                            "nested `use` module segment",
                                            self.state,
                                            self.reached_const_roots,
                                        ))?;
                                    }
                                }
                            }
                            for did in use_final_dids {
                                self.check_referenced_def(
                                    did,
                                    None,
                                    None,
                                    "nested `use` inside selected body",
                                )?;
                            }
                        }
                    }
                    DefKind::Const { .. }
                    | DefKind::InlineConst
                    | DefKind::AnonConst
                    | DefKind::Static { .. } => {
                        Self::wrap(self.check.check_hir_tree(
                            self.tcx,
                            nested_def,
                            true,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                    }
                    DefKind::TyAlias
                    | DefKind::Struct
                    | DefKind::Enum
                    | DefKind::Union
                    | DefKind::ForeignMod
                    | DefKind::Mod => {
                        Self::wrap(self.check.check_hir_tree(
                            self.tcx,
                            nested_def,
                            self.const_eval,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                    }
                    DefKind::Trait | DefKind::TraitAlias | DefKind::Impl { .. } => {
                        Self::wrap(self.check.check_impl_or_trait_header(
                            self.tcx,
                            nested_def,
                            self.const_eval,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                        if matches!(kind, DefKind::Trait | DefKind::Impl { .. }) {
                            for assoc in
                                self.tcx.associated_items(nested_def.to_def_id()).in_definition_order()
                            {
                                if let Some(local_assoc) = assoc.def_id.as_local() {
                                    Self::wrap(self.check.check_hir_tree(
                                        self.tcx,
                                        local_assoc,
                                        self.const_eval,
                                        self.state,
                                        self.reached_const_roots,
                                    ))?;
                                }
                            }
                        }
                    }
                    DefKind::Fn => {
                        Self::wrap(self.check.check_hir_tree(
                            self.tcx,
                            nested_def,
                            self.const_eval,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                    }
                    _ => {}
                }
                ControlFlow::Continue(())
            }
        }
        match tcx.hir_node(start_hir_id) {
            hir::Node::ImplItem(_) | hir::Node::TraitItem(_) => {
                self.check_enclosing_impl_or_trait_header(
                    tcx,
                    def,
                    const_eval,
                    state,
                    reached_const_roots,
                )?;
            }
            _ => {}
        }
        let mut visitor = HirIsolationVisitor {
            check: self,
            tcx,
            owner_def: def,
            const_eval,
            typeck,
            state,
            reached_const_roots,
            skip_path_id: None,
            skip_segment_hir_id: None,
            nested_glob_mods: Vec::new(),
        };
        for (_, parent_node) in tcx.hir_parent_iter(start_hir_id) {
            if let hir::Node::Block(block) = parent_node {
                visitor.collect_block_glob_mods(block);
                for stmt in block.stmts {
                    if let hir::StmtKind::Item(item_id) = stmt.kind
                        && matches!(
                            tcx.def_kind(item_id.owner_id.def_id),
                            DefKind::Use | DefKind::ExternCrate
                        )
                        && let ControlFlow::Break(err) =
                            intravisit::Visitor::visit_nested_item(&mut visitor, item_id)
                    {
                        return Err(err);
                    }
                }
            }
        }
        match tcx.hir_node(start_hir_id) {
            hir::Node::Item(item) => {
                if let hir::ItemKind::ExternCrate(orig_name, ident) = item.kind {
                    let target = orig_name.unwrap_or(ident.name);
                    let target_str = target.as_str();
                    if self.declared_extern_names.contains(target_str)
                        || self.pruned_cnums.iter().any(|&cnum| tcx.crate_name(cnum) == target)
                    {
                        return Err(format!(
                            "selected `extern crate` references pruned external crate \
                             `{target_str}`"
                        ));
                    }
                }
                if let hir::ItemKind::Use(use_path, _) = item.kind {
                    let use_final_reses: Vec<Res> = [
                        use_path.res.type_ns,
                        use_path.res.value_ns,
                        use_path.res.macro_ns,
                    ]
                    .into_iter()
                    .flatten()
                    .collect();
                    let use_final_dids: Vec<DefId> =
                        use_final_reses.iter().filter_map(|res| res.opt_def_id()).collect();
                    if let ControlFlow::Break(err) = visitor.check_path_reexports(
                        use_path.segments,
                        &use_final_reses,
                        "selected `use` re-export",
                    ) {
                        return Err(err);
                    }
                    for did in use_final_dids {
                        if let ControlFlow::Break(err) =
                            visitor.check_referenced_def(did, None, None, "selected `use` target")
                        {
                            return Err(err);
                        }
                    }
                }
                if let ControlFlow::Break(err) = intravisit::Visitor::visit_item(&mut visitor, item)
                {
                    return Err(err);
                }
            }
            hir::Node::ImplItem(item) => {
                if let ControlFlow::Break(err) =
                    intravisit::Visitor::visit_impl_item(&mut visitor, item)
                {
                    return Err(err);
                }
            }
            hir::Node::TraitItem(item) => {
                if let ControlFlow::Break(err) =
                    intravisit::Visitor::visit_trait_item(&mut visitor, item)
                {
                    return Err(err);
                }
            }
            hir::Node::ForeignItem(item) => {
                if let ControlFlow::Break(err) =
                    intravisit::Visitor::visit_foreign_item(&mut visitor, item)
                {
                    return Err(err);
                }
            }
            _ => {}
        }
        if let Some(body) = body
            && let ControlFlow::Break(err) = intravisit::Visitor::visit_body(&mut visitor, body)
        {
            return Err(err);
        }
        Ok(())
    }

    pub(super) fn check_mentioned_items<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        def: LocalDefId,
        instance: Option<ty::Instance<'tcx>>,
        typing_env: TypingEnv<'tcx>,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        let opt_body = tcx.optimized_mir(def.to_def_id());
        let Some(mentioned) = opt_body.mentioned_items.as_deref() else {
            return Err("MIR mentioned_items unavailable for extern pruning check".into());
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
                    let conc_fn_ty = concrete(fn_ty)?;
                    self.check_ty_mentions_with(
                        tcx,
                        conc_fn_ty,
                        "MIR mentioned_items::Fn",
                        state,
                        reached_const_roots,
                    )?;
                    if let ty::FnDef(did, args) = *conc_fn_ty.kind() {
                        if !is_concrete_generic_args(args) {
                            return Err(format!(
                                "MIR mentioned_items::Fn: non-concrete FnDef `{}` cannot be \
                                 isolated under --extern pruning",
                                tcx.def_path_str_with_args(did, args),
                            ));
                        }
                        if !did.is_local() {
                            for arg_ty in args.types() {
                                self.check_drop_ty(
                                    tcx,
                                    arg_ty,
                                    "MIR mentioned_items::Fn drop arg",
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                            self.check_external_callable_traits(
                                tcx,
                                did,
                                args,
                                "MIR mentioned_items::Fn",
                                state,
                                reached_const_roots,
                            )?;
                        }
                        let inst = ty::Instance::try_resolve(tcx, typing_env, did, args)
                            .map_err(|_| {
                                format!(
                                    "MIR mentioned_items::Fn: failed to resolve `{}`",
                                    tcx.def_path_str_with_args(did, args),
                                )
                            })?
                            .ok_or_else(|| {
                                format!(
                                    "MIR mentioned_items::Fn: unresolved `{}`",
                                    tcx.def_path_str_with_args(did, args),
                                )
                            })?;
                        self.check_def_id(
                            tcx,
                            inst.def_id(),
                            "MIR mentioned_items::Fn resolved",
                        )?;
                        self.check_generic_args_with(
                            tcx,
                            inst.args,
                            "MIR mentioned_items::Fn args",
                            state,
                            reached_const_roots,
                        )?;
                        self.check_instantiated_predicates(
                            tcx,
                            inst.def_id(),
                            inst.args,
                            "MIR mentioned_items::Fn predicates",
                            state,
                            reached_const_roots,
                        )?;
                        if !is_concrete_generic_args(inst.args) {
                            return Err(format!(
                                "MIR mentioned_items::Fn: non-concrete resolved `{}` cannot be \
                                 isolated under --extern pruning",
                                tcx.def_path_str_with_args(inst.def_id(), inst.args),
                            ));
                        }
                        if should_enqueue_aux_instance(tcx, inst) {
                            state.reached_aux_instances.push(inst);
                        }
                        if !inst.def_id().is_local() {
                            for arg_ty in inst.args.types() {
                                self.check_drop_ty(
                                    tcx,
                                    arg_ty,
                                    "MIR mentioned_items::Fn resolved drop arg",
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                            self.check_external_callable_traits(
                                tcx,
                                inst.def_id(),
                                inst.args,
                                "MIR mentioned_items::Fn resolved",
                                state,
                                reached_const_roots,
                            )?;
                        }
                    }
                }
                mir::MentionedItem::Drop(drop_ty) => {
                    self.check_drop_ty(
                        tcx,
                        concrete(drop_ty)?,
                        "MIR mentioned_items::Drop",
                        state,
                        reached_const_roots,
                    )?;
                }
                mir::MentionedItem::UnsizeCast { source_ty, target_ty } => {
                    self.check_unsize_cast(
                        tcx,
                        concrete(source_ty)?,
                        concrete(target_ty)?,
                        "MIR mentioned_items::UnsizeCast",
                        state,
                        reached_const_roots,
                    )?;
                }
                mir::MentionedItem::Closure(closure_ty) => {
                    let conc_closure_ty = concrete(closure_ty)?;
                    self.check_ty_mentions_with(
                        tcx,
                        conc_closure_ty,
                        "MIR mentioned_items::Closure",
                        state,
                        reached_const_roots,
                    )?;
                    if let ty::Closure(did, args)
                        | ty::Coroutine(did, args)
                        | ty::CoroutineClosure(did, args) = *conc_closure_ty.kind()
                    {
                        if !is_concrete_generic_args(args) {
                            return Err(format!(
                                "MIR mentioned_items::Closure: non-concrete closure/coroutine \
                                 `{}` cannot be isolated under --extern pruning",
                                tcx.def_path_str(did),
                            ));
                        }
                        self.check_def_id(tcx, did, "MIR mentioned_items::Closure")?;
                        self.check_generic_args_with(
                            tcx,
                            args,
                            "MIR mentioned_items::Closure args",
                            state,
                            reached_const_roots,
                        )?;
                        self.check_instantiated_predicates(
                            tcx,
                            did,
                            args,
                            "MIR mentioned_items::Closure predicates",
                            state,
                            reached_const_roots,
                        )?;
                        if did.is_local() {
                            state
                                .reached_aux_instances
                                .push(ty::Instance::new_raw(did, args));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::SelectedIsolationCheck;

    #[test]
    fn outer_and_inner_attr_tokenizers_handle_raw_strings_chars_and_inner_attrs() {
        assert!(SelectedIsolationCheck::tail_is_outer_attr_attachment(
            ")]\n#[doc = r#\"a\"b\"#]\n"
        ));
        assert!(SelectedIsolationCheck::tail_is_outer_attr_attachment(
            ")]\n#[doc = br#\"a\"]b\"#]\n#[cfg_attr(false, foo(']'))]\n/// doc\n"
        ));
        assert!(!SelectedIsolationCheck::tail_is_outer_attr_attachment(
            "); }\n#[doc = r#\"a\"b\"#]\n"
        ));
        assert!(!SelectedIsolationCheck::tail_is_outer_attr_attachment(
            ")] fn unrelated() {} #[doc = \"clean\"]\n"
        ));

        assert!(SelectedIsolationCheck::head_is_inner_attr_attachment(
            "#![doc = r#\"a\"b\"#]\n#![doc(alias = "
        ));
        assert!(SelectedIsolationCheck::head_is_inner_attr_attachment(
            "#!/usr/bin/env rust\n//! doc\n#![cfg_attr(false, foo(']'))]\n#![doc(alias = "
        ));
        assert!(!SelectedIsolationCheck::head_is_inner_attr_attachment(
            "#![doc(alias = \"clean\")]\n#[doc(alias = "
        ));
        assert!(!SelectedIsolationCheck::head_is_inner_attr_attachment(
            "#![doc(alias = \"clean\")]\nfn unrelated() { let _ = "
        ));

        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "{ #![doc = r#\"a\"b\"#] #![unsafe(link_section = ",
            true,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl<const N: usize> Foo<{ 1 }> where [u8; { 2 }]: Copy { #![doc(alias = ",
            false,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl Foo where [u8; 1 << 2]: Sized { #![doc(alias = ",
            false,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "trait Tr where [u8; (1 < 2) as usize]: Sized { #![doc(alias = ",
            false,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl S<{ 1 << 2 }> { #![doc(alias = ",
            false,
        ));
        assert!(!SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl Foo { #![doc(alias = \"clean\")] fn unrelated() { #![doc(alias = ",
            false,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl id!{ S } { #![unsafe(link_section = ",
            false,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl id! { inner!{ S<u8> } } { #![unsafe(link_section = ",
            false,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "pub trait T where id!{ u8 }: Sized { #![unsafe(link_section = ",
            false,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl r#for!{ S } { #![unsafe(link_section = ",
            false,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl MyTrait for ! { #![unsafe(link_section = ",
            false,
        ));
        assert!(SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl MyTrait for fn() -> ! { #![unsafe(link_section = ",
            false,
        ));
        assert!(!SelectedIsolationCheck::header_head_is_inner_attr_attachment(
            "impl id!{ S } { fn unrelated() { let _ = ",
            false,
        ));
    }
}
