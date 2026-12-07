// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, HashSet};
use std::ops::ControlFlow;

use rustc_hir::def::DefKind;
use rustc_hir::intravisit;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::{DefId, LocalDefId};

use super::Result;

/// Whether the crate-local callable `def` is captured as its own definition,
/// without instantiation, as `body_inner` does for a body with no instance:
/// every generic parameter of `def` and its parents is a lifetime, and their
/// predicates are closed facts
/// ([`crate::mono::check_closed_definition_bounds`]). Lifetimes select no
/// runtime value or layout, so every instantiation of such a definition
/// captures to the same body, and a call to it is a
/// [`super::RawTerminator::LocalCall`] keyed by the definition
/// rather than an instance with its own (equal) identity.
pub(crate) fn is_uninstantiated_callable(tcx: TyCtxt<'_>, def: DefId) -> bool {
    let mut cur = Some(def);
    while let Some(did) = cur {
        let gens = tcx.generics_of(did);
        if gens
            .own_params
            .iter()
            .any(|param| !matches!(param.kind, ty::GenericParamDefKind::Lifetime))
        {
            return false;
        }
        cur = gens.parent;
    }
    crate::mono::check_closed_definition_bounds(tcx, def).is_ok()
}

/// The crate-local callee of a [`super::RawTerminator::LocalCall`] (a
/// definition without generics, captured as itself) or
/// [`super::RawTerminator::InstanceCall`] (a monomorphic instance of a generic
/// function).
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
pub(super) fn generic_call_instance<'tcx>(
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
pub(super) fn instance_slot<'tcx>(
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

pub(super) fn check_shadowed_def_id<'tcx>(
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

pub(super) struct ShadowedConstHirVisitor<'a, 'tcx> {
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

pub(super) fn find_shadowed_local_def_in_local_const_body<'tcx>(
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

pub(super) fn find_shadowed_local_def_in_arg_visited<'tcx>(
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

pub(super) fn find_shadowed_local_def_in_args_visited<'tcx>(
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

pub(super) fn find_shadowed_impl_header_component_visited<'tcx>(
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

pub(super) fn collect_param_appearance_order<'tcx>(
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
pub(super) fn collect_impl_header_param_order(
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

pub(super) fn alpha_args_for_def<'tcx>(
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
/// corresponding check for the enum keys that [`super::enum_id`] derives from
/// this identity.
pub(super) fn item_identity(tcx: TyCtxt<'_>, def: DefId) -> String {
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

pub(super) fn instance_identity<'tcx>(tcx: TyCtxt<'tcx>, instance: ty::Instance<'tcx>) -> String {
    format!("rust-path-v1::{}", instance_path(tcx, instance))
}
