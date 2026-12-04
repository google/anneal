// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeSet, HashMap, HashSet};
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
use rustc_middle::ty::{self, TyCtxt, TypeFoldable, TypeVisitableExt, TypingEnv, VtblEntry};
use rustc_span::def_id::{CrateNum, DefId, LocalDefId};
use rustc_span::hygiene::{ExpnData, ExpnId, ExpnKind, LocalExpnId};
use rustc_span::{DUMMY_SP, Span};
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
    visited_trait_refs: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_pred_insts: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_aliases: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_assoc_impls: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_adt_fields: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    visited_fmt_traits: HashSet<(DefId, ty::GenericArgsRef<'tcx>)>,
    active_adt_fields: Vec<DefId>,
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
    /// method, reified fn pointer, `Drop::drop`, or `core::fmt` impl method).
    Auxiliary,
}

fn is_core_fmt_formatting_trait(tcx: TyCtxt<'_>, trait_did: DefId) -> bool {
    matches!(
        extract::core_def_path(tcx, trait_did).as_deref(),
        Some(
            "core::fmt::Debug"
                | "core::fmt::Display"
                | "core::fmt::LowerHex"
                | "core::fmt::UpperHex"
                | "core::fmt::Pointer"
                | "core::fmt::Binary"
                | "core::fmt::Octal"
                | "core::fmt::LowerExp"
                | "core::fmt::UpperExp"
        )
    )
}

fn is_core_fmt_or_panicking_call(tcx: TyCtxt<'_>, def_id: DefId) -> bool {
    extract::core_def_path(tcx, def_id)
        .is_some_and(|p| p.starts_with("core::fmt::") || p.starts_with("core::panicking::"))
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

impl SelectedIsolationCheck {
    pub(super) fn new(
        tcx: TyCtxt<'_>,
        pruned_cnums: BTreeSet<CrateNum>,
        declared_extern_names: BTreeSet<String>,
        forbid_foreign_mod_refs: bool,
    ) -> Result<Self, Failure> {
        let mut tainted_expns: HashMap<ExpnId, (CrateNum, String)> = HashMap::new();
        let mut pruned_expn_source_spans: Vec<(Span, CrateNum, String)> = Vec::new();
        if !pruned_cnums.is_empty() {
            let sentinel = tcx.with_stable_hashing_context(|hcx| {
                LocalExpnId::fresh(
                    ExpnData::default(ExpnKind::Root, DUMMY_SP, tcx.sess.edition(), None, None),
                    hcx,
                )
            });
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
            for raw in 1..sentinel.as_u32() {
                let local_id = LocalExpnId::from_u32(raw);
                let expn_id = local_id.to_expn_id();
                if expn_id.expn_hash().is_root() {
                    return Err(Failure::unsupported(
                        "unfilled macro expansion slot in compiler hygiene table",
                    ));
                }
                if let Some((cnum, path)) =
                    find_pruned_in_expn(tcx, expn_id, &pruned_cnums, &mut memo, &mut visiting)
                {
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
                for raw in 1..sentinel.as_u32() {
                    let local_id = LocalExpnId::from_u32(raw);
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
        if let Some(trait_did) = tcx.trait_of_assoc(uv.def)
            && is_concrete_generic_args(uv.args)
        {
            let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, uv.args);
            self.check_concrete_trait_impl_chain(
                tcx,
                trait_ref,
                context,
                state,
                reached_const_roots,
            )?;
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
        let trait_ref = tcx.erase_and_anonymize_regions(trait_ref);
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
                }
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
        let args = tcx.erase_and_anonymize_regions(args);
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
        if !is_concrete_generic_args(args) {
            return Ok(false);
        }
        let erased_args = tcx.erase_and_anonymize_regions(args);
        if !state.visited_assoc_impls.insert((assoc_did, erased_args)) {
            return Ok(true);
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
            Ok(ImplSource::Param(..)) => Ok(false),
            Ok(_) => {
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
            Err(_) => Ok(false),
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
                    let erased_args = tcx.erase_and_anonymize_regions(args);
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
                if let Some(trait_did) = tcx.trait_of_assoc(did)
                    && is_concrete_generic_args(args)
                {
                    let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, args);
                    self.check_concrete_trait_impl_chain(
                        tcx,
                        trait_ref,
                        context,
                        state,
                        reached_const_roots,
                    )?;
                }
                self.check_instantiated_predicates(
                    tcx,
                    did,
                    args,
                    context,
                    state,
                    reached_const_roots,
                )?;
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
                        if let Some(trait_did) = tcx.trait_of_assoc(did) {
                            self.check_trait_def_and_supertraits(
                                tcx,
                                trait_did,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                            if is_concrete_generic_args(alias_ty.args) {
                                let resolved = self.try_check_concrete_assoc_ty_impl(
                                    tcx,
                                    did,
                                    alias_ty.args,
                                    context,
                                    state,
                                    reached_const_roots,
                                )?;
                                if !resolved {
                                    return Err(format!(
                                        "{context}: failed to resolve concrete associated type \
                                         `{}`",
                                        tcx.def_path_str_with_args(did, alias_ty.args)
                                    ));
                                }
                            }
                        }
                    }
                    DefKind::OpaqueTy => {
                        let erased_args = tcx.erase_and_anonymize_regions(alias_ty.args);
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
                        let erased_args = tcx.erase_and_anonymize_regions(alias_ty.args);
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
                for pred in preds.iter() {
                    match pred.skip_binder() {
                        ty::ExistentialPredicate::Trait(tr) => {
                            self.check_trait_def_and_supertraits(
                                tcx,
                                tr.def_id,
                                context,
                                state,
                                reached_const_roots,
                            )?;
                        }
                        ty::ExistentialPredicate::Projection(proj) => {
                            self.check_def_id(tcx, proj.def_id, context)?;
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
                            state.reached_aux_instances.push(instance);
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
            GlobalAlloc::Static(did) => self.check_def_id(tcx, did, context),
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
                if instance.def_id().is_local() {
                    state.reached_aux_instances.push(instance);
                }
                Ok(())
            }
            GlobalAlloc::VTable(vtable_ty, dyn_ty) => {
                self.check_ty_mentions_with(tcx, vtable_ty, context, state, reached_const_roots)?;
                self.check_drop_ty(tcx, vtable_ty, context, state, reached_const_roots)?;
                let concrete_vtable_ty = !vtable_ty.has_non_region_param()
                    && !vtable_ty.has_non_region_infer()
                    && !vtable_ty.has_escaping_bound_vars()
                    && !vtable_ty.references_error();
                for pred in dyn_ty.iter() {
                    match pred.skip_binder() {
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
                                let proj_pred = tcx.instantiate_bound_regions_with_erased(
                                    pred.rebind(proj).with_self_ty(tcx, vtable_ty),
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
                    let trait_ref = tcx.instantiate_bound_regions_with_erased(
                        principal.with_self_ty(tcx, vtable_ty),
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
        typing_env: TypingEnv<'tcx>,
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
            return Ok(());
        }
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
                        tcx.struct_lockstep_tails_for_codegen(src_tail, dst_tail, typing_env);
                    if (next_s, next_d) != (src_tail, dst_tail) {
                        pairs.push((
                            tcx.erase_and_anonymize_regions(next_s),
                            tcx.erase_and_anonymize_regions(next_d),
                        ));
                    } else {
                        for field in src_adt.all_fields() {
                            let fs = normalize_structural_field_ty(
                                tcx,
                                typing_env,
                                src_adt.did(),
                                src_args,
                                field,
                                context,
                            )?;
                            let fd = normalize_structural_field_ty(
                                tcx,
                                typing_env,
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
                        tcx.struct_lockstep_tails_for_codegen(src_tail, dst_tail, typing_env);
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
            match *cur_ty.kind() {
                ty::Adt(adt, args) => {
                    let has_dtor = if let Some(dtor) = adt.destructor(tcx) {
                        self.check_def_id(tcx, dtor.did, context)?;
                        if let Some(local) = dtor.did.as_local() {
                            self.check_hir_tree(tcx, local, false, state, reached_const_roots)?;
                        }
                        if is_concrete_generic_args(args)
                            && let Some(drop_trait) = tcx.lang_items().drop_trait()
                        {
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
                                && let Ok(Some(inst)) = ty::Instance::try_resolve(
                                    tcx,
                                    TypingEnv::fully_monomorphized(),
                                    drop_fn.def_id,
                                    tcx.mk_args(&[cur_ty.into()]),
                                )
                                && inst.def_id().is_local()
                            {
                                state.reached_aux_instances.push(inst);
                            }
                        }
                        true
                    } else {
                        false
                    };
                    // Audit generic type arguments for any container with a
                    // destructor (or `Box`) so raw-pointer/`PhantomData`
                    // containers (`Vec<T>`, `Rc<T>`, `Arc<T>`, `BTreeMap`) also
                    // audit element destructors.
                    if has_dtor || adt.is_box() {
                        for inner in args.types() {
                            worklist.push((tcx.erase_and_anonymize_regions(inner), next_depth));
                        }
                    }
                    if !adt.is_box() && !adt.is_manually_drop() {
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
            match *cur_ty.kind() {
                ty::Adt(adt, args) => {
                    if is_concrete_generic_args(args)
                        && tcx.type_is_copy_modulo_regions(typing_env, cur_ty)
                    {
                        let trait_ref = ty::TraitRef::new(tcx, copy_trait, [cur_ty]);
                        self.check_concrete_trait_impl_chain(
                            tcx,
                            trait_ref,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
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
                ty::Tuple(elems) => {
                    for elem in elems {
                        worklist.push((tcx.erase_and_anonymize_regions(elem), next_depth));
                    }
                }
                ty::Array(elem, _) => {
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

    fn check_mir_const<'tcx>(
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
                if is_concrete_generic_args(uv.args) {
                    if uv.promoted.is_none() && uv.def.is_local() && !uv.args.is_empty() {
                        state.reached_ctfe_instances.push(ty::Instance::new_raw(uv.def, uv.args));
                    }
                    if let Some(trait_did) = tcx.trait_of_assoc(uv.def) {
                        let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, uv.args);
                        self.check_concrete_trait_impl_chain(
                            tcx,
                            trait_ref,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                    if let Ok(Some(inst)) =
                        ty::Instance::try_resolve(tcx, typing_env, uv.def, uv.args)
                    {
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
                        if let Some(local) = inst.def_id().as_local() {
                            reached_const_roots.insert(local);
                            if uv.promoted.is_none()
                                && !inst.args.is_empty()
                                && is_concrete_generic_args(inst.args)
                            {
                                state.reached_ctfe_instances.push(inst);
                            }
                            self.check_hir_tree(tcx, local, true, state, reached_const_roots)?;
                        }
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

    /// Resolve a concrete `core::fmt::{Debug, Display, ...}` trait obligation
    /// (recursing through wrapper impls like `&T`, `Option<T>`, `[T; N]`, and
    /// tuples) and enqueue every local formatting method (`fmt`) into
    /// `state.reached_aux_instances` so erased panic-formatting subgraphs
    /// cannot hide pruned-extern or `ForeignMod` calls.
    #[allow(clippy::too_many_arguments)]
    fn collect_fmt_trait_impl_methods<'tcx>(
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
        let trait_ref = tcx.erase_and_anonymize_regions(trait_ref);
        if trait_ref.args.references_error() {
            return Ok(());
        }
        if trait_ref.args.has_non_region_infer() {
            return Err(format!(
                "{context}: unresolved inference variable in formatting obligation `{trait_ref}`"
            ));
        }
        if !is_concrete_generic_args(trait_ref.args) {
            return Ok(());
        }
        let typing_env = TypingEnv::fully_monomorphized();
        let trait_ref = tcx
            .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(trait_ref))
            .map_err(|_| {
                format!("{context}: failed to normalize formatting obligation `{trait_ref}`")
            })?;
        if !state.visited_fmt_traits.insert((trait_ref.def_id, trait_ref.args)) {
            return Ok(());
        }
        if depth >= 32 {
            return Err(format!(
                "{context}: formatting trait impl chain exceeded depth limit at `{trait_ref}`"
            ));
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
                        "{context}: failed to fulfill nested formatting obligations for \
                         `{trait_ref}`: {:?}",
                        errors[0],
                    ));
                }
                let data_args = infcx.resolve_vars_if_possible(data.args);
                if data_args.has_non_region_infer() {
                    return Err(format!(
                        "{context}: unresolved inference variable in formatting impl args for \
                         `{trait_ref}`"
                    ));
                }
                self.check_def_id(tcx, data.impl_def_id, context)?;
                if data.impl_def_id.is_local() {
                    let erased_data_args = tcx.erase_and_anonymize_regions(data_args);
                    for assoc in tcx.associated_items(data.impl_def_id).in_definition_order() {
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
                            } else if let Some(local_fn) = assoc.def_id.as_local() {
                                self.check_hir_tree(
                                    tcx,
                                    local_fn,
                                    false,
                                    state,
                                    reached_const_roots,
                                )?;
                            }
                        }
                    }
                }
                for nested in data.nested {
                    let pred = infcx.resolve_vars_if_possible(nested.predicate);
                    if let ty::PredicateKind::Clause(ty::ClauseKind::Trait(nested_tr)) =
                        tcx.instantiate_bound_regions_with_erased(pred.kind())
                        && is_core_fmt_formatting_trait(tcx, nested_tr.trait_ref.def_id)
                    {
                        self.collect_fmt_trait_impl_methods(
                            tcx,
                            nested_tr.trait_ref,
                            depth + 1,
                            context,
                            state,
                            reached_const_roots,
                        )?;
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
                        "{context}: failed to fulfill builtin formatting obligations for \
                         `{trait_ref}`: {:?}",
                        errors[0],
                    ));
                }
                for nested_obl in nested {
                    let pred = infcx.resolve_vars_if_possible(nested_obl.predicate);
                    if let ty::PredicateKind::Clause(ty::ClauseKind::Trait(nested_tr)) =
                        tcx.instantiate_bound_regions_with_erased(pred.kind())
                        && is_core_fmt_formatting_trait(tcx, nested_tr.trait_ref.def_id)
                    {
                        self.collect_fmt_trait_impl_methods(
                            tcx,
                            nested_tr.trait_ref,
                            depth + 1,
                            context,
                            state,
                            reached_const_roots,
                        )?;
                    }
                }
                Ok(())
            }
            Ok(Some(ImplSource::Param(..))) => Err(format!(
                "{context}: concrete formatting obligation `{trait_ref}` resolved via ParamEnv"
            )),
            Ok(None) | Err(_) => Err(format!(
                "{context}: failed to resolve concrete formatting obligation `{trait_ref}`"
            )),
        }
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
                            self.typing_env,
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
                            ty::FnDef(did, args) if is_concrete_generic_args(args) => {
                                if let Ok(Some(inst)) =
                                    ty::Instance::try_resolve(self.tcx, self.typing_env, did, args)
                                {
                                    let r = self.check.check_def_id(
                                        self.tcx,
                                        inst.def_id(),
                                        "selected MIR fn-ptr target",
                                    );
                                    self.record(r);
                                    if inst.def_id().is_local() {
                                        self.state.reached_aux_instances.push(inst);
                                    }
                                }
                            }
                            ty::Closure(did, args)
                                if did.is_local() && is_concrete_generic_args(args) =>
                            {
                                self.state
                                    .reached_aux_instances
                                    .push(ty::Instance::new_raw(did, args));
                            }
                            _ => {}
                        }
                    }
                    mir::Rvalue::Repeat(operand, _) => {
                        let elem_ty = operand.ty(self.body, self.tcx);
                        let res = self.check.check_copy_ty(
                            self.tcx,
                            elem_ty,
                            "selected MIR repeat",
                            self.state,
                            self.reached_const_roots,
                        );
                        self.record(res);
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
                                    Some("core::mem::drop" | "core::ptr::drop_in_place")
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
                                // External calls inside audited auxiliary
                                // bodies (e.g. `drop(v)`, `v.clear()`,
                                // `mem::replace(&mut v, ...)`) can run
                                // destructors without emitting a local
                                // `TerminatorKind::Drop`.
                                if self.mode == MirAuditMode::Auxiliary {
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
                                                "auxiliary MIR external call drop arg",
                                                self.state,
                                                self.reached_const_roots,
                                            );
                                            self.record(r);
                                        }
                                    }
                                }
                            }
                            if is_concrete_generic_args(callee_args) {
                                if is_core_fmt_or_panicking_call(self.tcx, callee_did) {
                                    let erased_args =
                                        self.tcx.erase_and_anonymize_regions(callee_args);
                                    let inst_preds: Vec<ty::Clause<'tcx>> = self
                                        .tcx
                                        .predicates_of(callee_did)
                                        .instantiate(self.tcx, erased_args)
                                        .predicates
                                        .into_iter()
                                        .map(|p| p.skip_norm_wip())
                                        .collect();
                                    for clause in rustc_trait_selection::traits::elaborate(
                                        self.tcx, inst_preds,
                                    ) {
                                        if let ty::ClauseKind::Trait(tr) = self
                                            .tcx
                                            .instantiate_bound_regions_with_erased(clause.kind())
                                            && is_core_fmt_formatting_trait(
                                                self.tcx,
                                                tr.trait_ref.def_id,
                                            )
                                        {
                                            let r = self.check.collect_fmt_trait_impl_methods(
                                                self.tcx,
                                                tr.trait_ref,
                                                0,
                                                "selected MIR panic-format call",
                                                self.state,
                                                self.reached_const_roots,
                                            );
                                            self.record(r);
                                        }
                                    }
                                }
                                let is_diverging = target.is_none();
                                if (is_diverging
                                    || matches!(
                                        self.mode,
                                        MirAuditMode::Ctfe | MirAuditMode::Auxiliary
                                    ))
                                    && let Ok(Some(inst)) = ty::Instance::try_resolve(
                                        self.tcx,
                                        self.typing_env,
                                        callee_did,
                                        callee_args,
                                    )
                                {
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
                                    if let Some(local) = inst.def_id().as_local() {
                                        if self.mode == MirAuditMode::Ctfe
                                            && ctfe::has_ctfe_mir(self.tcx, inst.def_id())
                                        {
                                            self.reached_const_roots.insert(local);
                                            if !inst.args.is_empty()
                                                && is_concrete_generic_args(inst.args)
                                            {
                                                self.state.reached_ctfe_instances.push(inst);
                                            }
                                        } else {
                                            self.state.reached_aux_instances.push(inst);
                                        }
                                    }
                                }
                            }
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
                        if let ty::FnDef(callee_did, callee_args) = *fn_ty.kind()
                            && !callee_did.is_local()
                            && matches!(
                                extract::core_def_path(self.tcx, callee_did).as_deref(),
                                Some("core::mem::drop" | "core::ptr::drop_in_place")
                            )
                        {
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
                        if let ty::FnDef(callee_did, callee_args) = *fn_ty.kind()
                            && is_concrete_generic_args(callee_args)
                            && let Ok(Some(inst)) = ty::Instance::try_resolve(
                                self.tcx,
                                self.typing_env,
                                callee_did,
                                callee_args,
                            )
                        {
                            let r = self.check.check_def_id(
                                self.tcx,
                                inst.def_id(),
                                "selected MIR tail call",
                            );
                            self.record(r);
                            if inst.def_id().is_local() {
                                self.state.reached_aux_instances.push(inst);
                            }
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
                                    let res = self.check.check_ty_mentions_with(
                                        self.tcx,
                                        value.const_.ty(),
                                        "selected MIR inline asm sym fn",
                                        self.state,
                                        self.reached_const_roots,
                                    );
                                    self.record(res);
                                }
                                mir::InlineAsmOperand::SymStatic { def_id } => {
                                    let res = self.check.check_def_id(
                                        self.tcx,
                                        *def_id,
                                        "selected MIR inline asm sym static",
                                    );
                                    self.record(res);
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
    fn tail_is_outer_attr_attachment(tail: &str) -> bool {
        let bytes = tail.as_bytes();
        let mut i = 0;
        let skip_ws_and_comments = |bytes: &[u8], i: &mut usize| -> bool {
            loop {
                while *i < bytes.len() && bytes[*i].is_ascii_whitespace() {
                    *i += 1;
                }
                if *i + 1 < bytes.len() && bytes[*i] == b'/' && bytes[*i + 1] == b'/' {
                    *i += 2;
                    while *i < bytes.len() && bytes[*i] != b'\n' {
                        *i += 1;
                    }
                    continue;
                }
                if *i + 1 < bytes.len() && bytes[*i] == b'/' && bytes[*i + 1] == b'*' {
                    *i += 2;
                    let mut depth = 1usize;
                    while *i + 1 < bytes.len() && depth > 0 {
                        if bytes[*i] == b'/' && bytes[*i + 1] == b'*' {
                            depth += 1;
                            *i += 2;
                        } else if bytes[*i] == b'*' && bytes[*i + 1] == b'/' {
                            depth -= 1;
                            *i += 2;
                        } else {
                            *i += 1;
                        }
                    }
                    if depth != 0 {
                        return false;
                    }
                    continue;
                }
                return true;
            }
        };
        let skip_quoted_string = |bytes: &[u8], i: &mut usize| -> bool {
            *i += 1;
            while *i < bytes.len() {
                if bytes[*i] == b'\\' {
                    *i += 2;
                } else if bytes[*i] == b'"' {
                    *i += 1;
                    return true;
                } else {
                    *i += 1;
                }
            }
            false
        };
        // Step 1: advance from inside the outer attribute containing the macro
        // invocation to its closing `]`, forbidding top-level `;` or `}` that
        // belong to a preceding item/statement instead.
        let mut nested_brackets = 0usize;
        let mut nested_braces = 0usize;
        let mut closed_attr = false;
        while i < bytes.len() {
            if !skip_ws_and_comments(bytes, &mut i) {
                return false;
            }
            if i >= bytes.len() {
                break;
            }
            match bytes[i] {
                b'"' => {
                    if !skip_quoted_string(bytes, &mut i) {
                        return false;
                    }
                }
                b'[' => {
                    nested_brackets += 1;
                    i += 1;
                }
                b']' => {
                    i += 1;
                    if nested_brackets == 0 && nested_braces == 0 {
                        closed_attr = true;
                        break;
                    }
                    nested_brackets = nested_brackets.saturating_sub(1);
                }
                b'{' => {
                    nested_braces += 1;
                    i += 1;
                }
                b'}' => {
                    if nested_braces == 0 {
                        return false;
                    }
                    nested_braces -= 1;
                    i += 1;
                }
                b';' if nested_brackets == 0 && nested_braces == 0 => return false,
                _ => i += 1,
            }
        }
        if !closed_attr {
            return false;
        }
        // Step 2: everything between that `]` and `item_span.lo()` must be
        // whitespace, comments, or additional balanced `#[...]` outer
        // attributes.
        loop {
            if !skip_ws_and_comments(bytes, &mut i) {
                return false;
            }
            if i == bytes.len() {
                return true;
            }
            if bytes[i] != b'#' {
                return false;
            }
            i += 1;
            if !skip_ws_and_comments(bytes, &mut i) || i >= bytes.len() || bytes[i] != b'[' {
                return false;
            }
            i += 1;
            let mut depth = 1usize;
            while i < bytes.len() && depth > 0 {
                if !skip_ws_and_comments(bytes, &mut i) {
                    return false;
                }
                if i >= bytes.len() {
                    return false;
                }
                match bytes[i] {
                    b'"' => {
                        if !skip_quoted_string(bytes, &mut i) {
                            return false;
                        }
                    }
                    b'[' => {
                        depth += 1;
                        i += 1;
                    }
                    b']' => {
                        depth -= 1;
                        i += 1;
                    }
                    _ => i += 1,
                }
            }
            if depth != 0 {
                return false;
            }
        }
    }

    /// Safely audit spans of all HIR attributes on `hir_id` without invoking
    /// `hir::Attribute::span`, which panics on spanless parsed attributes such
    /// as `AutomaticallyDerived` (emitted by `#[derive(...)]`), `Cold`, or
    /// `LinkSection`. For parsed attributes without an explicit span, also
    /// check whether any pruned-extern macro invocation sits inside an outer
    /// attribute immediately attached before `tcx.hir_span(hir_id)`.
    fn check_hir_attrs(
        &self,
        tcx: TyCtxt<'_>,
        hir_id: hir::HirId,
        context: &str,
    ) -> extract::Result<()> {
        let mut saw_spanless_parsed = false;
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
                hir::Attribute::Parsed(AttributeKind::AutomaticallyDerived) => {}
                hir::Attribute::Parsed(_) => {
                    saw_spanless_parsed = true;
                }
            }
        }
        if saw_spanless_parsed && !self.pruned_expn_source_spans.is_empty() {
            let item_span = tcx.hir_span(hir_id).source_callsite();
            if !item_span.is_dummy() {
                let sm = tcx.sess.source_map();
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
        self.check_enclosing_ancestors(tcx, header_def)?;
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
                    let trait_ref = tcx
                        .impl_trait_header(header_def)
                        .trait_ref
                        .instantiate_identity()
                        .skip_norm_wip();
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
                }
                let self_ty = tcx.type_of(header_def).instantiate_identity().skip_norm_wip();
                self.check_ty_mentions_with(
                    tcx,
                    self_ty,
                    "enclosing impl self type",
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
        if let hir::Node::Item(parent_item) = tcx.hir_node_by_def_id(header_def) {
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
            cur = tcx.opt_local_parent(anc);
        }
        Ok(())
    }

    /// Signature-only isolation check for `--assume-stub` items: audits the
    /// stub's HIR signature, generics, `where` clauses, attributes, enclosing
    /// ancestors and impl/trait header, `tcx.fn_sig`, and elaborated predicates
    /// without walking the stub's body.
    pub(super) fn check_stub_signature<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        target: LocalDefId,
        state: &mut IsolationVisitState<'tcx>,
        reached_const_roots: &mut HashSet<LocalDefId>,
    ) -> extract::Result<()> {
        if !self.is_active() {
            return Ok(());
        }
        self.check_def_id(tcx, target.to_def_id(), "stubbed item")?;
        self.check_enclosing_ancestors(tcx, target)?;
        self.check_span(tcx, tcx.def_span(target), "stubbed item span")?;
        if let Some(hir_id) = opt_local_hir_id(tcx, target) {
            self.check_hir_attrs(tcx, hir_id, "stubbed item attribute")?;
        }
        self.check_clauses_of(tcx, target, "stubbed item predicate", state, reached_const_roots)?;
        let fn_sig = tcx.instantiate_bound_regions_with_erased(
            tcx.fn_sig(target).instantiate_identity().skip_norm_wip(),
        );
        for ty in fn_sig.inputs_and_output.iter() {
            self.check_ty_mentions_with(
                tcx,
                ty,
                "stubbed item signature type",
                state,
                reached_const_roots,
            )?;
        }
        self.walk_hir_node(tcx, target, false, false, state, reached_const_roots)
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
        self.check_def_id(tcx, def.to_def_id(), "selected definition")?;
        self.check_enclosing_ancestors(tcx, def)?;
        let def_kind = tcx.def_kind(def);
        if matches!(def_kind, DefKind::Impl { .. } | DefKind::Trait | DefKind::Mod) {
            self.check_span_expns_only(tcx, tcx.def_span(def), "selected definition span")?;
        } else {
            self.check_span(tcx, tcx.def_span(def), "selected definition span")?;
        }
        if let Some(hir_id) = opt_local_hir_id(tcx, def) {
            self.check_hir_attrs(tcx, hir_id, "selected definition attribute")?;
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
        match def_kind {
            DefKind::Fn | DefKind::AssocFn => {
                let fn_sig = tcx.instantiate_bound_regions_with_erased(
                    tcx.fn_sig(def).instantiate_identity().skip_norm_wip(),
                );
                for ty in fn_sig.inputs_and_output.iter() {
                    self.check_ty_mentions_with(
                        tcx,
                        ty,
                        "selected function signature type",
                        state,
                        reached_const_roots,
                    )?;
                }
            }
            DefKind::Struct | DefKind::Enum | DefKind::Union => {
                let adt = tcx.adt_def(def.to_def_id());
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
            }
            DefKind::AssocTy if tcx.defaultness(def).has_value() => {
                let item_ty = tcx.type_of(def).instantiate_identity().skip_norm_wip();
                self.check_ty_mentions_with(
                    tcx,
                    item_ty,
                    "selected associated type",
                    state,
                    reached_const_roots,
                )?;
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
                let mut resolved_assoc_concretely = false;
                if (matches!(kind, DefKind::AssocConst { .. })
                    || matches!(kind, DefKind::AssocFn))
                    && let Some(hid) = hir_id
                    && let Some(typeck) = self.typeck_for(hid)
                    && let Some(args) = typeck.node_args_opt(hid)
                    && is_concrete_generic_args(args)
                {
                    if let Some(trait_did) = self.tcx.trait_of_assoc(did) {
                        let trait_ref = ty::TraitRef::from_assoc(self.tcx, trait_did, args);
                        Self::wrap(self.check.check_concrete_trait_impl_chain(
                            self.tcx,
                            trait_ref,
                            context,
                            self.state,
                            self.reached_const_roots,
                        ))?;
                    }
                    Self::wrap(self.check.check_instantiated_predicates(
                        self.tcx,
                        did,
                        args,
                        context,
                        self.state,
                        self.reached_const_roots,
                    ))?;
                    if (matches!(kind, DefKind::AssocConst { .. }) || self.const_eval)
                        && let Ok(Some(inst)) = ty::Instance::try_resolve(
                            self.tcx,
                            TypingEnv::post_analysis(self.tcx, self.owner_def),
                            did,
                            args,
                        )
                    {
                        resolved_assoc_concretely = true;
                        if inst.def_id() != did {
                            self.check_referenced_def(inst.def_id(), None, None, context)?;
                        }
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
                        for local_def in self.tcx.hir_crate_items(()).definitions() {
                            if self.tcx.def_kind(local_def) == DefKind::AssocTy
                                && self
                                    .tcx
                                    .associated_item(local_def.to_def_id())
                                    .trait_item_def_id()
                                    == Some(did)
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
                        DefKind::Fn | DefKind::AssocFn if self.const_eval => {
                            Self::wrap(self.check.check_hir_tree(
                                self.tcx,
                                local,
                                true,
                                self.state,
                                self.reached_const_roots,
                            ))?;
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
        }
        impl<'v, 'tcx> intravisit::Visitor<'v> for HirIsolationVisitor<'_, 'tcx> {
            type Result = ControlFlow<String>;

            fn visit_id(&mut self, hir_id: hir::HirId) -> Self::Result {
                if let Some(typeck) = self.typeck_for(hir_id) {
                    if let Some(ty) = typeck.node_type_opt(hir_id) {
                        Self::wrap(self.check.check_ty_mentions_with(
                            self.tcx,
                            ty,
                            "selected HIR node type",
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
                    }
                    if let Some(user_ty) = typeck.user_provided_types().get(hir_id) {
                        let mut erase_bound_regions = ty::BottomUpFolder {
                            tcx: self.tcx,
                            ty_op: |t| t,
                            lt_op: |r| if r.is_bound() { self.tcx.lifetimes.re_erased } else { r },
                            ct_op: |c| c,
                        };
                        match user_ty.value.kind {
                            ty::UserTypeKind::Ty(raw_ty) => {
                                let ty = raw_ty.fold_with(&mut erase_bound_regions);
                                Self::wrap(self.check.check_ty_mentions_with(
                                    self.tcx,
                                    ty,
                                    "selected HIR user-provided type",
                                    self.state,
                                    self.reached_const_roots,
                                ))?;
                            }
                            ty::UserTypeKind::TypeOf(did, user_args) => {
                                let args = user_args.args.fold_with(&mut erase_bound_regions);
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
                                if let Some(trait_did) = self.tcx.trait_of_assoc(did)
                                    && is_concrete_generic_args(args)
                                {
                                    let trait_ref =
                                        ty::TraitRef::from_assoc(self.tcx, trait_did, args);
                                    Self::wrap(self.check.check_concrete_trait_impl_chain(
                                        self.tcx,
                                        trait_ref,
                                        "selected HIR user-provided trait impl",
                                        self.state,
                                        self.reached_const_roots,
                                    ))?;
                                }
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
                                        self_ty.self_ty.fold_with(&mut erase_bound_regions);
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

            fn visit_path(&mut self, path: &hir::Path<'v>, id: hir::HirId) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, path.span, "selected HIR path"))?;
                if self.skip_path_id != Some(id)
                    && let Some(did) = path.res.opt_def_id()
                {
                    self.check_referenced_def(did, Some(id), None, "selected HIR path resolution")?;
                }
                intravisit::walk_path(self, path)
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

            fn visit_pat(&mut self, p: &'v hir::Pat<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, p.span, "selected HIR pattern"))?;
                intravisit::walk_pat(self, p)
            }

            fn visit_ty(&mut self, t: &'v hir::Ty<'v, hir::AmbigArg>) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, t.span, "selected HIR type"))?;
                intravisit::walk_ty(self, t)
            }

            fn visit_stmt(&mut self, s: &'v hir::Stmt<'v>) -> Self::Result {
                Self::wrap(self.check.check_span(self.tcx, s.span, "selected HIR statement"))?;
                intravisit::walk_stmt(self, s)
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
                        if let hir::Node::Item(item) = self.tcx.hir_node_by_def_id(nested_def)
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
                        if let hir::Node::Item(item) = self.tcx.hir_node_by_def_id(nested_def)
                            && let hir::ItemKind::Use(use_path, _) = item.kind
                        {
                            for res in [
                                use_path.res.type_ns,
                                use_path.res.value_ns,
                                use_path.res.macro_ns,
                            ]
                            .into_iter()
                            .flatten()
                            {
                                if let Some(did) = res.opt_def_id() {
                                    self.check_referenced_def(
                                        did,
                                        None,
                                        None,
                                        "nested `use` inside selected body",
                                    )?;
                                }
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
        match tcx.hir_node_by_def_id(def) {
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
        };
        match tcx.hir_node_by_def_id(def) {
            hir::Node::Item(item) => {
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
                    self.check_ty_mentions_with(
                        tcx,
                        concrete(fn_ty)?,
                        "MIR mentioned_items::Fn",
                        state,
                        reached_const_roots,
                    )?;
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
                        typing_env,
                        concrete(source_ty)?,
                        concrete(target_ty)?,
                        "MIR mentioned_items::UnsizeCast",
                        state,
                        reached_const_roots,
                    )?;
                }
                mir::MentionedItem::Closure(closure_ty) => {
                    self.check_ty_mentions_with(
                        tcx,
                        concrete(closure_ty)?,
                        "MIR mentioned_items::Closure",
                        state,
                        reached_const_roots,
                    )?;
                }
            }
        }
        Ok(())
    }
}
