// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Path-collision checks across admitted nominal types, callables, and
//! trait impls.

use std::collections::{BTreeMap, BTreeSet};

use rustc_hir::def::DefKind;
use rustc_middle::ty::TyCtxt;
use rustc_span::def_id::{DefId, LocalDefId};

use crate::{Failure, extract};

use super::callable;

/// Verify that every emitted or whole-crate-admitted nominal `kind` id
/// (`EnumTy.id` or `StructLayout.id`) maps to a unique local definition of
/// that kind in the compiled crate.
pub(in crate::capture) fn check_admitted_nominal_collisions(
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
pub(in crate::capture) fn enclosing_impl_traits(tcx: TyCtxt<'_>, def: LocalDefId) -> Vec<DefId> {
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
pub(in crate::capture) fn check_callable_path_collisions(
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
pub(in crate::capture) fn check_trait_path_collisions(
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
pub(in crate::capture) struct CallableCollisionIndex {
    pub(in crate::capture) callable_paths: BTreeMap<String, BTreeSet<u32>>,
    pub(in crate::capture) alpha_callable_paths: BTreeMap<String, BTreeSet<u32>>,
    pub(in crate::capture) impl_trait_paths: BTreeMap<String, BTreeSet<(u32, u32)>>,
    pub(in crate::capture) checked_paths: BTreeSet<String>,
    pub(in crate::capture) checked_alpha_paths: BTreeSet<String>,
    pub(in crate::capture) checked_trait_paths: BTreeSet<String>,
    pub(in crate::capture) checked_explicit_defs: BTreeMap<u32, LocalDefId>,
    pub(in crate::capture) checked_impl_header_defs: BTreeMap<u32, LocalDefId>,
}

impl CallableCollisionIndex {
    pub(in crate::capture) fn mark_selector_checked(&mut self, selector: &str) {
        self.checked_paths.insert(selector.to_owned());
    }

    pub(in crate::capture) fn record_trait_did(&mut self, tcx: TyCtxt<'_>, trait_did: DefId) {
        let key = (trait_did.krate.as_u32(), trait_did.index.as_u32());
        let canon = extract::canonical_def_path(tcx, trait_did);
        let visible = extract::untrimmed_visible_def_path(tcx, trait_did);
        self.impl_trait_paths.entry(canon.clone()).or_default().insert(key);
        if visible != canon {
            self.impl_trait_paths.entry(visible).or_default().insert(key);
        }
    }

    pub(in crate::capture) fn record_trait_impl(&mut self, tcx: TyCtxt<'_>, impl_def: LocalDefId) {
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

    pub(in crate::capture) fn record_def_with_paths(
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

    pub(in crate::capture) fn mark_def_checked_with_paths(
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

    pub(in crate::capture) fn mark_impl_checked(&mut self, tcx: TyCtxt<'_>, impl_def: LocalDefId) {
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

    pub(in crate::capture) fn record_and_mark_callee(&mut self, tcx: TyCtxt<'_>, def: LocalDefId) {
        let canon = extract::canonical_def_path(tcx, def);
        let visible = extract::untrimmed_visible_def_path(tcx, def);
        let kind = tcx.def_kind(def);
        if callable(kind) {
            self.record_def_with_paths(tcx, def, &canon, &visible);
        }
        self.mark_def_checked_with_paths(tcx, def, &canon, &visible, true);
    }

    pub(in crate::capture) fn record_and_mark_instance(&mut self, tcx: TyCtxt<'_>, def: LocalDefId, inst_path: &str) {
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

    pub(in crate::capture) fn check(&self) -> Result<(), Failure> {
        check_callable_path_collisions(&self.callable_paths, &self.checked_paths)?;
        check_callable_path_collisions(&self.alpha_callable_paths, &self.checked_alpha_paths)?;
        check_trait_path_collisions(&self.impl_trait_paths, &self.checked_trait_paths)
    }

    pub(in crate::capture) fn check_shadowed_external_crates(&self, tcx: TyCtxt<'_>) -> Result<(), Failure> {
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
