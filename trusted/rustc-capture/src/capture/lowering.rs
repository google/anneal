// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::path::{Path, PathBuf};

use rustc_hir::LangItem;
use rustc_hir::def::DefKind;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::FileName;
use rustc_span::def_id::{LOCAL_CRATE, LocalDefId};
use rustc_target::spec::PanicStrategy as RustcPanicStrategy;

use crate::{Failure, ctfe, extract, ir, mono, tripwires};

use super::driver::{
    Callbacks, CaptureArtifacts, FeaturePolicy, OBSERVED_HOOK, check_allowed_features,
    check_current_inputs, check_env_depinfo, check_no_ambient_builtin_macros, check_no_cfg_miri,
    check_no_custom_allocator, check_stdlib_capability, manifest_source_files,
    validate_allow_features_option, verified_profile_config, verify_session_sysroot,
    verify_sysroot_only_crates,
};
use super::isolation::{
    IsolationVisitState, MirAuditMode, SelectedIsolationCheck, is_concrete_generic_args,
};
use super::scope::{
    CallableCollisionIndex, ExclusionIndex, MAX_CALLED_INSTANCES, MAX_INSTANTIATION_DEPTH,
    StubIndex, build_exclusion_index, build_stub_index, callable,
    check_admitted_nominal_collisions, check_stub_hir_attrs, required, whole_crate_item,
};

pub(super) fn collect(tcx: TyCtxt<'_>, ctx: &Callbacks<'_>) -> Result<CaptureArtifacts, Failure> {
    let args = ctx.args;
    let declared_env = ctx.declared_env;
    let declared_externs = ctx.declared_externs;
    let verified_sysroot = ctx.verified_sysroot;
    let verified_compiler = ctx.verified_compiler;
    let scope = ctx.scope;
    let reads = &ctx.reads;
    // `has_errors` "excludes delayed bugs". `run_compiler` flushes those after
    // the callbacks return and panics if any exist without an emitted error;
    // `catch_fatal_errors` resumes that non-fatal unwind, so `run_capture`
    // reports a failed capture.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_errors/src/lib.rs#L723-L726
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_interface/src/interface.rs#L511-L515
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_errors/src/lib.rs#L1477-L1478
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/fatal_error.rs#L33-L41
    if tcx.dcx().has_errors().is_some() {
        return Err(Failure::compiler("compiler diagnostics prohibit capture"));
    }
    let profile = verified_profile_config(tcx, args.overflow_checks)?;
    let sysroot = verify_session_sysroot(
        tcx.sess.opts.sysroot.path(),
        verified_sysroot,
        verified_compiler.sysroot_id,
    )?;
    let requested_crate_type: ir::CrateType = args.crate_type.into();
    let requested_panic: ir::PanicStrategy = args.panic.into();
    if (requested_panic == ir::PanicStrategy::Abort)
        != (tcx.sess.panic_strategy() == RustcPanicStrategy::Abort)
    {
        return Err(Failure::unsupported(format!(
            "session panic strategy {:?} disagreed with configured strategy `{}`",
            tcx.sess.panic_strategy(),
            requested_panic.as_str()
        )));
    }
    let pruned_extern_cnums = verify_sysroot_only_crates(
        tcx,
        verified_sysroot,
        &args.target,
        requested_crate_type,
        scope,
        declared_externs,
    )?;
    let stdlib_crate = args.stdlib_crate.map(ir::StdlibCrate::from);
    let feature_policy = FeaturePolicy::of(args);
    validate_allow_features_option(&tcx.sess.opts, feature_policy).map_err(Failure::tool)?;
    check_no_cfg_miri(tcx.sess.config.iter().map(|(name, _)| name.as_str()))
        .map_err(Failure::unsupported)?;
    if let Some(stdlib_crate) = stdlib_crate {
        check_stdlib_capability(tcx, stdlib_crate, requested_crate_type, scope)?;
    }
    // "Defined lang items can come from the current crate or its dependencies."
    // Admit crate-local `#[panic_handler]` (`LangItem::PanicImpl`) only in
    // `SelectedUnit` scope on binary crates (`CrateType::Executable`); every
    // other crate-local lang item (and any `PanicImpl` in `Scope::Crate` or
    // `CrateType::Lib`) stays refused unless the `--stdlib-crate` capability
    // has passed `check_stdlib_capability` above.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L24-L67
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L289
    if stdlib_crate.is_none()
        && let Some((lang_item, _)) = tcx.lang_items().iter().find(|(lang_item, def)| {
            def.is_local()
                && !(requested_crate_type == ir::CrateType::Bin
                    && matches!(scope, ir::Scope::SelectedUnit { .. })
                    && matches!(lang_item, LangItem::PanicImpl))
        })
    {
        return Err(Failure::unsupported(format!(
            "crate-local language item {lang_item:?} is unsupported"
        )));
    }
    let has_local_panic_handler = tcx
        .lang_items()
        .iter()
        .any(|(lang_item, def)| def.is_local() && matches!(lang_item, LangItem::PanicImpl));
    check_no_custom_allocator(tcx, stdlib_crate, &pruned_extern_cnums)?;
    // RUSTC-WORKAROUND(#4364): codegen rewrites `Use` calls after capture.
    // Enforce the closed positive `#![feature(...)]` allowlist over
    // `tcx.features()` (both language and library features, including
    // `ACCEPTED_LANG_FEATURES` that `-Zallow-features` skips). Normal crates
    // admit only operator-allowed unstable features outside the hard-ban floor
    // (plus already-stabilized language features); `--stdlib-crate core`
    // admits only its version-pinned set (excluding `ergonomic_clones`, where
    // post-capture `optimize_use_clone` in `rustc_codegen_ssa` can diverge from
    // captured MIR, `rustc_private`, and `custom_mir`). Enforcing this at crate
    // level guarantees bodyless `--scope=crate` captures fail closed before
    // per-body extraction.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L217-L224
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_codegen_ssa/src/mir/mod.rs#L350-L407
    let observed_features =
        check_allowed_features(tcx, feature_policy).map_err(Failure::unsupported)?;
    let crate_facts = tripwires::CrateFacts {
        crate_name: &args.crate_name,
        crate_type: requested_crate_type,
        panic: requested_panic,
        overflow_checks: profile.overflow_checks,
        observed_unstable_features: &observed_features.tripwire_unstable,
        declared_env,
    };
    if let Err(reason) = tripwires::check_crate(&crate_facts) {
        return Err(Failure::unsupported(reason));
    }
    check_no_ambient_builtin_macros(tcx)?;
    let isolation = SelectedIsolationCheck::new(
        tcx,
        pruned_extern_cnums.clone(),
        declared_externs.keys().cloned().collect(),
        args.allow_pruned_native_libraries
            && matches!(scope, ir::Scope::SelectedUnit { .. })
            && requested_crate_type == ir::CrateType::Lib
            && stdlib_crate.is_none()
            && !tcx.native_libraries(LOCAL_CRATE).is_empty(),
    )?;
    if stdlib_crate.is_none() {
        ctfe::audit_after_analysis(tcx, None);
        ctfe::check_current_violations(None)?;
    }

    // `iter_local_def_id` finishes analysis and visits all definitions,
    // including definitions created during enumeration: "Recompute the number
    // of definitions each time, because our caller may be creating new ones."
    // `hir_body_owners` independently identifies bodies, including uncalled and
    // unsupported ones. Neither list comes from walking successfully translated
    // selected bodies.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/context.rs#L1353-L1371
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/hir/map.rs
    let exclusion_index = match scope {
        ir::Scope::Crate { excluded_traits } => build_exclusion_index(tcx, excluded_traits)?,
        ir::Scope::SelectedUnit { .. } => ExclusionIndex::default(),
    };
    let body_owners: BTreeSet<_> =
        tcx.hir_body_owners().map(|def| def.local_def_index.as_u32()).collect();
    let cli_stubs = args.resolved_assume_stubs()?;
    let stub_index = build_stub_index(tcx, &body_owners, &cli_stubs, &exclusion_index)?;
    let mut found = BTreeSet::new();
    let mut census = Vec::new();
    let mut selected_defs = Vec::new();
    let mut unsupported = Vec::new();
    // `extract::ty` admits only crate-local enums and keys each one by
    // `extract::enum_id`, so every emitted `EnumTy.id` belongs to a definition
    // visited here. Record all local enum definitions by key, then after
    // admission refuse any emitted (or whole-crate-admitted) key shared by two
    // local definitions. That preserves global uniqueness for every key that
    // enters `ir::Program` without letting unreferenced colliding enums (such
    // as macro-expanded `const _: () = { enum ... }` blocks) abort unrelated
    // selected-unit captures.
    // Struct keys from `extract::struct_id` follow the same discipline.
    let mut enum_ids: BTreeMap<u32, Vec<LocalDefId>> = BTreeMap::new();
    let mut admitted_enum_ids = BTreeSet::new();
    let mut struct_ids: BTreeMap<u32, Vec<LocalDefId>> = BTreeMap::new();
    let mut admitted_struct_ids = BTreeSet::new();
    // FIXME: Interim band-aid tracking canonical, untrimmed visible,
    // alpha-normalized, and trait-impl paths across all local callables so
    // shadowed or ambiguous paths fail closed until capture migrates to
    // crate-qualified structural `DefId` identities.
    let mut collisions = CallableCollisionIndex::default();
    let mut inst_paths: BTreeSet<&str> = BTreeSet::new();
    if let ir::Scope::SelectedUnit { roots, instantiations } = scope {
        for root in roots {
            if let Some(ext) = extract::shadowed_external_crate_prefix(tcx, root) {
                return Err(Failure::unsupported(format!(
                    "selected root `{root}` is ambiguous: leading segment `{ext}` names an \
                     external crate"
                )));
            }
            collisions.mark_selector_checked(root);
        }
        for inst in instantiations {
            inst_paths.insert(inst.path.as_str());
        }
    }
    // FIXME: Interim band-aid keeping `DefKind::TyParam` / `ConstParam` and
    // sibling `AssocFn` census owner paths synchronized with any explicit
    // untrimmed visible re-export selector (via `--select`, `--assume-stub`,
    // or `--instantiate`) so downstream receipt validation never loses generic-
    // owner tracking until capture migrates to structural `DefId` identities.
    let mut visible_param_owners: HashSet<LocalDefId> = HashSet::new();
    let mut canon_param_owners: HashSet<LocalDefId> = HashSet::new();
    for def in tcx.iter_local_def_id() {
        let kind = tcx.def_kind(def);
        if !callable(kind) {
            continue;
        }
        let canon = extract::canonical_def_path(tcx, def);
        let visible = extract::untrimmed_visible_def_path(tcx, def);
        if visible == canon {
            continue;
        }
        let stub_cli = stub_index.explicit_cli_path(def);
        let (uses_visible, uses_canon) = match scope {
            ir::Scope::Crate { .. } => {
                (stub_cli == Some(visible.as_str()), stub_cli == Some(canon.as_str()))
            }
            ir::Scope::SelectedUnit { roots, .. } => {
                let vis = roots.contains(&visible)
                    || stub_cli == Some(visible.as_str())
                    || inst_paths.contains(visible.as_str());
                let can = roots.contains(&canon)
                    || stub_cli == Some(canon.as_str())
                    || inst_paths.contains(canon.as_str());
                (vis, can)
            }
        };
        if uses_visible && uses_canon {
            // Defer to the main loop's per-definition duplicate/conflict
            // diagnostic (`duplicate root selector`, etc.).
            continue;
        }
        if uses_visible {
            visible_param_owners.insert(def);
            if let Some(parent) = tcx.opt_local_parent(def)
                && matches!(tcx.def_kind(parent), DefKind::Impl { .. } | DefKind::Trait)
            {
                visible_param_owners.insert(parent);
            }
        }
        if uses_canon {
            canon_param_owners.insert(def);
            if let Some(parent) = tcx.opt_local_parent(def)
                && matches!(tcx.def_kind(parent), DefKind::Impl { .. } | DefKind::Trait)
            {
                canon_param_owners.insert(parent);
            }
        }
    }
    for owner in tcx.iter_local_def_id() {
        if visible_param_owners.contains(&owner)
            && canon_param_owners.contains(&owner)
            && matches!(tcx.def_kind(owner), DefKind::Impl { .. } | DefKind::Trait)
        {
            return Err(Failure::unsupported(format!(
                "conflicting canonical and visible selectors on the same owner `{}`",
                extract::canonical_def_path(tcx, owner)
            )));
        }
    }
    for def in tcx.iter_local_def_id() {
        let canon = extract::canonical_def_path(tcx, def);
        let visible = extract::untrimmed_visible_def_path(tcx, def);
        let kind = tcx.def_kind(def);
        if kind == (DefKind::Impl { of_trait: true }) {
            collisions.record_trait_impl(tcx, def);
        }
        if callable(kind) {
            collisions.record_def_with_paths(tcx, def, &canon, &visible);
        }
        let enum_key = if matches!(kind, DefKind::Enum) {
            let id = extract::enum_id(tcx, def.to_def_id());
            enum_ids.entry(id).or_default().push(def);
            Some(id)
        } else {
            None
        };
        let struct_key = if matches!(kind, DefKind::Struct) {
            let id = extract::struct_id(tcx, def.to_def_id());
            struct_ids.entry(id).or_default().push(def);
            Some(id)
        } else {
            None
        };
        let has_body = body_owners.contains(&def.local_def_index.as_u32());
        let is_required = required(tcx, def, kind, has_body);
        let excluded_by = exclusion_index.excluded_for_local(def);
        let is_stubbed = stub_index.is_stubbed(def);
        let is_stub_child = stub_index.is_body_internal_child(tcx, def, kind);
        let is_visible_assoc_sibling = matches!(kind, DefKind::AssocFn)
            && visible != canon
            && tcx.opt_local_parent(def).is_some_and(|p| visible_param_owners.contains(&p));
        let is_visible_param = matches!(kind, DefKind::TyParam | DefKind::ConstParam)
            && visible != canon
            && tcx.opt_local_parent(def).is_some_and(|p| {
                visible_param_owners.contains(&p)
                    || (matches!(tcx.def_kind(p), DefKind::AssocFn)
                        && tcx
                            .opt_local_parent(p)
                            .is_some_and(|gp| visible_param_owners.contains(&gp)))
            });
        // Selected-unit claims cover only the requested callable bodies. Keep
        // every other item visible in the census without pretending to verify
        // it. Whole-crate mode instead requires admission of every required
        // item outside the `--exclude-trait` exclusion set, so an unsupported
        // owner cannot disappear with its body.
        let (selected, emitted_path) = match scope {
            ir::Scope::Crate { .. } => {
                let path = if is_stubbed {
                    stub_index.emitted_path_with_visible_owners(tcx, def, &visible_param_owners)
                } else if is_visible_param || is_visible_assoc_sibling {
                    visible.clone()
                } else {
                    canon.clone()
                };
                (is_required && excluded_by.is_none(), path)
            }
            ir::Scope::SelectedUnit { roots, .. } => {
                // A struct field shares its path with a same-named method
                // (`MemoryId::id` names both), and a field is never a
                // callable root, so it never matches a selection.
                let matched_canon = roots.contains(&canon) && !matches!(kind, DefKind::Field);
                let matched_visible =
                    visible != canon && roots.contains(&visible) && !matches!(kind, DefKind::Field);
                if matched_canon && matched_visible {
                    return Err(Failure::unsupported(format!(
                        "duplicate root selector: `{canon}` and `{visible}` name the same \
                         definition"
                    )));
                }
                if matched_canon {
                    if visible != canon && inst_paths.contains(visible.as_str()) {
                        return Err(Failure::unsupported(format!(
                            "conflicting canonical and visible selectors: `{canon}` and \
                             `{visible}` name the same definition"
                        )));
                    }
                    found.insert(canon.clone());
                    (true, canon.clone())
                } else if matched_visible {
                    if inst_paths.contains(canon.as_str()) {
                        return Err(Failure::unsupported(format!(
                            "conflicting canonical and visible selectors: `{canon}` and \
                             `{visible}` name the same definition"
                        )));
                    }
                    found.insert(visible.clone());
                    (true, visible.clone())
                } else if is_stubbed {
                    if visible != canon {
                        let stub_cli = stub_index.explicit_cli_path(def);
                        if (stub_cli == Some(canon.as_str()) && inst_paths.contains(visible.as_str()))
                            || (stub_cli == Some(visible.as_str())
                                && inst_paths.contains(canon.as_str()))
                        {
                            return Err(Failure::unsupported(format!(
                                "conflicting canonical and visible selectors: `{canon}` and \
                                 `{visible}` name the same definition"
                            )));
                        }
                    }
                    (
                        false,
                        stub_index.emitted_path_with_visible_owners(
                            tcx,
                            def,
                            &visible_param_owners,
                        ),
                    )
                } else if callable(kind)
                    && visible != canon
                    && inst_paths.contains(visible.as_str())
                {
                    if inst_paths.contains(canon.as_str()) {
                        return Err(Failure::unsupported(format!(
                            "duplicate instantiation target selector: `{canon}` and `{visible}` \
                             name the same definition"
                        )));
                    }
                    // FIXME: Interim band-aid preserving visible-reexport
                    // `census[].path` parity with `scope.instantiations` so
                    // downstream receipt validation binds legacy selectors
                    // until selectors migrate to structural `DefId`s.
                    (false, visible.clone())
                } else if is_visible_param || is_visible_assoc_sibling {
                    // FIXME: Interim band-aid keeping owning `TyParam`/
                    // `ConstParam` and sibling `AssocFn` census paths aligned
                    // with an explicit visible-reexport selector on the same
                    // `Impl` or `Trait` until selectors migrate to structural
                    // `DefId`s.
                    (false, visible.clone())
                } else {
                    (false, canon.clone())
                }
            }
        };
        // Stubbed items and their skipped body-internal children are not
        // verified bodies: emit `selected: false` in `manifest.census` so
        // receipt coverage accounting counts them as unverified required items
        // (`[SCOPED]`, never `[OK]`), while still running `whole_crate_item`
        // admission and signature-only stub extraction below.
        let census_selected = selected && !is_stubbed && !is_stub_child;
        census.push(ir::CensusItem {
            def_id: def.local_def_index.as_u32(),
            path: emitted_path.clone(),
            kind: format!("{kind:?}"),
            has_body,
            selected: census_selected,
            required: is_required,
            excluded_by,
            assumed_stub_reason: stub_index.reason(def).map(str::to_owned),
        });
        if !selected {
            continue;
        }
        let admission = match scope {
            ir::Scope::Crate { .. } => whole_crate_item(
                tcx,
                def,
                has_body,
                &exclusion_index,
                &stub_index,
                &crate_facts,
            ),
            ir::Scope::SelectedUnit { .. } if is_stubbed => {
                Err("stubbed items cannot be selected as verified roots".into())
            }
            ir::Scope::SelectedUnit { .. } if callable(kind) && has_body => Ok(()),
            ir::Scope::SelectedUnit { .. } => {
                Err("selected roots must be callable definitions with bodies".into())
            }
        };
        match admission {
            Ok(()) if (callable(kind) && has_body) || is_stubbed => {
                collisions.mark_def_checked_with_paths(tcx, def, &canon, &visible, true);
                selected_defs.push((def, emitted_path));
            }
            Ok(()) => {
                if matches!(kind, DefKind::Impl { .. }) {
                    collisions.mark_impl_checked(tcx, def);
                }
                if let Some(id) = enum_key {
                    admitted_enum_ids.insert(id);
                }
                if let Some(id) = struct_key {
                    admitted_struct_ids.insert(id);
                }
            }
            Err(reason) => unsupported.push(ir::Unsupported {
                def_id: def.local_def_index.as_u32(),
                path: emitted_path,
                reason,
            }),
        }
    }
    collisions.check()?;
    if matches!(scope, ir::Scope::SelectedUnit { .. }) {
        collisions.check_shadowed_external_crates(tcx)?;
    }
    if let ir::Scope::SelectedUnit { roots, .. } = scope
        && &found != roots
    {
        return Err(Failure::unsupported(format!(
            "selected definitions not found: {:?}",
            roots.difference(&found).collect::<Vec<_>>()
        )));
    }
    // A provider is only called when a query is demanded. Force every selected
    // body (and any intra-crate callees reached from them) before code
    // generation, with no incremental cache or fallback to optimized MIR.
    // Confirm the provider hook fired and the body is unstolen, then extract
    // outside the query frame so CTFE cannot cycle on self-calls.
    // The query is declared `no_hash` without `cache_on_disk_if`, and capture
    // passes no `-Cincremental`, so no stored result can stand in for the
    // provider call.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/queries.rs#L638-L641
    struct LocalCaptureState<'a, 'tcx> {
        features: FeaturePolicy<'a>,
        allow_foreign_exports: bool,
        exclusion_index: &'a ExclusionIndex,
        stub_index: &'a StubIndex,
        isolation: &'a SelectedIsolationCheck,
        crate_facts: &'a tripwires::CrateFacts<'a>,
        raw_bodies: Vec<(LocalDefId, String, extract::ExtractedBody<'tcx>)>,
        /// The instance of each entry of `raw_bodies` that is an
        /// instantiation of a generic function, whose definition's MIR is
        /// polymorphic in the instance's arguments.
        raw_instances: Vec<Option<ty::Instance<'tcx>>>,
        body_indices: BTreeMap<u32, usize>,
        /// The body index of each captured instance of a generic function.
        instance_indices: HashMap<ty::Instance<'tcx>, usize>,
        seen_instances: HashSet<ty::Instance<'tcx>>,
        visited_called_instances: HashSet<ty::Instance<'tcx>>,
        callee_queue: VecDeque<LocalDefId>,
        /// Instances of generic functions called by captured bodies, with
        /// their instantiation depth, still to capture.
        instance_queue: VecDeque<(ty::Instance<'tcx>, u32)>,
        reached_const_roots: HashSet<LocalDefId>,
        isolation_state: IsolationVisitState<'tcx>,
        selected: Vec<ir::SelectedBody>,
        unsupported: Vec<ir::Unsupported>,
    }

    impl<'tcx> LocalCaptureState<'_, 'tcx> {
        // Only operator-requested roots enter `selected`; transitive
        // callees appear solely in `program.bodies`.
        fn record_local_body(
            &mut self,
            tcx: TyCtxt<'tcx>,
            target: LocalDefId,
            path: String,
            is_root: bool,
        ) -> Result<(), Failure> {
            let key = target.local_def_index.as_u32();
            let steal = tcx.mir_drops_elaborated_and_const_checked(target);
            let observed = OBSERVED_HOOK
                .lock()
                .map_err(|_| Failure::tool("capture hook mutex poisoned"))?
                .contains(&key);
            let result = if !observed {
                Err("compiler did not provide Runtime(PostCleanup) MIR".into())
            } else if steal.is_stolen() {
                Err("Runtime(PostCleanup) MIR was already stolen before capture".into())
            } else {
                let body_ref = steal.borrow();
                let canon_path = extract::canonical_def_path(tcx, target);
                if let Err(reason) =
                    tripwires::check_mir_body(self.crate_facts, &canon_path, &body_ref)
                {
                    Err(reason)
                } else if let Err(reason) = self.exclusion_index.check_body_disjoint(
                    tcx,
                    TypingEnv::fully_monomorphized(),
                    &body_ref,
                ) {
                    Err(reason)
                } else if let Err(reason) = self.isolation.check_hir_tree(
                    tcx,
                    target,
                    false,
                    &mut self.isolation_state,
                    &mut self.reached_const_roots,
                ) {
                    Err(reason)
                } else if let Err(reason) = self.isolation.check_mir_body(
                    tcx,
                    TypingEnv::post_analysis(tcx, target.to_def_id()),
                    &body_ref,
                    &mut self.isolation_state,
                    &mut self.reached_const_roots,
                ) {
                    Err(reason)
                } else {
                    extract::extract_body(
                        tcx,
                        target,
                        &body_ref,
                        self.features,
                        self.allow_foreign_exports,
                    )
                }
            };
            match result {
                Ok(extracted) => {
                    self.seen_instances.insert(ty::Instance::mono(tcx, target.to_def_id()));
                    let body_index = self.raw_bodies.len();
                    self.body_indices.insert(key, body_index);
                    if is_root {
                        self.selected.push(ir::SelectedBody {
                            def_id: key,
                            path: path.clone(),
                            body_index,
                        });
                    }
                    for &next_callee in extracted.local_callees() {
                        self.callee_queue.push_back(next_callee);
                    }
                    self.push_raw_body(target, path, extracted, 0, None);
                }
                Err(reason) => self.unsupported.push(ir::Unsupported { def_id: key, path, reason }),
            }
            Ok(())
        }

        fn record_stub_body(
            &mut self,
            tcx: TyCtxt<'tcx>,
            target: LocalDefId,
            path: String,
        ) {
            let key = target.local_def_index.as_u32();
            let result = self
                .isolation
                .check_stub_signature(
                    tcx,
                    target,
                    &mut self.isolation_state,
                    &mut self.reached_const_roots,
                )
                .and_then(|()| check_stub_hir_attrs(tcx, target))
                .and_then(|()| extract::extract_stub_body(tcx, target, self.features));
            match result {
                Ok(extracted) => {
                    let body_index = self.raw_bodies.len();
                    self.body_indices.insert(key, body_index);
                    self.push_raw_body(target, path, extracted, 0, None);
                }
                Err(reason) => self.unsupported.push(ir::Unsupported { def_id: key, path, reason }),
            }
        }

        /// Capture `instance`, a monomorphic instance of a generic crate-local
        /// function that a captured body calls, at instantiation depth
        /// `depth`, unless it was already captured.
        ///
        /// It is captured exactly as an explicit `--instantiate` request is
        /// ([`mono::instantiate_resolved`],
        /// [`extract::extract_instantiated_body`]).
        /// It must not be excluded by `--exclude-trait`, and its body must be
        /// disjoint from the excluded items, as for a non-generic callee.
        /// `rustc`'s recursion limit rejects unbounded polymorphic recursion
        /// (`f::<T>` calling `f::<Option<T>>`), but capture bounds its own
        /// work independently: the number of distinct instances and the
        /// instantiation depth are bounded, and exceeding either fails closed.
        fn capture_called_instance(
            &mut self,
            tcx: TyCtxt<'tcx>,
            instance: ty::Instance<'tcx>,
            depth: u32,
            collisions: &mut CallableCollisionIndex,
            seen_instance_paths: &mut BTreeSet<String>,
        ) -> Result<(), Failure> {
            if self.instance_indices.contains_key(&instance)
                || !self.visited_called_instances.insert(instance)
            {
                return Ok(());
            }
            let path = extract::instance_path(tcx, instance);
            let Some(resolved_local) = instance.def_id().as_local() else {
                self.unsupported.push(ir::Unsupported {
                    def_id: 0,
                    path: path.clone(),
                    reason: format!("instance `{path}` resolves outside the local crate"),
                });
                return Ok(());
            };
            let key = resolved_local.local_def_index.as_u32();
            let refuse = |reason: String| ir::Unsupported { def_id: key, path: path.clone(), reason };
            if depth > MAX_INSTANTIATION_DEPTH {
                self.unsupported.push(refuse(format!(
                    "instantiation depth exceeds {MAX_INSTANTIATION_DEPTH}"
                )));
                return Ok(());
            }
            if self.instance_indices.len() >= MAX_CALLED_INSTANCES {
                self.unsupported.push(refuse(format!(
                    "more than {MAX_CALLED_INSTANCES} generic-function instances"
                )));
                return Ok(());
            }
            collisions.record_and_mark_instance(tcx, resolved_local, &path);
            collisions.check()?;
            collisions.check_shadowed_external_crates(tcx)?;
            if self.seen_instances.insert(instance) && !seen_instance_paths.insert(path.clone()) {
                return Err(Failure::unsupported(format!(
                    "canonical path collision: distinct monomorphic instances share \
                     canonical path `{path}`"
                )));
            }
            if let Some((ext, shadowed)) =
                extract::find_shadowed_local_def_in_args(tcx, instance.args)
            {
                return Err(Failure::unsupported(format!(
                    "external crate shadowing: instantiation `{path}` references \
                     crate-local `{shadowed}` shadowing external crate `{ext}`"
                )));
            }
            if let Some(tr) = self.exclusion_index.excluded_for_local(resolved_local) {
                self.unsupported.push(refuse(format!(
                    "instance of an excluded item (excluded by `{}`)",
                    tr.as_str()
                )));
                return Ok(());
            }
            if self.stub_index.is_stubbed(resolved_local) {
                self.unsupported.push(refuse(
                    "calls to generic or instantiated stubbed items are unsupported".into(),
                ));
                return Ok(());
            }
            let extracted = mono::instantiate_resolved(tcx, instance).and_then(|resolved| {
                let observed = OBSERVED_HOOK
                    .lock()
                    .map_err(|_| "capture hook mutex poisoned".to_string())?
                    .contains(&key);
                if !observed {
                    return Err("compiler did not provide Runtime(PostCleanup) MIR".into());
                }
                tripwires::check_mir_body(self.crate_facts, &path, &resolved.body)?;
                self.exclusion_index.check_body_disjoint(
                    tcx,
                    TypingEnv::fully_monomorphized(),
                    &resolved.body,
                )?;
                if self.isolation.is_active() {
                    self.isolation.check_generic_args_with(
                        tcx,
                        instance.args,
                        "called generic instance arguments",
                        &mut self.isolation_state,
                        &mut self.reached_const_roots,
                    )?;
                    if let Some(trait_did) = tcx.trait_of_assoc(instance.def_id())
                        && is_concrete_generic_args(instance.args)
                    {
                        let trait_ref = ty::TraitRef::from_assoc(tcx, trait_did, instance.args);
                        self.isolation.check_concrete_trait_impl_chain(
                            tcx,
                            trait_ref,
                            "called generic instance trait impl",
                            &mut self.isolation_state,
                            &mut self.reached_const_roots,
                        )?;
                    }
                    self.isolation.check_instantiated_predicates(
                        tcx,
                        instance.def_id(),
                        instance.args,
                        "called generic instance predicates",
                        &mut self.isolation_state,
                        &mut self.reached_const_roots,
                    )?;
                    self.isolation.check_hir_tree(
                        tcx,
                        resolved_local,
                        false,
                        &mut self.isolation_state,
                        &mut self.reached_const_roots,
                    )?;
                    self.isolation.check_mir_body(
                        tcx,
                        TypingEnv::fully_monomorphized(),
                        &resolved.body,
                        &mut self.isolation_state,
                        &mut self.reached_const_roots,
                    )?;
                }
                extract::extract_instantiated_body(
                    tcx,
                    &resolved,
                    self.features,
                    self.allow_foreign_exports,
                )
            });
            match extracted {
                Ok(extracted) => {
                    self.instance_indices.insert(instance, self.raw_bodies.len());
                    for &next_callee in extracted.local_callees() {
                        self.callee_queue.push_back(next_callee);
                    }
                    self.push_raw_body(resolved_local, path, extracted, depth, Some(instance));
                }
                Err(reason) => self.unsupported.push(refuse(reason)),
            }
            Ok(())
        }

        /// Record an extracted body at instantiation depth `depth` and queue
        /// the generic-function instances it calls one level deeper.
        fn push_raw_body(
            &mut self,
            def: LocalDefId,
            path: String,
            extracted: extract::ExtractedBody<'tcx>,
            depth: u32,
            instance: Option<ty::Instance<'tcx>>,
        ) {
            for &called in extracted.instances() {
                self.instance_queue.push_back((called, depth + 1));
            }
            self.raw_bodies.push((def, path, extracted));
            self.raw_instances.push(instance);
        }
    }

    let mut state = LocalCaptureState {
        features: feature_policy,
        allow_foreign_exports: args.allow_foreign_exports,
        exclusion_index: &exclusion_index,
        stub_index: &stub_index,
        isolation: &isolation,
        crate_facts: &crate_facts,
        raw_bodies: Vec::new(),
        raw_instances: Vec::new(),
        body_indices: BTreeMap::new(),
        instance_indices: HashMap::new(),
        seen_instances: HashSet::new(),
        visited_called_instances: HashSet::new(),
        callee_queue: VecDeque::new(),
        instance_queue: VecDeque::new(),
        reached_const_roots: HashSet::new(),
        isolation_state: IsolationVisitState::default(),
        selected: Vec::new(),
        unsupported,
    };
    let mut visited_callees: BTreeSet<u32> = BTreeSet::new();
    for (def, path) in selected_defs {
        visited_callees.insert(def.local_def_index.as_u32());
        if stub_index.is_stubbed(def) {
            state.record_stub_body(tcx, def, path);
        } else {
            state.record_local_body(tcx, def, path, true)?;
        }
    }
    let mut seen_instance_paths: BTreeSet<String> = BTreeSet::new();
    if let ir::Scope::SelectedUnit { instantiations, .. } = scope {
        for inst in instantiations {
            match mono::instantiate_body(tcx, &inst.path, &inst.args) {
                Ok(resolved) => {
                    let inst_path = extract::instance_path(tcx, resolved.instance);
                    let key = resolved.resolved_local.local_def_index.as_u32();
                    if isolation.is_active() {
                        let pre_check = (|| -> extract::Result<()> {
                            for &(arg_did, arg_gargs) in &resolved.arg_defs {
                                isolation.check_def_id(
                                    tcx,
                                    arg_did,
                                    "instantiation generic argument",
                                )?;
                                if let Some(local) = arg_did.as_local() {
                                    isolation.check_hir_tree(
                                        tcx,
                                        local,
                                        false,
                                        &mut state.isolation_state,
                                        &mut state.reached_const_roots,
                                    )?;
                                }
                                isolation.check_generic_args_with(
                                    tcx,
                                    arg_gargs,
                                    "instantiation generic argument args",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )?;
                                isolation.check_instantiated_predicates(
                                    tcx,
                                    arg_did,
                                    arg_gargs,
                                    "instantiation generic argument predicates",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )?;
                            }
                            for &pre_ty in &resolved.pre_norm_arg_tys {
                                isolation.check_ty_mentions_with(
                                    tcx,
                                    pre_ty,
                                    "instantiation pre-normalization alias type",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )?;
                            }
                            isolation.check_generic_args_with(
                                tcx,
                                resolved.target_args,
                                "instantiation target generic arguments",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )?;
                            if let Some(trait_did) =
                                tcx.trait_of_assoc(resolved.target_local.to_def_id())
                                && is_concrete_generic_args(resolved.target_args)
                            {
                                let trait_ref =
                                    ty::TraitRef::from_assoc(tcx, trait_did, resolved.target_args);
                                isolation.check_concrete_trait_impl_chain(
                                    tcx,
                                    trait_ref,
                                    "instantiation target trait impl",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )?;
                            }
                            isolation.check_instantiated_predicates(
                                tcx,
                                resolved.target_local.to_def_id(),
                                resolved.target_args,
                                "instantiation target predicates",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )?;
                            isolation.check_generic_args_with(
                                tcx,
                                resolved.instance.args,
                                "instantiation generic arguments",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )?;
                            if let Some(trait_did) =
                                tcx.trait_of_assoc(resolved.resolved_local.to_def_id())
                                && is_concrete_generic_args(resolved.instance.args)
                            {
                                let trait_ref = ty::TraitRef::from_assoc(
                                    tcx,
                                    trait_did,
                                    resolved.instance.args,
                                );
                                isolation.check_concrete_trait_impl_chain(
                                    tcx,
                                    trait_ref,
                                    "instantiation resolved trait impl",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )?;
                            }
                            isolation.check_instantiated_predicates(
                                tcx,
                                resolved.resolved_local.to_def_id(),
                                resolved.instance.args,
                                "instantiation resolved predicates",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )?;
                            if resolved.target_local != resolved.resolved_local {
                                isolation.check_hir_tree(
                                    tcx,
                                    resolved.target_local,
                                    false,
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )?;
                            }
                            Ok(())
                        })();
                        if let Err(reason) = pre_check {
                            state.unsupported.push(ir::Unsupported {
                                def_id: key,
                                path: inst_path,
                                reason,
                            });
                            continue;
                        }
                    }
                    if !state.seen_instances.insert(resolved.instance) {
                        continue;
                    }
                    collisions.record_and_mark_instance(tcx, resolved.resolved_local, &inst_path);
                    collisions.check()?;
                    collisions.check_shadowed_external_crates(tcx)?;
                    if !seen_instance_paths.insert(inst_path.clone()) {
                        return Err(Failure::unsupported(format!(
                            "canonical path collision: distinct monomorphic instances share \
                             canonical path `{inst_path}`"
                        )));
                    }
                    if let Some((ext, shadowed)) =
                        extract::find_shadowed_local_def_in_args(tcx, resolved.instance.args)
                    {
                        return Err(Failure::unsupported(format!(
                            "external crate shadowing: instantiation `{inst_path}` references \
                             crate-local `{shadowed}` shadowing external crate `{ext}`"
                        )));
                    }
                    if stub_index.is_stubbed(resolved.resolved_local) {
                        state.unsupported.push(ir::Unsupported {
                            def_id: key,
                            path: inst_path,
                            reason: "stubbed items cannot be instantiated as verified roots".into(),
                        });
                        continue;
                    }
                    let observed = OBSERVED_HOOK
                        .lock()
                        .map_err(|_| Failure::tool("capture hook mutex poisoned"))?
                        .contains(&key);
                    let extracted = if !observed {
                        Err("compiler did not provide Runtime(PostCleanup) MIR".into())
                    } else if let Err(reason) =
                        tripwires::check_mir_body(&crate_facts, &inst_path, &resolved.body)
                    {
                        Err(reason)
                    } else if let Err(reason) = (|| -> extract::Result<()> {
                        isolation.check_hir_tree(
                            tcx,
                            resolved.resolved_local,
                            false,
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )?;
                        isolation.check_mir_body(
                            tcx,
                            TypingEnv::fully_monomorphized(),
                            &resolved.body,
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )
                    })() {
                        Err(reason)
                    } else {
                        extract::extract_instantiated_body(
                            tcx,
                            &resolved,
                            feature_policy,
                            args.allow_foreign_exports,
                        )
                    };
                    match extracted {
                        Ok(extracted) => {
                            let body_index = state.raw_bodies.len();
                            // `LocalCall` admits only callees without
                            // non-lifetime generics or bounds
                            // (`is_uninstantiated_callable`) and `resolve`
                            // keys them by definition, so such an
                            // instantiation is the same body a queued call
                            // would reach. Register it so a call (or
                            // self-recursion) reuses this index instead of
                            // extracting a duplicate identity.
                            if extract::is_uninstantiated_callable(
                                tcx,
                                resolved.resolved_local.to_def_id(),
                            ) {
                                visited_callees.insert(key);
                                state.body_indices.insert(key, body_index);
                            } else {
                                state.instance_indices.insert(resolved.instance, body_index);
                            }
                            state.selected.push(ir::SelectedBody {
                                def_id: key,
                                path: inst_path.clone(),
                                body_index,
                            });
                            for &next_callee in extracted.local_callees() {
                                state.callee_queue.push_back(next_callee);
                            }
                            state.push_raw_body(
                                resolved.resolved_local,
                                inst_path,
                                extracted,
                                0,
                                Some(resolved.instance),
                            );
                        }
                        Err(reason) => state.unsupported.push(ir::Unsupported {
                            def_id: key,
                            path: inst_path,
                            reason,
                        }),
                    }
                }
                Err(reason) => state.unsupported.push(ir::Unsupported {
                    def_id: 0,
                    path: format!("{}<{}>", inst.path, inst.args.join(", ")),
                    reason,
                }),
            }
        }
    }
    loop {
        while let Some(callee) = state.callee_queue.pop_front() {
            let key = callee.local_def_index.as_u32();
            if !visited_callees.insert(key) {
                continue;
            }
            let kind = tcx.def_kind(callee);
            let path = extract::canonical_def_path(tcx, callee);
            collisions.record_and_mark_callee(tcx, callee);
            if let Some(tr) = exclusion_index.excluded_for_local(callee) {
                state.unsupported.push(ir::Unsupported {
                    def_id: key,
                    path,
                    reason: format!(
                        "callee-queue hit on excluded item (excluded by `{}`)",
                        tr.as_str()
                    ),
                });
                continue;
            }
            if stub_index.is_stubbed(callee) {
                state.record_stub_body(tcx, callee, path);
                continue;
            }
            if !callable(kind) || !body_owners.contains(&key) {
                state.unsupported.push(ir::Unsupported {
                    def_id: key,
                    path,
                    reason: format!(
                        "called local item of kind {kind:?} lacks an extractable callable MIR body"
                    ),
                });
                continue;
            }
            state.record_local_body(tcx, callee, path, false)?;
        }
        // Capture the next instance of a generic function that a captured body
        // calls (transitive instantiation), then drain the callees it adds.
        let Some((instance, depth)) = state.instance_queue.pop_front() else {
            break;
        };
        state.capture_called_instance(
            tcx,
            instance,
            depth,
            &mut collisions,
            &mut seen_instance_paths,
        )?;
    }
    if !exclusion_index.is_empty() {
        for ((def, path, extracted), instance) in
            state.raw_bodies.iter().zip(&state.raw_instances)
        {
            if extracted.is_external() {
                continue;
            }
            if let Err(reason) = exclusion_index.check_mentioned_items(
                tcx,
                *def,
                *instance,
                TypingEnv::fully_monomorphized(),
            ) {
                state.unsupported.push(ir::Unsupported {
                    def_id: def.local_def_index.as_u32(),
                    path: path.clone(),
                    reason,
                });
            }
        }
    }
    if isolation.is_active() {
        for ((def, path, extracted), instance) in
            state.raw_bodies.iter().zip(&state.raw_instances)
        {
            if extracted.is_external() {
                continue;
            }
            if let Err(reason) = isolation.check_mentioned_items(
                tcx,
                *def,
                *instance,
                TypingEnv::fully_monomorphized(),
                &mut state.isolation_state,
                &mut state.reached_const_roots,
            ) {
                state.unsupported.push(ir::Unsupported {
                    def_id: def.local_def_index.as_u32(),
                    path: path.clone(),
                    reason,
                });
            }
        }
    }
    if tcx.dcx().has_errors().is_some() {
        return Err(Failure::compiler("late compiler diagnostics prohibit capture"));
    }
    if !state.unsupported.is_empty() {
        return Err(Failure::unsupported_items(state.unsupported));
    }
    let captured_def_indices: BTreeSet<u32> = state
        .raw_bodies
        .iter()
        .filter(|(_, _, extracted)| !extracted.is_external())
        .map(|(def, _, _)| def.local_def_index.as_u32())
        .collect();
    let has_foreign_mod_body = state.raw_bodies.iter().any(|(def, _, _)| {
        tcx.opt_local_parent(*def)
            .is_some_and(|parent| tcx.def_kind(parent) == DefKind::ForeignMod)
    });
    ctfe::audit_after_analysis(tcx, stdlib_crate);
    if isolation.is_active() {
        let mut checked_ctfe_locals: HashSet<LocalDefId> = HashSet::new();
        let mut checked_ctfe_instances: HashSet<ty::Instance<'_>> = HashSet::new();
        let mut checked_aux_instances: HashSet<ty::Instance<'_>> = HashSet::new();
        let mut seen_post_promoted = HashSet::new();
        let empty_args = tcx.mk_args(&[]);
        loop {
            let reached_locals = ctfe::check_selected_const_roots_no_pruned_externs(
                tcx,
                &captured_def_indices,
                &state.reached_const_roots,
                &pruned_extern_cnums,
                isolation.forbid_foreign_mod_refs,
            )?;
            let mut newly_added = false;
            for local in reached_locals {
                if !checked_ctfe_locals.insert(local) {
                    continue;
                }
                newly_added = true;
                let local_did = local.to_def_id();
                if matches!(
                    tcx.def_kind(local),
                    DefKind::Impl { .. } | DefKind::Trait | DefKind::TraitAlias
                ) {
                    isolation
                        .check_impl_or_trait_header(
                            tcx,
                            local,
                            true,
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )
                        .map_err(Failure::unsupported)?;
                } else {
                    isolation
                        .check_hir_tree(
                            tcx,
                            local,
                            true,
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )
                        .map_err(Failure::unsupported)?;
                }
                if ctfe::has_ctfe_mir(tcx, local_did) {
                    let ctfe_typing_env = TypingEnv::post_analysis(tcx, local_did);
                    let ctfe_body = tcx.mir_for_ctfe(local_did);
                    isolation
                        .check_mir_body_inner(
                            tcx,
                            ctfe_typing_env,
                            ctfe_body,
                            MirAuditMode::Ctfe,
                            &mut seen_post_promoted,
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )
                        .map_err(Failure::unsupported)?;
                    for (p_idx, p_body) in tcx.promoted_mir(local_did).iter_enumerated() {
                        if seen_post_promoted.insert((local_did, empty_args, p_idx)) {
                            isolation
                                .check_mir_body_inner(
                                    tcx,
                                    ctfe_typing_env,
                                    p_body,
                                    MirAuditMode::Ctfe,
                                    &mut seen_post_promoted,
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                        }
                    }
                } else if matches!(tcx.def_kind(local), DefKind::Closure)
                    && tcx.is_mir_available(local_did)
                {
                    let opt_body = tcx.optimized_mir(local_did);
                    isolation
                        .check_mir_body_inner(
                            tcx,
                            TypingEnv::post_analysis(tcx, local_did),
                            opt_body,
                            MirAuditMode::Auxiliary,
                            &mut seen_post_promoted,
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )
                        .map_err(Failure::unsupported)?;
                }
            }
            let pending_ctfe_insts =
                core::mem::take(&mut state.isolation_state.reached_ctfe_instances);
            for inst in pending_ctfe_insts {
                if !checked_ctfe_instances.insert(inst) {
                    continue;
                }
                newly_added = true;
                let inst_did = inst.def_id();
                isolation
                    .check_def_id(tcx, inst_did, "selected CTFE instance")
                    .map_err(Failure::unsupported)?;
                isolation
                    .check_generic_args_with(
                        tcx,
                        inst.args,
                        "selected CTFE instance args",
                        &mut state.isolation_state,
                        &mut state.reached_const_roots,
                    )
                    .map_err(Failure::unsupported)?;
                isolation
                    .check_instantiated_predicates(
                        tcx,
                        inst_did,
                        inst.args,
                        "selected CTFE instance predicates",
                        &mut state.isolation_state,
                        &mut state.reached_const_roots,
                    )
                    .map_err(Failure::unsupported)?;
                if let Some(local) = inst_did.as_local()
                    && ctfe::has_ctfe_mir(tcx, inst_did)
                {
                    state.reached_const_roots.insert(local);
                    isolation
                        .check_hir_tree(
                            tcx,
                            local,
                            true,
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )
                        .map_err(Failure::unsupported)?;
                    if !inst.args.is_empty() && is_concrete_generic_args(inst.args) {
                        let raw_inst = ty::Instance::new_raw(inst_did, inst.args);
                        let ctfe_body = tcx.mir_for_ctfe(inst_did);
                        let inst_body = raw_inst
                            .try_instantiate_mir_and_normalize_erasing_regions(
                                tcx,
                                TypingEnv::fully_monomorphized(),
                                ty::EarlyBinder::bind(ctfe_body.clone()),
                            )
                            .map_err(|_| {
                                Failure::unsupported(format!(
                                    "failed to instantiate CTFE MIR of `{}`",
                                    tcx.def_path_str_with_args(inst_did, inst.args),
                                ))
                            })?;
                        isolation
                            .check_mir_body_inner(
                                tcx,
                                TypingEnv::fully_monomorphized(),
                                &inst_body,
                                MirAuditMode::Ctfe,
                                &mut seen_post_promoted,
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )
                            .map_err(Failure::unsupported)?;
                        for (p_idx, p_body) in tcx.promoted_mir(inst_did).iter_enumerated() {
                            if seen_post_promoted.insert((inst_did, inst.args, p_idx)) {
                                let inst_p = raw_inst
                                    .try_instantiate_mir_and_normalize_erasing_regions(
                                        tcx,
                                        TypingEnv::fully_monomorphized(),
                                        ty::EarlyBinder::bind(p_body.clone()),
                                    )
                                    .map_err(|_| {
                                        Failure::unsupported(format!(
                                            "failed to instantiate CTFE promoted `{p_idx:?}` of \
                                             `{}`",
                                            tcx.def_path_str_with_args(inst_did, inst.args),
                                        ))
                                    })?;
                                isolation
                                    .check_mir_body_inner(
                                        tcx,
                                        TypingEnv::fully_monomorphized(),
                                        &inst_p,
                                        MirAuditMode::Ctfe,
                                        &mut seen_post_promoted,
                                        &mut state.isolation_state,
                                        &mut state.reached_const_roots,
                                    )
                                    .map_err(Failure::unsupported)?;
                            }
                        }
                    }
                }
            }
            let pending_aux_insts =
                core::mem::take(&mut state.isolation_state.reached_aux_instances);
            for inst in pending_aux_insts {
                if !checked_aux_instances.insert(inst) {
                    continue;
                }
                newly_added = true;
                let inst_did = inst.def_id();
                isolation
                    .check_def_id(tcx, inst_did, "selected auxiliary callable")
                    .map_err(Failure::unsupported)?;
                isolation
                    .check_generic_args_with(
                        tcx,
                        inst.args,
                        "selected auxiliary callable args",
                        &mut state.isolation_state,
                        &mut state.reached_const_roots,
                    )
                    .map_err(Failure::unsupported)?;
                isolation
                    .check_instantiated_predicates(
                        tcx,
                        inst_did,
                        inst.args,
                        "selected auxiliary callable predicates",
                        &mut state.isolation_state,
                        &mut state.reached_const_roots,
                    )
                    .map_err(Failure::unsupported)?;
                if let ty::InstanceKind::DropGlue(_, Some(drop_ty)) = inst.def {
                    isolation
                        .check_drop_ty(
                            tcx,
                            drop_ty,
                            "selected auxiliary drop glue",
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )
                        .map_err(Failure::unsupported)?;
                }
                if let Some(local) = inst_did.as_local() {
                    if stub_index.is_stubbed(local) {
                        isolation
                            .check_stub_signature(
                                tcx,
                                local,
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )
                            .map_err(Failure::unsupported)?;
                        continue;
                    }
                    isolation
                        .check_hir_tree(
                            tcx,
                            local,
                            false,
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )
                        .map_err(Failure::unsupported)?;
                    if tcx.is_mir_available(inst_did)
                        && matches!(
                            inst.def,
                            ty::InstanceKind::Item(_)
                                | ty::InstanceKind::ClosureOnceShim { .. }
                                | ty::InstanceKind::ReifyShim(..)
                                | ty::InstanceKind::VTableShim(_)
                        )
                    {
                        let opt_body = tcx.optimized_mir(inst_did);
                        if !inst.args.is_empty() && is_concrete_generic_args(inst.args) {
                            let raw_inst = ty::Instance::new_raw(inst_did, inst.args);
                            isolation
                                .check_mentioned_items(
                                    tcx,
                                    local,
                                    Some(raw_inst),
                                    TypingEnv::fully_monomorphized(),
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                            let inst_body = raw_inst
                                .try_instantiate_mir_and_normalize_erasing_regions(
                                    tcx,
                                    TypingEnv::fully_monomorphized(),
                                    ty::EarlyBinder::bind(opt_body.clone()),
                                )
                                .map_err(|_| {
                                    Failure::unsupported(format!(
                                        "failed to instantiate auxiliary MIR of `{}`",
                                        tcx.def_path_str_with_args(inst_did, inst.args),
                                    ))
                                })?;
                            isolation
                                .check_mir_body_inner(
                                    tcx,
                                    TypingEnv::fully_monomorphized(),
                                    &inst_body,
                                    MirAuditMode::Auxiliary,
                                    &mut seen_post_promoted,
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                        } else {
                            let aux_typing_env = TypingEnv::post_analysis(tcx, inst_did);
                            isolation
                                .check_mentioned_items(
                                    tcx,
                                    local,
                                    None,
                                    aux_typing_env,
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                            isolation
                                .check_mir_body_inner(
                                    tcx,
                                    aux_typing_env,
                                    opt_body,
                                    MirAuditMode::Auxiliary,
                                    &mut seen_post_promoted,
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                        }
                    }
                }
            }
            if !newly_added {
                break;
            }
        }
    }
    let body_indices = state.body_indices;
    let selected = state.selected;
    let unsupported = state.unsupported;
    let mut bodies = Vec::with_capacity(state.raw_bodies.len());
    let mut extracted_ffi_exports = Vec::new();
    for (def, path, extracted) in state.raw_bodies {
        let instance_indices = extracted
            .instances()
            .iter()
            .map(|instance| {
                state.instance_indices.get(instance).copied().ok_or_else(|| {
                    format!(
                        "resolved body index missing for instance callee `{}`",
                        extract::instance_path(tcx, *instance)
                    )
                })
            })
            .collect::<Result<Vec<_>, String>>();
        let (body, ffi_export) = instance_indices
            .and_then(|indices| extracted.resolve(&body_indices, &indices))
            .map_err(|reason| {
                Failure::unsupported_items(vec![ir::Unsupported {
                    def_id: def.local_def_index.as_u32(),
                    path,
                    reason,
                }])
            })?;
        bodies.push(body);
        if let Some(export) = ffi_export {
            extracted_ffi_exports.push(export);
        }
    }
    // Belt-and-suspenders guard complementing `DefKind::ForeignMod`: refuse
    // any whole-crate, binary, `--stdlib-crate`, or non-opt-in capture carrying
    // native-library link directives in local or pruned-dependency metadata
    // (such as item-less `#[link(name = ...)]` blocks, bundled native archives,
    // or `-l` flags), and refuse opt-in library selected-unit captures whenever
    // any captured/stubbed item reaches a `ForeignMod` declaration. Pure-Rust
    // non-stdlib library selected-unit captures with
    // `--allow-pruned-native-libraries` that remain disjoint from `ForeignMod`
    // items and pruned dependencies prune unreached link directives.
    let has_local_native_libs = !tcx.native_libraries(LOCAL_CRATE).is_empty();
    let pruned_dep_with_native_libs = pruned_extern_cnums
        .iter()
        .copied()
        .find(|&cnum| !tcx.native_libraries(cnum).is_empty());
    if has_local_native_libs
        && (!args.allow_pruned_native_libraries
            || matches!(scope, ir::Scope::Crate { .. })
            || requested_crate_type == ir::CrateType::Bin
            || stdlib_crate.is_some()
            || has_foreign_mod_body)
    {
        return Err(Failure::unsupported("crate-local native libraries are unsupported"));
    }
    if let Some(cnum) = pruned_dep_with_native_libs
        && (!args.allow_pruned_native_libraries
            || matches!(scope, ir::Scope::Crate { .. })
            || requested_crate_type == ir::CrateType::Bin
            || stdlib_crate.is_some())
    {
        return Err(Failure::unsupported(format!(
            "pruned external crate `{}` declares native libraries \
             (pass --allow-pruned-native-libraries to opt in)",
            tcx.crate_name(cnum),
        )));
    }
    for body in &bodies {
        body.collect_enum_ids(&mut admitted_enum_ids);
        body.collect_struct_ids(&mut admitted_struct_ids);
    }
    check_admitted_nominal_collisions(tcx, "enum", &enum_ids, &admitted_enum_ids)?;
    check_admitted_nominal_collisions(tcx, "struct", &struct_ids, &admitted_struct_ids)?;
    collisions.check()?;
    collisions.check_shadowed_external_crates(tcx)?;
    // Synthetic structs (tuples and monomorphized sysroot structs such as
    // non-`usize` ranges lowered to structs) are not crate-local definitions;
    // refuse any key they share with another distinct synthetic struct or with
    // any local struct or enum definition.
    let mut synthetic_structs = Vec::new();
    for body in &bodies {
        body.collect_synthetic_structs(&mut synthetic_structs);
    }
    ir::check_synthetic_struct_ids(
        &synthetic_structs,
        &struct_ids.keys().copied().collect(),
        &enum_ids.keys().copied().collect(),
    )
    .map_err(Failure::unsupported)?;
    // Defense in depth: confirm `rustc`'s logical environment still matches the
    // explicit `--env` map installed in `Callbacks::config`.
    if tcx.sess.opts.logical_env.len() != declared_env.len()
        || !declared_env.iter().all(|(k, v)| tcx.sess.opts.logical_env.get(k) == Some(v))
    {
        return Err(Failure::tool(
            "compiler logical environment diverged from declared --env bindings",
        ));
    }
    // The manifest binds file bytes, explicit flags, and explicitly declared
    // `--env KEY=VALUE` bindings, never ambient environment values. rustc
    // records "Environment variables accessed during the build and their values
    // when they exist"; `env!` and `option_env!` both insert
    // `(var, value.as_ref().ok().copied())`, so undeclared variables—present or
    // absent—are refused here while declared bindings are checked against the
    // exact value rustc observed.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/session.rs#L155-L159
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/env.rs#L54-L55
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_builtin_macros/src/env.rs#L133-L134
    {
        let env_depinfo = tcx.sess.env_depinfo.borrow();
        check_env_depinfo(
            declared_env,
            env_depinfo
                .iter()
                .map(|(var, value)| (var.as_str(), value.as_ref().map(rustc_span::Symbol::as_str))),
        )?;
    }
    let reads = reads.lock().map_err(|_| Failure::tool("input read mutex poisoned"))?;
    // Cross-check rustc's input inventories against the loader instead of
    // assuming that installing a loader intercepted every source dependency.
    // Imported source-map entries describe precompiled dependency source;
    // authenticating that distribution belongs to the host, while local source
    // reads must all have records here. `is_imported` is
    // `self.src.is_none()`, and external crates "will have a `None` value as
    // `self.src`". `FileName` "Differentiates between real files and common
    // virtual files"; `local_path` returns "the path suitable for reading from
    // the file system on the local host, if this information exists."
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L2358-L2361
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L1934-L1936
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L505-L508
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_span/src/lib.rs#L387-L394
    for file in tcx.sess.source_map().files().iter() {
        if file.is_imported() {
            continue;
        }
        let FileName::Real(real) = &file.name else {
            return Err(Failure::unsupported("non-file compiler source input is unsupported"));
        };
        let path = real
            .local_path()
            .ok_or_else(|| Failure::unsupported("source input lacks a local path"))?
            .canonicalize()
            .map_err(Failure::io)?;
        if !reads.files.contains_key(&path) {
            return Err(Failure::unsupported(format!(
                "source input bypassed read recording: {}",
                path.display()
            )));
        }
    }
    // SourceMap alone is insufficient: rustc also records "File paths accessed
    // during the build". Binary include inputs must have the same byte binding
    // as textual source, even when they have no source-map entry.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_session/src/session.rs#L158-L159
    for file in tcx.sess.file_depinfo.borrow().iter() {
        let path = Path::new(file.as_str()).canonicalize().map_err(Failure::io)?;
        if !reads.files.contains_key(&path) {
            return Err(Failure::unsupported(format!(
                "dependency input bypassed read recording: {}",
                path.display()
            )));
        }
    }
    check_current_inputs(&reads)?;
    let source_root = args.source_root.as_deref();
    let crate_root = crate::manifest_path(&args.crate_root, source_root)?;
    let mut declared_source_files: Vec<PathBuf> = args
        .source_file
        .iter()
        .map(|path| crate::manifest_path(path, source_root))
        .collect::<Result<_, _>>()?;
    declared_source_files.sort();
    let source_files = manifest_source_files(&reads, source_root)?;
    let program = ir::Program::try_new_with_options(
        scope.clone(),
        profile.overflow_checks,
        requested_panic,
        has_local_panic_handler,
        bodies,
    )
    .map_err(Failure::unsupported)?;
    // Profile v2 admits `Assert` and `CoreCall` terminators, and Profile v1
    // admits primitive `Assert` terminators. Under `--stdlib-crate` the
    // captured crate defines the language items (the `panic_*` family among
    // them) that give `Assert` and `CoreCall` their behavior, so
    // `check_stdlib_capability` only covers `Assert`-free Profile v1 bodies
    // without runtime overflow checks.
    let has_assert = program.bodies().iter().any(|body| {
        body.blocks()
            .iter()
            .any(|block| matches!(block.terminator, ir::Terminator::Assert { .. }))
    });
    if stdlib_crate.is_some()
        && (program.mir_profile_version() != 1 || profile.overflow_checks || has_assert)
    {
        return Err(Failure::unsupported(
            "--stdlib-crate admits only Profile v1 bodies without \
             overflow checks or Assert terminators",
        ));
    }
    let ffi_exports = crate::ffi_exports::assemble_manifest(
        tcx,
        &args.target,
        profile.pointer_bits,
        extracted_ffi_exports,
    )
    .map_err(Failure::unsupported)?;
    Ok(CaptureArtifacts {
        manifest: ir::Manifest {
            schema_version: ir::SCHEMA_VERSION,
            compiler: ir::Compiler {
                commit: ir::COMPILER_COMMIT,
                version: ir::COMPILER_VERSION,
                sysroot,
                rustc_sha256: verified_compiler.rustc_sha256.clone(),
                driver: verified_compiler.driver.clone(),
            },
            configuration: ir::Configuration {
                crate_root,
                crate_name: args.crate_name.clone(),
                crate_type: requested_crate_type,
                panic: requested_panic,
                edition: args.edition.clone(),
                target: args.target.clone(),
                cfg: args.cfg.clone(),
                env: declared_env.clone(),
                opt_level: profile.opt_level,
                debug_assertions: profile.debug_assertions,
                overflow_checks: profile.overflow_checks,
                mir_preserve_ub: profile.mir_preserve_ub,
                pointer_bits: profile.pointer_bits,
                endian: profile.endian,
                declared_source_files,
                stdlib_crate,
                allowed_unstable_features: args.allow_unstable_feature.clone(),
                observed_unstable_features: observed_features.manifest_unstable,
                incomplete_observed_unstable_features: observed_features.manifest_incomplete,
                stabilized_features_present: observed_features.manifest_stabilized,
                assumed_stubs: stub_index.sorted_paths_with_visible_owners(
                    tcx,
                    &visible_param_owners,
                ),
                allow_foreign_exports: args.allow_foreign_exports,
                externs: declared_externs
                    .iter()
                    .map(|(name, ext)| (name.clone(), ext.sha256.clone()))
                    .collect(),
                pruned_native_libraries: args.allow_pruned_native_libraries
                    && matches!(scope, ir::Scope::SelectedUnit { .. })
                    && requested_crate_type == ir::CrateType::Lib
                    && stdlib_crate.is_none()
                    && (has_local_native_libs || pruned_dep_with_native_libs.is_some()),
            },
            source_files,
            census,
            selected,
            unsupported,
            program,
        },
        ffi_exports,
    })
}
