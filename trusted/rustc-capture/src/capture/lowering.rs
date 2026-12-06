// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    path::{Path, PathBuf},
};

use rustc_hir::{LangItem, def::DefKind};
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::{
    FileName,
    def_id::{CrateNum, LOCAL_CRATE, LocalDefId},
};
use rustc_target::spec::PanicStrategy as RustcPanicStrategy;

use super::{
    driver::{
        Callbacks, CaptureArtifacts, FeaturePolicy, OBSERVED_HOOK, check_allowed_features,
        check_current_inputs, check_env_depinfo, check_no_ambient_builtin_macros,
        check_no_cfg_miri, check_no_custom_allocator, check_stdlib_capability,
        manifest_source_files, validate_allow_features_option, verified_profile_config,
        verify_session_sysroot, verify_sysroot_only_crates,
    },
    isolation::{
        IsolationVisitState, MirAuditMode, SelectedIsolationCheck, is_concrete_generic_args,
        should_enqueue_aux_instance,
    },
    scope::{
        CallableCollisionIndex, ExclusionIndex, MAX_CALLED_INSTANCES, MAX_INSTANTIATION_DEPTH,
        StubIndex, build_exclusion_index, build_stub_index, callable,
        check_admitted_nominal_collisions, check_stub_hir_attrs, required, whole_crate_item,
    },
};
use crate::{DeclaredExtern, Failure, ctfe, extract, identity, ir, mono, tripwires};

pub(super) struct CrateAdmissionConfig<'a> {
    pub(super) expected_overflow_checks: bool,
    pub(super) verified_sysroot: &'a Path,
    pub(super) verified_sysroot_id: identity::DevIno,
    pub(super) target: &'a str,
    pub(super) requested_crate_type: ir::CrateType,
    pub(super) requested_panic: ir::PanicStrategy,
    pub(super) stdlib_crate: Option<ir::StdlibCrate>,
    pub(super) scope: Option<&'a ir::Scope>,
    pub(super) declared_externs: &'a BTreeMap<String, DeclaredExtern>,
    pub(super) feature_policy: FeaturePolicy<'a>,
}

pub(super) struct AdmittedCrate {
    pub(super) profile: super::driver::CheckedProfileConfig,
    pub(super) sysroot: PathBuf,
    pub(super) has_local_panic_handler: bool,
    pub(super) observed_features: super::driver::ObservedFeatures,
    pub(super) pruned_extern_cnums: BTreeSet<CrateNum>,
    pub(super) declared_extern_cnums: BTreeMap<String, CrateNum>,
}

/// Run the crate-level admission guards shared by concrete capture and generic
/// family capture before inspecting or lowering any MIR body.
pub(super) fn verify_crate_admission(
    tcx: TyCtxt<'_>,
    cfg: &CrateAdmissionConfig<'_>,
) -> Result<AdmittedCrate, Failure> {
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
    let profile = verified_profile_config(tcx, cfg.expected_overflow_checks)?;
    let sysroot = verify_session_sysroot(
        tcx.sess.opts.sysroot.path(),
        cfg.verified_sysroot,
        cfg.verified_sysroot_id,
    )?;
    let session_panic = tcx.sess.panic_strategy();
    let panic_matches = match cfg.requested_panic {
        ir::PanicStrategy::Unwind => session_panic == RustcPanicStrategy::Unwind,
        ir::PanicStrategy::Abort => session_panic == RustcPanicStrategy::Abort,
    };
    if !panic_matches {
        return Err(Failure::unsupported(format!(
            "session panic strategy {session_panic:?} disagreed with configured strategy `{}`",
            cfg.requested_panic.as_str()
        )));
    }
    let (pruned_extern_cnums, declared_extern_cnums) = verify_sysroot_only_crates(
        tcx,
        cfg.verified_sysroot,
        cfg.target,
        cfg.requested_crate_type,
        cfg.scope,
        cfg.declared_externs,
    )?;
    validate_allow_features_option(&tcx.sess.opts, cfg.feature_policy).map_err(Failure::tool)?;
    check_no_cfg_miri(tcx.sess.config.iter().map(|(name, _)| name.as_str()))
        .map_err(Failure::unsupported)?;
    if let Some(stdlib_crate) = cfg.stdlib_crate {
        let scope = cfg.scope.ok_or_else(|| {
            Failure::unsupported("--stdlib-crate requires an explicit capture scope")
        })?;
        check_stdlib_capability(tcx, stdlib_crate, cfg.requested_crate_type, scope)?;
    }
    // "Defined lang items can come from the current crate or its dependencies."
    // Admit crate-local `#[panic_handler]` (`LangItem::PanicImpl`) only in
    // `SelectedUnit` scope on binary crates (`CrateType::Executable`); every
    // other crate-local lang item (and any `PanicImpl` in `Scope::Crate` or
    // `CrateType::Lib`) stays refused unless the `--stdlib-crate` capability
    // has passed `check_stdlib_capability` above.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L24-L67
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir/src/lang_items.rs#L289
    let allow_local_panic = cfg.requested_crate_type == ir::CrateType::Bin
        && matches!(cfg.scope, Some(ir::Scope::SelectedUnit { .. }));
    if cfg.stdlib_crate.is_none()
        && let Some((lang_item, _)) = tcx.lang_items().iter().find(|(lang_item, def)| {
            def.is_local() && !(allow_local_panic && matches!(lang_item, LangItem::PanicImpl))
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
    check_no_custom_allocator(tcx, cfg.stdlib_crate, &pruned_extern_cnums)?;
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
        check_allowed_features(tcx, cfg.feature_policy).map_err(Failure::unsupported)?;
    Ok(AdmittedCrate {
        profile,
        sysroot,
        has_local_panic_handler,
        observed_features,
        pruned_extern_cnums,
        declared_extern_cnums,
    })
}

/// Validated crate-level facts returned by [`verify_session_crate_admission`]
/// so direct library callers (`lower_family`, `extract_closed_gen_args`,
/// `parity::extract_concrete_body`) can also run per-body Phase-0 tripwires.
pub(crate) struct SessionCrateAdmission {
    pub(crate) crate_name: String,
    pub(crate) crate_type: ir::CrateType,
    pub(crate) panic: ir::PanicStrategy,
    pub(crate) overflow_checks: bool,
    pub(crate) observed_unstable_features: Vec<String>,
    pub(crate) declared_env: BTreeMap<String, String>,
}

impl SessionCrateAdmission {
    pub(crate) fn as_crate_facts(&self) -> tripwires::CrateFacts<'_> {
        tripwires::CrateFacts {
            crate_name: &self.crate_name,
            crate_type: self.crate_type,
            panic: self.panic,
            overflow_checks: self.overflow_checks,
            observed_unstable_features: &self.observed_unstable_features,
            declared_env: &self.declared_env,
        }
    }
}

/// Validate crate-level admission guards directly from an active `TyCtxt`
/// session for direct public entry points (generic family capture and parity
/// extraction) that run outside the concrete CLI driver.
///
/// Enforces concrete `capture::run` admission parity with zero process-wide
/// sysroot caching and zero self-agreement against unvalidated session flags:
/// - compiler errors, `--extern`/`-L` bans, explicit `--sysroot`, fresh
///   `identity::verify_compiler`, and `verify_session_sysroot`;
/// - explicit single admitted `--crate-type` (`lib`/`rlib` or `bin`) agreeing
///   with `tcx.crate_types()`;
/// - explicit panic strategy (`unwind` or `abort` only —
///   `-Cpanic=immediate-abort` is refused);
/// - `-Coverflow-checks=no` (`expected_overflow_checks = false`, matching
///   `Trusted.MirSemantics.evalTerminatorV2`'s `overflowChecks := false`),
///   `-Copt-level=0`, `-Cdebug-assertions=no`, `-Zmir-preserve-ub`,
///   `-Zmir-opt-level=0`, `-Zallow-features=`, non-incremental compilation
///   (`opts.incremental.is_none()`), fixed MIR-pass and UB-check flags (no
///   `-Zmir-enable-passes`, `-Zinline-mir`, `-Zunsound-mir-opts`, or
///   `-Zub-checks=yes` / `tcx.sess.ub_checks()`), and banned raw `--env-set`
///   (`opts.logical_env` must equal the explicitly configured
///   `session_declared_env`, empty by default);
/// - `verify_sysroot_only_crates`, `check_no_cfg_miri`, crate-local lang-item
///   and custom-allocator checks, and `check_allowed_features`;
/// - Phase-0 crate tripwires (`tripwires::check_crate`), ambient built-in macro
///   checks (`check_no_ambient_builtin_macros`), and full CTFE hook checks +
///   post-analysis audit (`ctfe::verify_session_hooks_installed`,
///   `ctfe::audit_after_analysis`, and `ctfe::check_current_violations`).
pub(crate) fn verify_session_crate_admission(
    tcx: TyCtxt<'_>,
) -> Result<SessionCrateAdmission, String> {
    if tcx.dcx().has_errors().is_some() {
        return Err("compiler diagnostics prohibit capture".into());
    }
    let opts = &tcx.sess.opts;
    if opts.externs.iter().next().is_some() {
        return Err("external crate flags (--extern) are forbidden during capture".into());
    }
    if !opts.search_paths.is_empty() {
        return Err("library search path flags (-L) are forbidden during capture".into());
    }
    let raw_sysroot = opts
        .sysroot
        .explicit
        .as_deref()
        .ok_or_else(|| "explicit --sysroot is required during capture".to_owned())?;
    let target = match &opts.target_triple {
        rustc_target::spec::TargetTuple::TargetTuple(t) if t == "x86_64-unknown-linux-gnu" => {
            t.as_str()
        }
        other => {
            return Err(format!("unsupported target `{other:?}` during capture"));
        }
    };
    let verified_sysroot =
        identity::normalize_logical_sysroot(raw_sysroot).map_err(|err| format!("{err:?}"))?;
    let requested_crate_type = match opts.crate_types.as_slice() {
        [rustc_session::config::CrateType::Rlib] => ir::CrateType::Lib,
        [rustc_session::config::CrateType::Executable] => ir::CrateType::Bin,
        other => {
            return Err(format!(
                "explicit --crate-type=lib or --crate-type=bin is required during capture \
                 (got {other:?})"
            ));
        }
    };
    if tcx.crate_types() != opts.crate_types.as_slice() {
        return Err(format!(
            "effective crate types {:?} disagreed with configured --crate-type {:?}",
            tcx.crate_types(),
            opts.crate_types
        ));
    }
    let session_panic = tcx.sess.panic_strategy();
    let requested_panic = match (opts.cg.panic, session_panic) {
        (Some(RustcPanicStrategy::Abort), RustcPanicStrategy::Abort) => ir::PanicStrategy::Abort,
        (None | Some(RustcPanicStrategy::Unwind), RustcPanicStrategy::Unwind) => {
            ir::PanicStrategy::Unwind
        }
        (opt_panic, sess_panic) => {
            return Err(format!(
                "unsupported panic strategy during capture \
                 (cg.panic={opt_panic:?}, session={sess_panic:?}): \
                 only `unwind` and `abort` are admitted"
            ));
        }
    };
    ctfe::verify_session_hooks_installed(tcx).map_err(|err| format!("{err:?}"))?;
    identity::reject_ambient_loader_env().map_err(|err| format!("{err:?}"))?;
    // Authenticate the compiler and mapped driver once per verified `TyCtxt`
    // session (matching `capture::run`'s per-session cadence). `CTFE_STATE` is
    // wiped on every `override_session_queries` call, so this never crosses
    // sessions, and `verify_crate_admission` still re-verifies sysroot inode
    // identity on every entry.
    let verified_sysroot_id =
        match ctfe::session_verified_sysroot_id(tcx, &verified_sysroot, target) {
            Some(id) => id,
            None => {
                let verified_compiler = identity::verify_compiler(&verified_sysroot, target)
                    .map_err(|err| format!("{err:?}"))?;
                ctfe::record_session_verified_sysroot(
                    tcx,
                    verified_sysroot.clone(),
                    target.to_owned(),
                    verified_compiler.sysroot_id,
                );
                verified_compiler.sysroot_id
            }
        };
    // Family capture emits `Trusted.MirAst.Body` without an `overflowChecks`
    // flag (matching `CallsTermV2.lean`'s `overflowChecks := false` default),
    // so `-Coverflow-checks=yes` must fail closed rather than self-agreeing.
    let no_declared_externs = BTreeMap::new();
    let admitted = verify_crate_admission(
        tcx,
        &CrateAdmissionConfig {
            expected_overflow_checks: false,
            verified_sysroot: &verified_sysroot,
            verified_sysroot_id,
            target,
            requested_crate_type,
            requested_panic,
            stdlib_crate: None,
            scope: None,
            declared_externs: &no_declared_externs,
            feature_policy: FeaturePolicy::Normal(&[]),
        },
    )
    .map_err(|err| format!("{err:?}"))?;
    let declared_env = ctfe::session_declared_env(tcx).map_err(|err| format!("{err:?}"))?;
    if opts.logical_env.len() != declared_env.len()
        || !declared_env.iter().all(|(k, v)| opts.logical_env.get(k) == Some(v))
    {
        return Err(if declared_env.is_empty() {
            "raw compiler --env-set flags are forbidden during capture".into()
        } else {
            "compiler logical_env disagreed with explicitly declared session environment bindings"
                .into()
        });
    }
    let admission = SessionCrateAdmission {
        crate_name: tcx.crate_name(LOCAL_CRATE).to_string(),
        crate_type: requested_crate_type,
        panic: requested_panic,
        overflow_checks: admitted.profile.overflow_checks,
        observed_unstable_features: admitted.observed_features.tripwire_unstable,
        declared_env,
    };
    let crate_facts = admission.as_crate_facts();
    if let Err(reason) = tripwires::check_crate(&crate_facts) {
        return Err(reason);
    }
    if !tcx.native_libraries(LOCAL_CRATE).is_empty() {
        return Err("crate-local native libraries are unsupported".into());
    }
    {
        let env_depinfo = tcx.sess.env_depinfo.borrow();
        check_env_depinfo(
            &admission.declared_env,
            env_depinfo
                .iter()
                .map(|(var, value)| (var.as_str(), value.as_ref().map(rustc_span::Symbol::as_str))),
        )
        .map_err(|err| format!("{err:?}"))?;
    }
    check_no_ambient_builtin_macros(tcx).map_err(|err| format!("{err:?}"))?;
    ctfe::audit_after_analysis(tcx, None);
    ctfe::check_current_violations(None).map_err(|err| format!("{err:?}"))?;
    Ok(admission)
}

/// Re-run the post-extraction CTFE closure and violation check on a direct
/// `TyCtxt` session after MIR/constant extraction has queued any
/// `selected_const_roots` via `ctfe::eval_mir_const_audited`.
pub(crate) fn finalize_session_ctfe_audit(tcx: TyCtxt<'_>) -> Result<(), String> {
    if tcx.dcx().has_errors().is_some() {
        return Err("compiler diagnostics prohibit capture".into());
    }
    ctfe::verify_session_hooks_installed(tcx).map_err(|err| format!("{err:?}"))?;
    ctfe::audit_after_analysis(tcx, None);
    ctfe::finalize_and_check(None).map_err(|err| format!("{err:?}"))?;
    if tcx.dcx().has_errors().is_some() {
        return Err("compiler diagnostics prohibit capture".into());
    }
    Ok(())
}

pub(super) fn collect(tcx: TyCtxt<'_>, ctx: &Callbacks<'_>) -> Result<CaptureArtifacts, Failure> {
    let args = ctx.args;
    let declared_env = ctx.declared_env;
    let declared_externs = ctx.declared_externs;
    let verified_sysroot = ctx.verified_sysroot;
    let verified_compiler = ctx.verified_compiler;
    let scope = ctx.scope;
    let reads = &ctx.reads;
    let requested_crate_type: ir::CrateType = args.crate_type.into();
    let requested_panic: ir::PanicStrategy = args.panic.into();
    let stdlib_crate = args.stdlib_crate.map(ir::StdlibCrate::from);
    let feature_policy = FeaturePolicy::of(args);
    let AdmittedCrate {
        profile,
        sysroot,
        has_local_panic_handler,
        observed_features,
        pruned_extern_cnums,
        declared_extern_cnums,
    } = verify_crate_admission(
        tcx,
        &CrateAdmissionConfig {
            expected_overflow_checks: args.overflow_checks,
            verified_sysroot,
            verified_sysroot_id: verified_compiler.sysroot_id,
            target: &args.target,
            requested_crate_type,
            requested_panic,
            stdlib_crate,
            scope: Some(scope),
            declared_externs,
            feature_policy,
        },
    )?;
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
    let has_local_native_libs = !tcx.native_libraries(LOCAL_CRATE).is_empty();
    let pruned_dep_with_native_libs = pruned_extern_cnums
        .iter()
        .copied()
        .find(|&cnum| !tcx.native_libraries(cnum).is_empty());
    let isolation = SelectedIsolationCheck::new(
        tcx,
        pruned_extern_cnums.clone(),
        declared_externs.keys().cloned().collect(),
        declared_extern_cnums,
        args.allow_pruned_native_libraries
            && matches!(scope, ir::Scope::SelectedUnit { .. })
            && requested_crate_type == ir::CrateType::Lib
            && stdlib_crate.is_none()
            && (has_local_native_libs
                || pruned_dep_with_native_libs.is_some()
                || !declared_externs.is_empty()),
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
                    self.isolation.check_assoc_item_concrete_trait_impl_chain(
                        tcx,
                        instance.def_id(),
                        instance.args,
                        "called generic instance trait impl",
                        &mut self.isolation_state,
                        &mut self.reached_const_roots,
                    )?;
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
                            for &path_did in &resolved.arg_path_defs {
                                isolation.check_traversed_path_def(
                                    tcx,
                                    path_did,
                                    false,
                                    "instantiation argument module/reexport path",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )?;
                            }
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
                            isolation.check_assoc_item_concrete_trait_impl_chain(
                                tcx,
                                resolved.target_local.to_def_id(),
                                resolved.target_args,
                                "instantiation target trait impl",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )?;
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
                            isolation.check_assoc_item_concrete_trait_impl_chain(
                                tcx,
                                resolved.resolved_local.to_def_id(),
                                resolved.instance.args,
                                "instantiation resolved trait impl",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )?;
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
        let mut polymorphic_ctfe_locals: BTreeMap<u32, LocalDefId> = BTreeMap::new();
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
                    let identity_args = ty::GenericArgs::identity_for_item(tcx, local_did);
                    if !is_concrete_generic_args(identity_args) {
                        polymorphic_ctfe_locals.insert(local.local_def_index.as_u32(), local);
                        continue;
                    }
                    let ctfe_typing_env = TypingEnv::post_analysis(tcx, local_did);
                    if matches!(
                        tcx.def_kind(local_did),
                        DefKind::Const { .. }
                            | DefKind::AssocConst { .. }
                            | DefKind::AnonConst
                            | DefKind::InlineConst
                    ) && let Some((triv_val, triv_ty)) = tcx.trivial_const(local_did)
                    {
                        // RUSTC-WORKAROUND(#4503): trivial_const omits MIR.
                        isolation
                            .check_mir_const(
                                tcx,
                                ctfe_typing_env,
                                rustc_middle::mir::Const::Val(triv_val, triv_ty),
                                &mut seen_post_promoted,
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                                "selected trivial CTFE constant",
                            )
                            .map_err(Failure::unsupported)?;
                    } else {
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
                    }
                } else if matches!(tcx.def_kind(local), DefKind::Closure)
                    && tcx.is_mir_available(local_did)
                {
                    // `rustc_hir_analysis::collect::generics_of` appends
                    // synthetic placeholder own-params for closures (kind,
                    // signature, upvars), so concreteness of a CTFE-context
                    // closure is determined by its parent item's generics.
                    let parent_concrete = tcx.generics_of(local_did).parent.is_none_or(|parent| {
                        is_concrete_generic_args(ty::GenericArgs::identity_for_item(tcx, parent))
                    });
                    if !parent_concrete {
                        return Err(Failure::unsupported(format!(
                            "non-concrete closure `{}` in CTFE context cannot be isolated under \
                             --extern pruning",
                            tcx.def_path_str(local_did),
                        )));
                    }
                    let closure_typing_env = TypingEnv::post_analysis(tcx, local_did);
                    isolation
                        .check_mentioned_items(
                            tcx,
                            local,
                            None,
                            closure_typing_env,
                            &mut state.isolation_state,
                            &mut state.reached_const_roots,
                        )
                        .map_err(Failure::unsupported)?;
                    let opt_body = tcx.optimized_mir(local_did);
                    isolation
                        .check_mir_body_inner(
                            tcx,
                            closure_typing_env,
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
                    .check_assoc_item_concrete_trait_impl_chain(
                        tcx,
                        inst_did,
                        inst.args,
                        "selected CTFE instance trait impl",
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
                    if !is_concrete_generic_args(inst.args) {
                        return Err(Failure::unsupported(format!(
                            "non-concrete CTFE instance `{}` cannot be isolated under --extern \
                             pruning",
                            tcx.def_path_str_with_args(inst_did, inst.args),
                        )));
                    }
                    if !inst.args.is_empty() {
                        let raw_inst = ty::Instance::new_raw(inst_did, inst.args);
                        if matches!(
                            tcx.def_kind(inst_did),
                            DefKind::Const { .. }
                                | DefKind::AssocConst { .. }
                                | DefKind::AnonConst
                                | DefKind::InlineConst
                        ) && let Some((triv_val, triv_ty)) = tcx.trivial_const(inst_did)
                        {
                            // RUSTC-WORKAROUND(#4503): trivial_const omits MIR.
                            let inst_const = raw_inst
                                .try_instantiate_mir_and_normalize_erasing_regions(
                                    tcx,
                                    TypingEnv::fully_monomorphized(),
                                    ty::EarlyBinder::bind(rustc_middle::mir::Const::Val(
                                        triv_val, triv_ty,
                                    )),
                                )
                                .map_err(|_| {
                                    Failure::unsupported(format!(
                                        "failed to instantiate trivial CTFE constant `{}`",
                                        tcx.def_path_str_with_args(inst_did, inst.args),
                                    ))
                                })?;
                            isolation
                                .check_mir_const(
                                    tcx,
                                    TypingEnv::fully_monomorphized(),
                                    inst_const,
                                    &mut seen_post_promoted,
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                    "selected instantiated trivial CTFE constant",
                                )
                                .map_err(Failure::unsupported)?;
                        } else {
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
                                                "failed to instantiate CTFE promoted `{p_idx:?}` \
                                                 of `{}`",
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
                    .check_assoc_item_concrete_trait_impl_chain(
                        tcx,
                        inst_did,
                        inst.args,
                        "selected auxiliary callable trait impl",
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
                if !is_concrete_generic_args(inst.args) {
                    return Err(Failure::unsupported(format!(
                        "non-concrete auxiliary instance `{}` cannot be isolated under --extern \
                         pruning",
                        tcx.def_path_str_with_args(inst_did, inst.args),
                    )));
                }
                let mut audit_local_aux_did: Option<LocalDefId> = None;
                match inst.def {
                    ty::InstanceKind::DropGlue(_, Some(drop_ty)) => {
                        isolation
                            .check_drop_ty(
                                tcx,
                                drop_ty,
                                "selected auxiliary drop glue",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )
                            .map_err(Failure::unsupported)?;
                        if let ty::Coroutine(cor_did, cor_args) = *drop_ty.kind()
                            && cor_did.is_local()
                        {
                            state
                                .isolation_state
                                .reached_aux_instances
                                .push(ty::Instance::new_raw(cor_did, cor_args));
                        }
                    }
                    ty::InstanceKind::FnPtrShim(_, fn_ty) => {
                        isolation
                            .check_ty_mentions_with(
                                tcx,
                                fn_ty,
                                "selected auxiliary fn-ptr shim",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )
                            .map_err(Failure::unsupported)?;
                        match *fn_ty.kind() {
                            ty::FnDef(target_did, target_args) => {
                                if !is_concrete_generic_args(target_args) {
                                    return Err(Failure::unsupported(format!(
                                        "non-concrete auxiliary fn-ptr shim target `{}` cannot \
                                         be isolated under --extern pruning",
                                        tcx.def_path_str_with_args(target_did, target_args),
                                    )));
                                }
                                let target_inst = ty::Instance::try_resolve(
                                    tcx,
                                    TypingEnv::fully_monomorphized(),
                                    target_did,
                                    target_args,
                                )
                                .map_err(|_| {
                                    Failure::unsupported(format!(
                                        "failed to resolve auxiliary fn-ptr shim target `{}`",
                                        tcx.def_path_str_with_args(target_did, target_args),
                                    ))
                                })?
                                .ok_or_else(|| {
                                    Failure::unsupported(format!(
                                        "unresolved auxiliary fn-ptr shim target `{}`",
                                        tcx.def_path_str_with_args(target_did, target_args),
                                    ))
                                })?;
                                isolation
                                    .check_def_id(
                                        tcx,
                                        target_inst.def_id(),
                                        "selected auxiliary fn-ptr shim target",
                                    )
                                    .map_err(Failure::unsupported)?;
                                if should_enqueue_aux_instance(tcx, target_inst) {
                                    state
                                        .isolation_state
                                        .reached_aux_instances
                                        .push(target_inst);
                                }
                                if !target_did.is_local() {
                                    isolation
                                        .check_external_callable_traits(
                                            tcx,
                                            target_did,
                                            target_args,
                                            "selected auxiliary fn-ptr shim external target",
                                            &mut state.isolation_state,
                                            &mut state.reached_const_roots,
                                        )
                                        .map_err(Failure::unsupported)?;
                                    for arg_ty in target_args.types() {
                                        isolation
                                            .check_drop_ty(
                                                tcx,
                                                arg_ty,
                                                "selected auxiliary fn-ptr shim drop target",
                                                &mut state.isolation_state,
                                                &mut state.reached_const_roots,
                                            )
                                            .map_err(Failure::unsupported)?;
                                    }
                                }
                            }
                            ty::Closure(closure_did, closure_args)
                            | ty::Coroutine(closure_did, closure_args)
                            | ty::CoroutineClosure(closure_did, closure_args) => {
                                if !is_concrete_generic_args(closure_args) {
                                    return Err(Failure::unsupported(format!(
                                        "non-concrete auxiliary fn-ptr shim closure `{}` cannot \
                                         be isolated under --extern pruning",
                                        tcx.def_path_str(closure_did),
                                    )));
                                }
                                if closure_did.is_local() {
                                    state
                                        .isolation_state
                                        .reached_aux_instances
                                        .push(ty::Instance::new_raw(closure_did, closure_args));
                                }
                            }
                            _ => {
                                return Err(Failure::unsupported(format!(
                                    "unsupported auxiliary fn-ptr shim target `{fn_ty}` cannot \
                                     be isolated under --extern pruning"
                                )));
                            }
                        }
                    }
                    ty::InstanceKind::CloneShim(_, clone_ty) => {
                        isolation
                            .check_ty_mentions_with(
                                tcx,
                                clone_ty,
                                "selected auxiliary clone shim",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )
                            .map_err(Failure::unsupported)?;
                        if let Some(clone_trait) = tcx.lang_items().clone_trait() {
                            isolation
                                .collect_callable_trait_impl_methods(
                                    tcx,
                                    ty::TraitRef::new(tcx, clone_trait, [clone_ty]),
                                    0,
                                    "selected auxiliary clone shim",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                        }
                    }
                    ty::InstanceKind::ClosureOnceShim { .. } => {
                        if let Some(self_ty) = inst.args.types().next()
                            && let ty::Closure(closure_did, closure_args)
                            | ty::Coroutine(closure_did, closure_args)
                            | ty::CoroutineClosure(closure_did, closure_args) = *self_ty.kind()
                            && closure_did.is_local()
                        {
                            state
                                .isolation_state
                                .reached_aux_instances
                                .push(ty::Instance::new_raw(closure_did, closure_args));
                        }
                        if is_concrete_generic_args(inst.args) {
                            isolation
                                .check_external_callable_traits(
                                    tcx,
                                    inst_did,
                                    inst.args,
                                    "selected auxiliary closure-once shim",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                        }
                    }
                    ty::InstanceKind::ConstructCoroutineInClosureShim {
                        coroutine_closure_def_id,
                        ..
                    } => {
                        if let Some(local) = coroutine_closure_def_id.as_local() {
                            audit_local_aux_did = Some(local);
                        }
                    }
                    ty::InstanceKind::ThreadLocalShim(did) => {
                        if let Some(local) = did.as_local() {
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
                        }
                    }
                    ty::InstanceKind::FutureDropPollShim(_, proxy_ty, impl_ty) => {
                        for ty in [proxy_ty, impl_ty] {
                            isolation
                                .check_drop_ty(
                                    tcx,
                                    ty,
                                    "selected auxiliary async drop poll shim",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                        }
                    }
                    ty::InstanceKind::AsyncDropGlueCtorShim(_, ty)
                    | ty::InstanceKind::AsyncDropGlue(_, ty) => {
                        isolation
                            .check_drop_ty(
                                tcx,
                                ty,
                                "selected auxiliary async drop glue",
                                &mut state.isolation_state,
                                &mut state.reached_const_roots,
                            )
                            .map_err(Failure::unsupported)?;
                    }
                    ty::InstanceKind::VTableShim(did) | ty::InstanceKind::ReifyShim(did, _) => {
                        if !is_concrete_generic_args(inst.args) {
                            return Err(Failure::unsupported(format!(
                                "non-concrete vtable/reify shim `{}` cannot be isolated under \
                                 --extern pruning",
                                tcx.def_path_str_with_args(did, inst.args),
                            )));
                        }
                        match ty::Instance::try_resolve(
                            tcx,
                            TypingEnv::fully_monomorphized(),
                            did,
                            inst.args,
                        ) {
                            Ok(Some(resolved)) => {
                                isolation
                                    .check_def_id(
                                        tcx,
                                        resolved.def_id(),
                                        "selected auxiliary resolved vtable/reify shim",
                                    )
                                    .map_err(Failure::unsupported)?;
                                isolation
                                    .check_generic_args_with(
                                        tcx,
                                        resolved.args,
                                        "selected auxiliary resolved vtable/reify shim args",
                                        &mut state.isolation_state,
                                        &mut state.reached_const_roots,
                                    )
                                    .map_err(Failure::unsupported)?;
                                if resolved != inst && should_enqueue_aux_instance(tcx, resolved) {
                                    state.isolation_state.reached_aux_instances.push(resolved);
                                }
                            }
                            Ok(None) | Err(_) => {
                                return Err(Failure::unsupported(format!(
                                    "unresolved vtable/reify shim `{}` cannot be isolated under \
                                     --extern pruning",
                                    tcx.def_path_str_with_args(did, inst.args),
                                )));
                            }
                        }
                        if let Some(local) = did.as_local() {
                            audit_local_aux_did = Some(local);
                        } else {
                            isolation
                                .check_external_callable_traits(
                                    tcx,
                                    did,
                                    inst.args,
                                    "selected auxiliary vtable/reify shim",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                            for drop_ty in inst.args.types() {
                                isolation
                                    .check_drop_ty(
                                        tcx,
                                        drop_ty,
                                        "selected auxiliary shim drop arg",
                                        &mut state.isolation_state,
                                        &mut state.reached_const_roots,
                                    )
                                    .map_err(Failure::unsupported)?;
                            }
                        }
                    }
                    ty::InstanceKind::Item(did) => {
                        if let Some(local) = did.as_local() {
                            audit_local_aux_did = Some(local);
                        } else {
                            for drop_ty in inst.args.types() {
                                isolation
                                    .check_drop_ty(
                                        tcx,
                                        drop_ty,
                                        "selected auxiliary external item drop arg",
                                        &mut state.isolation_state,
                                        &mut state.reached_const_roots,
                                    )
                                    .map_err(Failure::unsupported)?;
                            }
                            isolation
                                .check_external_callable_traits(
                                    tcx,
                                    did,
                                    inst.args,
                                    "selected auxiliary external item",
                                    &mut state.isolation_state,
                                    &mut state.reached_const_roots,
                                )
                                .map_err(Failure::unsupported)?;
                        }
                    }
                    ty::InstanceKind::DropGlue(_, None)
                    | ty::InstanceKind::FnPtrAddrShim(..)
                    | ty::InstanceKind::Intrinsic(_)
                    | ty::InstanceKind::Virtual(..) => {}
                }
                if let Some(local) = audit_local_aux_did {
                    let local_did = local.to_def_id();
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
                    if !matches!(tcx.def_kind(local), DefKind::Ctor(..))
                        && tcx.is_mir_available(local_did)
                    {
                        let opt_body = tcx.optimized_mir(local_did);
                        if !is_concrete_generic_args(inst.args) {
                            return Err(Failure::unsupported(format!(
                                "non-concrete auxiliary instance `{}` cannot be isolated under \
                                 --extern pruning",
                                tcx.def_path_str_with_args(local_did, inst.args),
                            )));
                        }
                        if !inst.args.is_empty() {
                            let raw_inst = ty::Instance::new_raw(local_did, inst.args);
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
                                        tcx.def_path_str_with_args(local_did, inst.args),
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
                            let identity_args = ty::GenericArgs::identity_for_item(tcx, local_did);
                            if !is_concrete_generic_args(identity_args) {
                                return Err(Failure::unsupported(format!(
                                    "non-concrete auxiliary body `{}` without concrete generic \
                                     arguments cannot be isolated under --extern pruning",
                                    tcx.def_path_str(local_did),
                                )));
                            }
                            let aux_typing_env = TypingEnv::post_analysis(tcx, local_did);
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
        if let Some(local) = state.isolation_state.uninstantiated_poly_ctfe_locals.values().next() {
            return Err(Failure::unsupported(format!(
                "polymorphic CTFE body `{}` referenced without concrete generic arguments cannot \
                 be isolated under --extern pruning",
                tcx.def_path_str(local.to_def_id()),
            )));
        }
        for (_, local) in polymorphic_ctfe_locals {
            let local_did = local.to_def_id();
            if !checked_ctfe_instances.iter().any(|inst| inst.def_id() == local_did) {
                return Err(Failure::unsupported(format!(
                    "polymorphic CTFE body `{}` without concrete generic arguments cannot be \
                     isolated under --extern pruning",
                    tcx.def_path_str(local_did),
                )));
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
            || stdlib_crate.is_some()
            || has_foreign_mod_body)
    {
        return Err(Failure::unsupported(format!(
            "pruned external crate `{}` declares native libraries \
             (pass --allow-pruned-native-libraries to opt in)",
            tcx.crate_name(cnum),
        )));
    }
    if args.allow_pruned_native_libraries
        && !declared_externs.is_empty()
        && has_foreign_mod_body
    {
        return Err(Failure::unsupported(
            "ForeignMod declarations are unsupported under --allow-pruned-native-libraries \
             with --extern crates",
        ));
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
