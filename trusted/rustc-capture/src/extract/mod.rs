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

mod calls;
mod closures;
mod drops;
mod generics;
mod places;
mod rvalues;
mod types;

#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};

use rustc_abi::ExternAbi;
use rustc_hir::attrs::{InlineAttr, OptimizeAttr};
use rustc_middle::middle::codegen_fn_attrs::{
    CodegenFnAttrFlags, CodegenFnAttrs, SanitizerFnAttrs,
};
use rustc_middle::mir::{self, MirPhase, RuntimePhase};
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypingEnv};
use rustc_span::def_id::{DefId, LocalDefId};

use crate::ir;

pub(crate) use calls::{
    check_non_null_rvalue, core_def_path, core_or_alloc_def_path, is_core_range,
    is_global_allocator, is_nonnull_ptr_ty, sysroot_core_crate,
};
pub(crate) use closures::check_static_closure_def;
pub(crate) use generics::{
    alpha_callable_owner_tag, alpha_normalized_def_paths, canonical_def_path,
    canonical_def_path_with_args, find_shadowed_impl_header_component,
    find_shadowed_local_def_in_args, instance_path, is_uninstantiated_callable,
    local_def_shadowed_external_crate, shadowed_external_crate_prefix, untrimmed_visible_def_path,
};
pub(crate) use places::check_nested_mut_ref_copies;
pub(crate) use rvalues::{decode_rodata_ref_lit, read_rodata_scalar_from_alloc};
pub(crate) use types::ty_nested;
pub use types::{enum_id, struct_id, ty};

use calls::{collect_block_callees, compute_panic_format_erasure, terminator};
use generics::{instance_identity, item_identity};
use places::{collect_mir_fake_ptr_metadata_locals, mentioned_locals, promote_box_as_ref};
use rvalues::{eval_required_consts, statement};

pub type Result<T> = std::result::Result<T, String>;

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
    /// `eq` item `eq_callee` ([`calls::default_partial_eq_ne`]).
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
        if self.is_external {
            if !self.blocks.is_empty() {
                return Err("external stub body must not contain basic blocks".into());
            }
            return ir::Body::try_new_external_stub_with_abi(
                self.arg_count,
                self.is_unsafe,
                self.local_tys,
                self.identity,
                self.abi,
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
        let body = ir::Body::try_new_with_callees_and_abi(
            self.arg_count,
            self.is_unsafe,
            self.local_tys,
            blocks,
            self.identity,
            self.callees,
            self.abi,
        )?;
        Ok((body, self.ffi_export))
    }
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

fn admitted_abi_kind<'tcx>(
    tcx: TyCtxt<'tcx>,
    signature: ty::FnSig<'tcx>,
    allow_foreign: bool,
) -> Result<ir::AbiKind> {
    if !allow_foreign {
        if signature.abi() != ExternAbi::Rust || signature.c_variadic() {
            return Err("only non-variadic Rust ABI functions are admitted".into());
        }
    } else if signature.c_variadic() {
        return Err("C-variadic functions are unsupported".into());
    }
    match signature.abi() {
        ExternAbi::Rust => Ok(ir::AbiKind::Rust),
        ExternAbi::C { unwind: false } => Ok(ir::AbiKind::C { unwind: false }),
        ExternAbi::System { unwind: false }
            if tcx.sess.target.os == rustc_target::spec::Os::Linux =>
        {
            Ok(ir::AbiKind::System { unwind: false })
        }
        other => Err(format!(
            "ABI {other:?} is unsupported: only non-variadic Rust and \
             non-unwinding `extern \"C\"` / `extern \"system\"` (Linux) \
             functions are admitted"
        )),
    }
}

/// Extract only the signature (`is_external = true`, `blocks = []`) of an
/// explicitly stubbed `Fn`, `AssocFn`, or `ForeignMod` `extern "Rust"`,
/// non-unwinding `extern "C"`, or Linux `extern "system"` function item.
///
/// Fails closed on intrinsics, non-lifetime generics, predicates that are not
/// closed ([`crate::mono::check_closed_definition_bounds`]), variadic or
/// unmodeled ABIs, unmodeled codegen attributes (admitting
/// `#[target_feature]`), and any parameter or return type outside the modeled
/// Profile v2 fragment.
pub(crate) fn extract_stub_body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    features: crate::capture::FeaturePolicy<'_>,
) -> Result<ExtractedBody<'tcx>> {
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
        cur_gen = gens.parent;
    }
    crate::mono::check_closed_definition_bounds(tcx, def.to_def_id())?;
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
    let abi = admitted_abi_kind(tcx, signature, true)?;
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
        abi,
        local_callees: Vec::new(),
        instances: Vec::new(),
        callees: BTreeSet::new(),
        ffi_export: None,
    };
    let _ = extracted.clone().resolve(&BTreeMap::new(), &[])?;
    Ok(extracted)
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
) -> Result<ExtractedBody<'tcx>> {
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
) -> Result<ExtractedBody<'tcx>> {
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
) -> Result<ExtractedBody<'tcx>> {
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
        // A static closure body has the untupled signature that its lowered
        // calls use ([`closures::closure_call`]); its synthetic generic
        // parameters are fixed by its non-generic parent.
        None if tcx.def_kind(def) == rustc_hir::def::DefKind::Closure => (
            closures::closure_body_signature(tcx, def, body, typing_env)?,
            item_identity(tcx, def.to_def_id()),
        ),
        None => {
            // Admit uninstantiated bodies whose own and parent generics are
            // all `GenericParamDefKind::Lifetime` (of `Lifetime`, `Type`, and
            // `Const`) and whose predicates (`predicates_of` returns "the
            // (elaborated) *predicates* of the definition ... that must be
            // proven true at usage sites") are closed facts
            // ([`crate::mono::check_closed_definition_bounds`]). Walking
            // `parent` covers impl and trait parameters, including a trait's
            // implicit `Self` (a `Type` parameter). Lifetime parameters select
            // no runtime value or layout: [`ty`] ignores the region of
            // `ty::Ref`, so every instantiation of such a body captures to the
            // same IR. Other bounds (including `'a: 'b`) are refused because
            // they would be unrecorded entry assumptions.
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
                cur_gen = gens.parent;
            }
            crate::mono::check_closed_definition_bounds(tcx, def.to_def_id())?;
            // With non-lifetime generics refused and bounds closed, the
            // identity instantiation is the only one. Normalize projections and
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
    let abi = admitted_abi_kind(tcx, signature, allow_foreign_exports)?;
    closures::check_closure_escapes(tcx, def, body)?;
    // Codegen attributes can make calls execute another definition or add
    // entry and link-time obligations that the signature does not record.
    // Foreign-ABI export definitions additionally admit `#[no_mangle]` and
    // `#[export_name = ...]` (recorded in `ffi_exports.json`), while refusing
    // `#[track_caller]` (whose implicit caller-location ABI parameter C callers
    // do not supply) and keeping every other codegen attribute refused.
    codegen_attrs_for_def_with_options(tcx, def.to_def_id(), abi.is_rust(), false, !abi.is_rust())?;
    // A cleanup block "lies on an unwind path", and "Unwind blocks must only
    // branch to other unwind blocks." Under `-Cpanic=unwind` or on non-Rust
    // ABIs (`!abi.is_rust()`), refuse every cleanup block before translating
    // locals (preserving diagnostic precedence when a droppable local also has
    // an unsupported type). Under `-Cpanic=abort` for Rust-ABI bodies
    // (`PanicStrategy::Abort`), non-foreign Rust/sysroot calls, `Assert`s, and
    // `Drop`s cannot unwind (`fn_can_unwind` returns `false`), so after
    // verifying that no normal edge enters any cleanup block
    // ([`drops::validate_dead_cleanup_blocks`]), cleanup blocks are erased to
    // empty `Terminator::Unsupported` blocks while preserving all basic-block
    // indices, and `UnwindAction::Cleanup(_)` edges targeting them lower to
    // `ir::UnwindAction::Unreachable`.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L1337-L1341
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_target/src/spec/mod.rs#L821-L825
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/layout.rs#L1236-L1297
    let elide_dead_cleanup_blocks =
        abi.is_rust() && tcx.sess.panic_strategy() == rustc_target::spec::PanicStrategy::Abort;
    let erased_cleanup_blocks = if elide_dead_cleanup_blocks {
        Some(drops::validate_dead_cleanup_blocks(&body.basic_blocks)?)
    } else {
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
        None
    };
    let erased_cleanup_slice = erased_cleanup_blocks.as_deref();
    // Preserve all compiler local indices and block indices, including unused
    // locals and unreachable blocks. The compiler places arguments "Starting
    // at local 1" and block references index its basic-block vector. Filtering
    // or renumbering would change the subject and require a separate proof.
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L207-L209
    // https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L235-L251
    // A dead local whose type the model cannot express is kept with type `()`
    // ([`ir::dead_local_ty`]), so it does not refuse the body. For
    // unconditionally diverging panic-formatting tails and `-Cpanic=abort`
    // dead cleanup blocks ([`compute_panic_format_erasure`]), erased blocks
    // keep their indices as empty `Terminator::Unsupported` blocks and
    // erased-only locals keep their indices retyped to `()` (with remaining
    // live-block storage markers lowered to `Nop`), which is sound because
    // erased blocks fault `.unsupported` if reachable and erased locals have
    // no non-storage use outside them. Under `-Cpanic=abort`, erased blocks
    // leading to an admitted literal-message panic instead become empty
    // `PanicAbort` blocks, and the `!` locals they write keep type `!`.
    let panic_erasure =
        compute_panic_format_erasure(tcx, typing_env, body, erased_cleanup_slice)?;
    check_nested_mut_ref_copies(body, &panic_erasure.erased_blocks)?;
    let mentioned = mentioned_locals(body, &panic_erasure);
    let mut local_tys = body
        .local_decls
        .iter_enumerated()
        .map(|(local, decl)| {
            let idx = local.as_usize();
            if panic_erasure.never_locals[idx] {
                Ok(ir::Ty::Never)
            } else if panic_erasure.erased_locals[idx] {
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
    let mut closure_temps = closures::ClosureTemps::new(local_tys.len());
    let mut blocks = body
        .basic_blocks
        .iter_enumerated()
        .map(|(id, block)| {
            if panic_erasure.erased_blocks[id.as_usize()] {
                let abort = panic_erasure.abort_terminators[id.as_usize()].clone();
                return Ok((
                    Vec::new(),
                    RawTerminator::Resolved(abort.unwrap_or(ir::Terminator::Unsupported)),
                ));
            }
            collect_block_callees(tcx, typing_env, body, block, &mut callees);
            let mut statements = block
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
            let terminator = terminator(
                tcx,
                typing_env,
                body,
                &term.kind,
                &mut instances,
                erased_cleanup_slice,
                &mut closure_temps,
            )
            .map_err(|error| format!("{id:?} terminator: {error}"))?;
            // Untupled closure arguments are moved into their appended locals
            // just before the call ([`closures::ClosureTemps`]).
            statements.extend(closure_temps.take_prelude());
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
    local_tys.extend(closure_temps.into_tys());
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
    Ok(extracted)
}
