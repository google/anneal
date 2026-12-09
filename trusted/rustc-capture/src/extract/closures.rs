// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Capture-time lowering of static, non-escaping closures to existing IR.
//!
//! A closure expression has a unique, unnameable type whose value holds only
//! its captured variables (upvars), and calling it runs the one body that
//! the closure's definition owns. When every call of a closure resolves at
//! compile time to that body, and the closure value never leaves the
//! locals of the body that builds it, the closure needs no new IR:
//!
//! - its type lowers to a synthetic struct of its upvar types, with
//!   `rustc`'s verified layout ([`closure_ty`]);
//! - building it lowers to a struct aggregate of the upvar operands
//!   ([`closure_aggregate`]);
//! - each `Fn::call`, `FnMut::call_mut`, or `FnOnce::call_once` call whose
//!   `Self` type is the closure lowers to a direct call of the closure body,
//!   with the tupled argument untupled exactly as `rustc` and Miri do for
//!   the `rust-call` ABI ([`closure_call`]);
//! - the closure body is captured as an ordinary callee whose signature is
//!   the untupled one ([`closure_body_signature`]).
//!
//! Every other closure use fails closed ([`check_closure_escapes`]).

use rustc_abi::{ExternAbi, FieldIdx, FieldsShape, Variants};
use rustc_hir::def::DefKind;
use rustc_middle::{
    middle::codegen_fn_attrs::CodegenFnAttrFlags,
    mir,
    ty::{self, TyCtxt, TypeVisitableExt, TypingEnv},
};
use rustc_span::def_id::{DefId, LocalDefId};

use super::{
    Result,
    generics::{is_uninstantiated_callable, item_identity},
    places::place,
    rvalues::operand,
    types::{RecVisit, ty_in},
};
use crate::ir;

/// The number of synthetic type parameters that `generics_of` gives a
/// closure: "The args are: closure_kind, closure_signature, upvars."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_hir_analysis/src/collect/generics_of.rs#L322-L346
const CLOSURE_SYNTHETIC_PARAMS: usize = 3;

/// Whether `t` mentions a closure type anywhere, including inside references,
/// aggregates, and generic arguments.
pub(super) fn mentions_closure(t: ty::Ty<'_>) -> bool {
    t.walk().any(|arg| arg.as_type().is_some_and(|inner| matches!(inner.kind(), ty::Closure(..))))
}

/// Admit `def` as a static closure: a plain (non-coroutine) closure defined
/// in the local crate, nested only in other such closures inside a
/// crate-local function or method that [`is_uninstantiated_callable`]
/// admits (no non-lifetime generics and no predicates), and without
/// `#[track_caller]`.
///
/// `generics_of` gives a closure its parent's parameters plus exactly
/// [`CLOSURE_SYNTHETIC_PARAMS`] synthetic type parameters, whose arguments are
/// fixed by type checking; with a non-generic parent the closure therefore
/// has exactly one type, and its MIR body exactly one instantiation. A
/// closure inside a constant, static, or generic function is refused.
pub(crate) fn check_static_closure_def(tcx: TyCtxt<'_>, def: DefId) -> Result<LocalDefId> {
    let path = super::generics::canonical_def_path(tcx, def);
    let Some(local) = def.as_local() else {
        return Err(format!("closure `{path}` is defined outside the local crate"));
    };
    let mut cur = local;
    loop {
        if tcx.def_kind(cur) != DefKind::Closure
            || tcx.is_coroutine(cur.to_def_id())
            || !matches!(
                tcx.type_of(cur).instantiate_identity().skip_norm_wip().kind(),
                ty::Closure(..)
            )
        {
            return Err(format!("`{path}` is not a plain closure"));
        }
        let gens = tcx.generics_of(cur);
        if gens.own_params.len() != CLOSURE_SYNTHETIC_PARAMS
            || gens
                .own_params
                .iter()
                .any(|param| !matches!(param.kind, ty::GenericParamDefKind::Type { .. }))
            || !tcx.predicates_of(cur).predicates.is_empty()
        {
            return Err(format!("closure `{path}` has unexpected generics"));
        }
        let parent = tcx.local_parent(cur);
        match tcx.def_kind(parent) {
            DefKind::Closure => cur = parent,
            DefKind::Fn | DefKind::AssocFn => {
                if !is_uninstantiated_callable(tcx, parent.to_def_id()) {
                    return Err(format!(
                        "closures in generic functions (`{path}`) are unsupported"
                    ));
                }
                break;
            }
            other => {
                return Err(format!(
                    "closures outside functions (`{path}` in a {other:?}) are unsupported"
                ));
            }
        }
    }
    if tcx.codegen_fn_attrs(def).flags.contains(CodegenFnAttrFlags::TRACK_CALLER) {
        return Err(format!("#[track_caller] closure `{path}` is unsupported"));
    }
    Ok(local)
}

/// Translate the closure type `t` (`ty::Closure(def, args)`) to a synthetic
/// struct of its upvar types.
///
/// `rustc` lays a closure out as a `repr(Rust)` struct of its upvars
/// (`univariant(upvar_tys, StructKind::AlwaysSized)`), and
/// `FieldsShape::Arbitrary` stores "Offsets for the first byte of each field,
/// ordered to match the source definition order". Field `k` of the struct is
/// therefore upvar `k`, which the closure body reads as `(*_1).k` (or
/// `_1.k` for a by-value environment). Size, alignment, and offsets come
/// from `tcx.layout_of`, and each upvar's model layout must agree with
/// `rustc`'s. Upvars must be owned data ([`ir::StructTy::try_new_synthetic`]),
/// so by-reference captures are refused, as are closures that capture other
/// closures and closures with drop glue.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/layout.rs#L565
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_abi/src/lib.rs#L1663-L1667
pub(super) fn closure_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    t: ty::Ty<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
    visiting: &mut Vec<RecVisit>,
) -> Result<ir::Ty> {
    check_static_closure_def(tcx, def)?;
    if t.has_non_region_param() || t.has_non_region_infer() || t.references_error() {
        return Err(format!("generic or erroneous closure type {t:?} is unsupported"));
    }
    let closure_args = args.as_closure();
    if closure_args.kind_ty().to_opt_closure_kind().is_none() {
        return Err(format!("closure type {t:?} has no inferred kind"));
    }
    let typing_env = TypingEnv::fully_monomorphized();
    // The model has no drop glue for closures; a closure that owns a value
    // with drop glue (such as a captured `Vec`) stays refused.
    if t.needs_drop(tcx, typing_env) {
        return Err(format!("closures with drop glue are unsupported: {t:?}"));
    }
    let layout = tcx
        .layout_of(typing_env.as_query_input(t))
        .map_err(|err| format!("failed to compute closure layout for {t:?}: {err}"))?;
    if layout.is_uninhabited() {
        return Err(format!("uninhabited closures are unsupported: {t:?}"));
    }
    if !matches!(layout.variants, Variants::Single { index } if index.as_usize() == 0) {
        return Err(format!("unexpected closure variant layout: {t:?}"));
    }
    let FieldsShape::Arbitrary { offsets, .. } = &layout.fields else {
        return Err(format!("unexpected closure field layout: {t:?}"));
    };
    let upvars = closure_args.upvar_tys();
    if offsets.len() != upvars.len() {
        return Err(format!("closure layout field count disagrees with {t:?}"));
    }
    let mut fields = Vec::with_capacity(upvars.len());
    let mut field_offsets = Vec::with_capacity(upvars.len());
    for (index, upvar) in upvars.iter().enumerate() {
        if mentions_closure(upvar) {
            return Err(format!("closures capturing closures are unsupported: {t:?}"));
        }
        let field_ty = ty_in(tcx, upvar, visiting)?;
        if !field_ty.is_owned_data() {
            return Err(format!(
                "closure upvar {index} of type {upvar:?} is not owned data (by-reference \
                 captures are unsupported): {t:?}"
            ));
        }
        let (field_size, field_align_log2) = field_ty
            .v2_layout()
            .ok_or_else(|| format!("closure upvar {index} in {t:?} lacks layout"))?;
        let upvar_layout = tcx
            .layout_of(typing_env.as_query_input(upvar))
            .map_err(|err| format!("failed to compute layout for {upvar:?}: {err}"))?;
        if upvar_layout.size.bytes() != field_size as u64
            || upvar_layout.align.abi.bytes().trailing_zeros() != field_align_log2
        {
            return Err(format!(
                "closure upvar {index} model layout disagrees with rustc in {t:?}"
            ));
        }
        let offset = usize::try_from(offsets[FieldIdx::from_usize(index)].bytes())
            .map_err(|_| format!("closure upvar offset overflows usize in {t:?}"))?;
        fields.push(field_ty);
        field_offsets.push(offset);
    }
    let size = usize::try_from(layout.size.bytes())
        .map_err(|_| format!("closure size overflows usize in {t:?}"))?;
    let align_log2 = layout.align.abi.bytes().trailing_zeros();
    let key = format!("anneal:closure:v1:{}", item_identity(tcx, def));
    let sty = ir::StructTy::try_new_synthetic(key, size, align_log2, field_offsets, fields)
        .map_err(|reason| format!("{reason}: {t:?}"))?;
    Ok(ir::Ty::Struct(sty))
}

/// Translate `Rvalue::Aggregate(AggregateKind::Closure(def, args), upvars)`
/// to the struct aggregate of [`closure_ty`], whose operands are the upvar
/// values in field order.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1546-L1563
pub(super) fn closure_aggregate<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    def: DefId,
    args: ty::GenericArgsRef<'tcx>,
    ops: &[mir::Operand<'tcx>],
) -> Result<ir::Rvalue> {
    let closure_raw = ty::Ty::new_closure(tcx, def, args);
    let struct_ir = super::types::ty(tcx, closure_raw)?;
    let ir::Ty::Struct(sty) = &struct_ir else {
        return Err(format!("closure {closure_raw:?} did not lower to a struct"));
    };
    if sty.fields().len() != ops.len() {
        return Err(format!("closure aggregate operand count disagrees with {closure_raw:?}"));
    }
    // `closure_ty` has refused upvar types that mention a closure, so no
    // operand here holds one.
    let fields = ops.iter().map(|op| operand(tcx, typing_env, op)).collect::<Result<Vec<_>>>()?;
    Ok(ir::Rvalue::AggregateStruct { ty: struct_ir, fields })
}

/// A call of a static closure's body: the closure definition and the
/// untupled argument list (environment first).
pub(super) struct ClosureCall {
    pub(super) callee: LocalDefId,
    pub(super) args: Vec<ir::Operand>,
}

/// Locals appended after a MIR body's own locals to hold untupled closure
/// arguments, and the assignments to them that must run before the call
/// that is being lowered.
///
/// A captured `Call` takes only unprojected locals and constants as operands
/// (`Trusted.MirSemantics.moveDefinitelyDisjoint`), so the field operand
/// `move t.k` of an untupled argument is first moved into a fresh local
/// `_m`, which the call then moves. The fresh locals have no storage
/// markers, so they are live for the whole call frame, like `rustc`'s own
/// always-live temporaries (`always_storage_live_locals`), and the original
/// locals keep their indices.
pub(super) struct ClosureTemps {
    first: usize,
    tys: Vec<ir::Ty>,
    prelude: Vec<ir::Statement>,
}

impl ClosureTemps {
    /// No temporaries yet, for a body with `first` locals.
    pub(super) fn new(first: usize) -> Self {
        Self { first, tys: Vec::new(), prelude: Vec::new() }
    }

    /// Append a local of type `ty` assigned from `value` just before the call
    /// being lowered, and return its index.
    fn push(&mut self, ty: ir::Ty, value: ir::Operand) -> Result<u32> {
        let local = u32::try_from(self.first + self.tys.len())
            .map_err(|_| "too many locals for untupled closure arguments".to_owned())?;
        self.tys.push(ty);
        self.prelude.push(ir::Statement::Assign {
            local,
            value: ir::Rvalue::Use { operand: value, with_retag: false },
        });
        Ok(local)
    }

    /// The assignments to append to the block whose call was just lowered.
    pub(super) fn take_prelude(&mut self) -> Vec<ir::Statement> {
        std::mem::take(&mut self.prelude)
    }

    /// The types of the appended locals, in index order.
    pub(super) fn into_tys(self) -> Vec<ir::Ty> {
        self.tys
    }
}

/// If `callee_did` is `Fn::call`, `FnMut::call_mut`, or `FnOnce::call_once`
/// of a closure type, the closure type and the trait's closure kind.
fn fn_trait_call_on_closure<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee_did: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
) -> Option<(ty::ClosureKind, ty::Ty<'tcx>)> {
    let trait_did = tcx.trait_of_assoc(callee_did)?;
    let kind = tcx.fn_trait_kind_from_def_id(trait_did)?;
    let self_ty = generic_args.types().next()?;
    matches!(self_ty.kind(), ty::Closure(..)).then_some((kind, self_ty))
}

/// Lower a call `<C as Fn*<Args>>::call*(env, args)` whose `Self` type `C` is
/// a closure to a direct call of the closure's body, or return `None` when
/// the callee is not such a call.
///
/// The call must resolve (`Instance::try_resolve`) to `InstanceKind::Item`
/// of the closure itself with the closure's own arguments. `resolve_closure`
/// returns that item exactly when the trait's kind is the closure's kind or
/// (for a `Fn` closure) `FnMut`, and the `ClosureOnceShim` adapter when a
/// `Fn` or `FnMut` closure is called through `FnOnce`. Only the first case
/// is admitted: the environment operand then already has the type of the
/// body's first parameter (`&C`, `&mut C`, or `C`, per `closure_env_ty`),
/// which is checked. A `Fn` closure called through `FnMut` and every
/// `ClosureOnceShim` stay refused.
///
/// Calls through the `Fn*` traits use the `rust-call` ABI, whose last
/// argument is a tuple of the closure's parameters, while the closure body
/// takes them as separate locals after the environment (its `spread_arg` is
/// `None`). Miri's `init_fn_call` untuples a `rust-call` caller's last
/// argument into its fields (`fn_arg_project_field` keeps `Copy` arguments
/// as copies and in-place `Move` arguments in place), and codegen's
/// `fn_abi` splits it the same way. Capture admits the tuple operand only as
/// `move t` of a fresh tuple temporary ([`check_fresh_tuple_temp`]): `t` is
/// built by one whole-local `Aggregate` (or, for `()`, any assignment) in the
/// call's own block and is otherwise mentioned only by storage markers,
/// debug info, and this call. No pointer to `t` or its fields can exist, and
/// `t` is not the call's destination, so the in-place argument protection
/// and move disjointness that `Trusted.MirSemantics` applies to call
/// operands cannot be observed for `t`. Its fields `t.0, t.1, ...` are then
/// moved into fresh locals ([`ClosureTemps`]) that the call moves, which
/// passes exactly the values Miri passes. A `()` constant (which must
/// evaluate to the zero-sized unit constant) and a fresh `()` temporary pass
/// no operands. `copy t`, a projected `t`, any other constant tuple, and a
/// tuple local with any other use are refused.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_ty_utils/src/instance.rs#L305-L325
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L704-L716
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/instance.rs#L912-L939
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/call.rs#L661-L683
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_const_eval/src/interpret/call.rs#L62-L71
pub(super) fn closure_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    destination: mir::Place<'tcx>,
    callee_did: DefId,
    generic_args: ty::GenericArgsRef<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
    temps: &mut ClosureTemps,
) -> Result<Option<ClosureCall>> {
    let Some((trait_kind, closure_ty)) = fn_trait_call_on_closure(tcx, callee_did, generic_args)
    else {
        return Ok(None);
    };
    let ty::Closure(closure_def, closure_args) = *closure_ty.kind() else {
        return Ok(None);
    };
    let local = check_static_closure_def(tcx, closure_def)?;
    let path = super::generics::canonical_def_path(tcx, closure_def);
    let Some(closure_kind) = closure_args.as_closure().kind_ty().to_opt_closure_kind() else {
        return Err(format!("closure `{path}` has no inferred kind"));
    };
    if closure_kind != trait_kind {
        return Err(format!(
            "calling {closure_kind:?} closure `{path}` through {trait_kind:?} is unsupported"
        ));
    }
    match ty::Instance::try_resolve(tcx, typing_env, callee_did, generic_args) {
        Ok(Some(ty::Instance { def: ty::InstanceKind::Item(resolved), args: resolved_args }))
            if resolved == closure_def && resolved_args == closure_args => {}
        other => {
            return Err(format!(
                "call of closure `{path}` does not resolve to its body: {other:?}"
            ));
        }
    }
    let [env, tupled] = args else {
        return Err(format!("call of closure `{path}` has {} arguments, expected 2", args.len()));
    };
    let env_ty = env.node.ty(body, tcx);
    let expected_env = tcx.closure_env_ty(closure_ty, closure_kind, tcx.lifetimes.re_erased);
    if erase(tcx, typing_env, env_ty)? != erase(tcx, typing_env, expected_env)? {
        return Err(format!(
            "closure `{path}` environment operand has type {env_ty:?}, expected {expected_env:?}"
        ));
    }
    let tupled_ty = tupled.node.ty(body, tcx);
    let ty::Tuple(elems) = *tupled_ty.kind() else {
        return Err(format!("closure `{path}` argument is not a tuple: {tupled_ty:?}"));
    };
    let mut lowered = Vec::with_capacity(1 + elems.len());
    lowered.push(operand(tcx, typing_env, &env.node)?);
    match &tupled.node {
        mir::Operand::Move(p) => {
            check_fresh_tuple_temp(body, term, destination, *p, elems.is_empty())
                .map_err(|reason| format!("closure `{path}` argument tuple: {reason}"))?;
            for (index, elem) in elems.iter().enumerate() {
                let field = tcx.mk_place_field(*p, FieldIdx::from_usize(index), elem);
                let value = ir::Operand::MovePlace { place: place(tcx, &field)? };
                let local = temps.push(super::types::ty(tcx, elem)?, value)?;
                lowered.push(ir::Operand::Move { local });
            }
        }
        mir::Operand::Constant(_) if elems.is_empty() => {
            if !matches!(
                operand(tcx, typing_env, &tupled.node)?,
                ir::Operand::Constant { ty: ir::Ty::Unit, lit: ir::ConstLit::ZeroSized }
            ) {
                return Err(format!("closure `{path}` argument constant is not `()`"));
            }
        }
        mir::Operand::Copy(_) | mir::Operand::Constant(_) => {
            return Err(format!(
                "closure `{path}` argument tuple must be moved from a fresh temporary"
            ));
        }
        mir::Operand::RuntimeChecks(_) => {
            return Err(format!("closure `{path}` called with a runtime-checks operand"));
        }
    }
    Ok(Some(ClosureCall { callee: local, args: lowered }))
}

fn erase<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
) -> Result<ty::Ty<'tcx>> {
    tcx.try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(t))
        .map_err(|_| format!("unnormalizable type {t:?}"))
}

/// Check that the argument tuple `tuple` of the closure call `term` (whose
/// destination is `destination`) is a fresh temporary: an unprojected
/// non-argument local, not the destination, assigned exactly once by a
/// whole-local `Aggregate(Tuple, ..)` (any rvalue when `is_unit`) in the
/// call's own block after its storage markers there, and otherwise mentioned
/// only by storage markers, debug info, and the call's `move`. The call is
/// located by identity, so a terminator that is not in `body` is refused.
fn check_fresh_tuple_temp<'tcx>(
    body: &mir::Body<'tcx>,
    term: &mir::TerminatorKind<'tcx>,
    destination: mir::Place<'tcx>,
    tuple: mir::Place<'tcx>,
    is_unit: bool,
) -> Result<()> {
    use mir::visit::{MutatingUseContext, NonMutatingUseContext, NonUseContext, PlaceContext};
    let t = tuple.local;
    if !tuple.projection.is_empty() || t.as_usize() <= body.arg_count || t == destination.local {
        return Err(format!("{tuple:?} is not a fresh temporary"));
    }
    let Some((call_bb, call_block)) = body.basic_blocks.iter_enumerated().find(|(_, block)| {
        block.terminator.as_ref().is_some_and(|tm| std::ptr::eq(&tm.kind, term))
    }) else {
        return Err("call terminator not found in its body".into());
    };
    let call_loc = body.terminator_loc(call_bb);
    let Some(assign_index) = call_block.statements.iter().rposition(|stmt| {
        matches!(&stmt.kind, mir::StatementKind::Assign(assign)
            if assign.0 == mir::Place::from(t)
                && (is_unit
                    || matches!(&assign.1, mir::Rvalue::Aggregate(kind, _)
                        if matches!(**kind, mir::AggregateKind::Tuple))))
    }) else {
        return Err(format!("{tuple:?} is not built in the call's block"));
    };
    let assign_loc = mir::Location { block: call_bb, statement_index: assign_index };
    struct Uses {
        local: mir::Local,
        uses: Vec<(mir::Location, PlaceContext)>,
    }
    impl<'tcx> mir::visit::Visitor<'tcx> for Uses {
        fn visit_local(&mut self, local: mir::Local, ctx: PlaceContext, loc: mir::Location) {
            if local == self.local {
                self.uses.push((loc, ctx));
            }
        }
    }
    let mut uses = Uses { local: t, uses: Vec::new() };
    mir::visit::Visitor::visit_body(&mut uses, body);
    let (mut stores, mut moves) = (0, 0);
    for (loc, ctx) in uses.uses {
        match ctx {
            PlaceContext::NonUse(NonUseContext::VarDebugInfo) => {}
            PlaceContext::NonUse(NonUseContext::StorageLive | NonUseContext::StorageDead)
                if loc.block != call_bb || loc.statement_index < assign_index => {}
            PlaceContext::MutatingUse(MutatingUseContext::Store) if loc == assign_loc => {
                stores += 1
            }
            PlaceContext::NonMutatingUse(NonMutatingUseContext::Move) if loc == call_loc => {
                moves += 1
            }
            other => {
                return Err(format!("{tuple:?} has another use ({other:?} at {loc:?})"));
            }
        }
    }
    if stores != 1 || moves != 1 {
        return Err(format!("{tuple:?} is not assigned and moved exactly once"));
    }
    Ok(())
}

/// The signature under which the static closure `def`'s MIR `body` is
/// captured: `fn(env, p_1, ..., p_n) -> R` with the Rust ABI, where the
/// closure's own signature is `extern "rust-call" fn((p_1, ..., p_n)) -> R`
/// and `env` is `closure_env_ty` of its kind (`&C`, `&mut C`, or `C`).
///
/// `rustc` builds a closure body with the environment as local `_1` and one
/// local per parameter (`spread_arg` is `None`, which `body_inner` already
/// requires), and [`closure_call`] passes exactly these operands, so the
/// captured body is called as an ordinary Rust-ABI function. Each argument
/// local and the return local are checked against this signature. Closures
/// are never `unsafe` to call.
pub(super) fn closure_body_signature<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &mir::Body<'tcx>,
    typing_env: TypingEnv<'tcx>,
) -> Result<ty::FnSig<'tcx>> {
    check_static_closure_def(tcx, def.to_def_id())?;
    let path = super::generics::canonical_def_path(tcx, def);
    let closure_ty =
        erase(tcx, typing_env, tcx.type_of(def).instantiate_identity().skip_norm_wip())?;
    let ty::Closure(closure_def, closure_args) = *closure_ty.kind() else {
        return Err(format!("closure `{path}` has non-closure type {closure_ty:?}"));
    };
    if closure_def != def.to_def_id()
        || closure_ty.has_non_region_param()
        || closure_ty.has_non_region_infer()
        || closure_ty.references_error()
    {
        return Err(format!("closure `{path}` has unexpected type {closure_ty:?}"));
    }
    let closure_args = closure_args.as_closure();
    let Some(kind) = closure_args.kind_ty().to_opt_closure_kind() else {
        return Err(format!("closure `{path}` has no inferred kind"));
    };
    let sig = tcx.instantiate_bound_regions_with_erased(closure_args.sig());
    if sig.abi() != ExternAbi::RustCall || sig.c_variadic() || sig.safety().is_unsafe() {
        return Err(format!("closure `{path}` has an unexpected signature {sig:?}"));
    }
    let [tupled] = sig.inputs() else {
        return Err(format!("closure `{path}` signature is not tupled: {sig:?}"));
    };
    let ty::Tuple(params) = *erase(tcx, typing_env, *tupled)?.kind() else {
        return Err(format!("closure `{path}` signature is not tupled: {sig:?}"));
    };
    let env_ty = tcx.closure_env_ty(closure_ty, kind, tcx.lifetimes.re_erased);
    let output = erase(tcx, typing_env, sig.output())?;
    if body.arg_count != 1 + params.len() {
        return Err(format!(
            "closure `{path}` body has {} arguments, expected {}",
            body.arg_count,
            1 + params.len()
        ));
    }
    let expected = std::iter::once(output).chain(std::iter::once(env_ty)).chain(params.iter());
    for (index, expected_ty) in expected.enumerate() {
        let local_ty = erase(tcx, typing_env, body.local_decls[mir::Local::from_usize(index)].ty)?;
        if local_ty != erase(tcx, typing_env, expected_ty)? {
            return Err(format!(
                "closure `{path}` local _{index} has type {local_ty:?}, expected {expected_ty:?}"
            ));
        }
    }
    Ok(tcx.mk_fn_sig_safe_rust_abi(std::iter::once(env_ty).chain(params.iter()), output))
}

/// Refuse every use of a closure value in `body` other than the forms that
/// [`closure_ty`], [`closure_aggregate`], and [`closure_call`] lower, so a
/// closure never escapes the body that builds it and every call of it is a
/// lowered static call.
///
/// - A local whose type mentions a closure must have type `C`, `&C`, or
///   `&mut C` for a closure type `C`. The return local never may, and an
///   argument local only may when `body` is that closure's own body and the
///   local is its environment `_1`. This refuses returning a closure,
///   storing it inside any other aggregate, array, `Option`, or pointer, and
///   taking a raw pointer to it.
/// - Only `Use`, `Ref`, and the closure's own aggregate may read a closure
///   value; every other rvalue (casts, including `ClosureFnPointer` and
///   unsizing to `dyn Fn*`, aggregates, operators, discriminants, and raw
///   borrows) whose operands or places mention a closure is refused.
/// - A call whose callee arguments or operands mention a closure must be a
///   `Fn*` trait call on a closure type, which [`closure_call`] then lowers
///   or refuses; passing a closure (or a reference to one) to any other
///   function, generic or not, is refused.
pub(super) fn check_closure_escapes<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    body: &mir::Body<'tcx>,
) -> Result<()> {
    let own_closure = (tcx.def_kind(def) == DefKind::Closure).then(|| def.to_def_id());
    for (local, decl) in body.local_decls.iter_enumerated() {
        if !mentions_closure(decl.ty) {
            continue;
        }
        let pointee = match *decl.ty.kind() {
            ty::Closure(..) => decl.ty,
            ty::Ref(_, pointee, _) if matches!(pointee.kind(), ty::Closure(..)) => pointee,
            _ => {
                return Err(format!(
                    "local {local:?} of type {:?} holds a closure inside another type",
                    decl.ty
                ));
            }
        };
        let index = local.as_usize();
        if index == 0 {
            return Err(format!("returning a closure ({:?}) is unsupported", decl.ty));
        }
        if (1..=body.arg_count).contains(&index) {
            let ty::Closure(closure_def, _) = *pointee.kind() else {
                unreachable!("checked above");
            };
            if index != 1 || own_closure != Some(closure_def) {
                return Err(format!(
                    "passing a closure ({:?}) as an argument is unsupported",
                    decl.ty
                ));
            }
        }
    }
    let local_decls = &body.local_decls;
    let place_mentions = |p: &mir::Place<'tcx>| mentions_closure(p.ty(local_decls, tcx).ty);
    let operand_mentions = |op: &mir::Operand<'tcx>| mentions_closure(op.ty(local_decls, tcx));
    for (bb, block) in body.basic_blocks.iter_enumerated() {
        for stmt in &block.statements {
            match &stmt.kind {
                mir::StatementKind::Assign(assign) => {
                    let escapes = match &assign.1 {
                        mir::Rvalue::Use(..) | mir::Rvalue::Ref(..) => false,
                        mir::Rvalue::Aggregate(kind, ops) => match &**kind {
                            // `closure_ty` refuses closure-typed upvars.
                            mir::AggregateKind::Closure(..) => false,
                            _ => ops.iter().any(operand_mentions),
                        },
                        mir::Rvalue::Repeat(op, _)
                        | mir::Rvalue::Cast(_, op, _)
                        | mir::Rvalue::UnaryOp(_, op)
                        | mir::Rvalue::WrapUnsafeBinder(op, _) => operand_mentions(op),
                        mir::Rvalue::BinaryOp(_, pair) => {
                            operand_mentions(&pair.0) || operand_mentions(&pair.1)
                        }
                        mir::Rvalue::RawPtr(_, p)
                        | mir::Rvalue::Discriminant(p)
                        | mir::Rvalue::CopyForDeref(p)
                        | mir::Rvalue::Reborrow(_, _, p) => place_mentions(p),
                        mir::Rvalue::ThreadLocalRef(_) => false,
                    };
                    if escapes {
                        return Err(format!("{bb:?}: closure value escapes through {:?}", assign.1));
                    }
                }
                mir::StatementKind::Intrinsic(intrinsic) => {
                    let escapes = match &**intrinsic {
                        mir::NonDivergingIntrinsic::Assume(cond) => operand_mentions(cond),
                        mir::NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                            operand_mentions(&cno.src)
                                || operand_mentions(&cno.dst)
                                || operand_mentions(&cno.count)
                        }
                    };
                    if escapes {
                        return Err(format!(
                            "{bb:?}: closure value escapes through {intrinsic:?}"
                        ));
                    }
                }
                _ => {}
            }
        }
        let Some(term) = &block.terminator else {
            continue;
        };
        let (mir::TerminatorKind::Call { func, args, .. }
        | mir::TerminatorKind::TailCall { func, args, .. }) = &term.kind
        else {
            continue;
        };
        let func_ty = func.ty(local_decls, tcx);
        if let ty::FnDef(callee_did, generic_args) = *func_ty.kind()
            && fn_trait_call_on_closure(tcx, callee_did, generic_args).is_some()
        {
            continue;
        }
        if mentions_closure(func_ty) || args.iter().any(|arg| operand_mentions(&arg.node)) {
            return Err(format!("{bb:?}: closure value escapes into a call of {func_ty:?}"));
        }
    }
    Ok(())
}
