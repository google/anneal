// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_abi::VariantIdx;
use rustc_index::IndexSlice;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};
use rustc_span::def_id::DefId;

use crate::ir::{self, IntTy, IntWidth};

use super::calls::{
    core_def_path, is_core_manually_drop_adt, local_trait_impl_callee, sysroot_core_crate,
};
#[cfg(test)]
use super::calls::{core_or_alloc_def_path, is_global_allocator};
use super::closures::ClosureTemps;
use super::generics::{LocalCallTarget, instance_slot};
use super::types::{current_aliasing_mode, ty};
use super::{RawTerminator, Result};

/// How [`unwind_action`] should handle `mir::UnwindAction::Cleanup(target)`.
#[derive(Clone, Copy)]
pub(crate) enum UnwindMode<'a> {
    /// Refuse all `Cleanup(_)` edges (non-Rust ABIs, foreign calls).
    RefuseCleanup,
    /// Under `-Cpanic=abort` for Rust-ABI bodies, `Cleanup(target)` targeting
    /// a validated dead cleanup block lowers to
    /// `ir::UnwindAction::Unreachable`.
    EraseDeadCleanup(&'a [bool]),
    /// Under `-Cpanic=unwind` for Rust-ABI bodies, `Cleanup(target)` targeting
    /// a validated cleanup block lowers to
    /// `ir::UnwindAction::Cleanup { block }`.
    LiveCleanup(&'a [bool]),
}

impl<'a> UnwindMode<'a> {
    pub(super) fn erased_cleanup_blocks(self) -> Option<&'a [bool]> {
        match self {
            Self::EraseDeadCleanup(blocks) => Some(blocks),
            Self::RefuseCleanup | Self::LiveCleanup(_) => None,
        }
    }
}

pub(super) fn map_unwind_terminate_reason(
    reason: mir::UnwindTerminateReason,
) -> ir::UnwindTerminateReason {
    match reason {
        mir::UnwindTerminateReason::Abi => ir::UnwindTerminateReason::Abi,
        mir::UnwindTerminateReason::InCleanup => ir::UnwindTerminateReason::InCleanup,
    }
}

/// Lower `mir::TerminatorKind::UnwindTerminate(reason)` (or an unwind-exit
/// abort in a synthesized cleanup chain) without adding a new Lean AST
/// constructor: an unconditionally failing `Assert` (`const false == true`)
/// whose `unwind` edge is `UnwindAction::Terminate { reason }`.
///
/// Evaluates zero memory or aliasing operations, stays fail-closed under
/// Profile v1 and crate-local `#[panic_handler]`, and aborts cleanly
/// (`.done (.aborted callerMem)`) in both Profile v2 and Tree Borrows v3.
pub(super) fn unwind_terminate_terminator(
    self_block: u32,
    reason: ir::UnwindTerminateReason,
) -> ir::Terminator {
    ir::Terminator::Assert {
        cond: ir::Operand::Constant {
            ty: ir::Ty::Bool,
            lit: ir::ConstLit::Scalar { bits: 0 },
        },
        expected: true,
        msg: ir::AssertKind::BoundsCheck,
        target: self_block,
        unwind: ir::UnwindAction::Terminate { reason },
    }
}

/// Translate an `UnwindAction` into [`ir::UnwindAction`].
///
/// Upstream: `Continue` is "No action is to be taken. Continue unwinding.",
/// `Unreachable` "Triggers undefined behavior if unwind happens.",
/// `Terminate(UnwindTerminateReason)` "Terminates the execution if unwind
/// happens.", and `Cleanup(BasicBlock)` names "Cleanups to be done."
/// `-Cpanic=abort` bodies carry `Unreachable`, and bodies that cannot unwind
/// through their ABI carry `Terminate(Abi)`. Each is preserved rather than
/// normalized to `Continue`, and `UnwindTerminateReason` (`Abi` vs
/// `InCleanup`) is preserved in the capture IR/JSON while
/// `Trusted.MirAst.UnwindAction.terminate` has no reason field.
///
/// Under non-Rust ABIs or foreign calls (`UnwindMode::RefuseCleanup`),
/// `Cleanup(_)` stays refused fail-closed. Under `-Cpanic=abort` for Rust-ABI
/// bodies (`UnwindMode::EraseDeadCleanup`), non-foreign Rust/sysroot calls,
/// `Assert`s, and `Drop`s cannot unwind, so `Cleanup(target)` targeting an
/// erased cleanup block lowers to `ir::UnwindAction::Unreachable`. Under
/// `-Cpanic=unwind` for Rust-ABI bodies (`UnwindMode::LiveCleanup`),
/// `Cleanup(target)` targeting a validated cleanup block lowers to
/// `ir::UnwindAction::Cleanup { block }`. Any `Cleanup` edge whose target is
/// not a validated cleanup block remains refused fail-closed.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1027-L1055
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/layout.rs#L1236-L1297
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/abort_unwinding_calls.rs#L116-L122
pub(super) fn unwind_action(
    unwind: mir::UnwindAction,
    what: &str,
    mode: UnwindMode<'_>,
) -> Result<ir::UnwindAction> {
    match unwind {
        mir::UnwindAction::Continue => Ok(ir::UnwindAction::Continue),
        mir::UnwindAction::Unreachable => Ok(ir::UnwindAction::Unreachable),
        mir::UnwindAction::Terminate(reason) => Ok(ir::UnwindAction::Terminate {
            reason: map_unwind_terminate_reason(reason),
        }),
        mir::UnwindAction::Cleanup(target) => match mode {
            UnwindMode::EraseDeadCleanup(blocks)
                if blocks.get(target.as_usize()).copied().unwrap_or(false) =>
            {
                Ok(ir::UnwindAction::Unreachable)
            }
            UnwindMode::LiveCleanup(blocks)
                if blocks.get(target.as_usize()).copied().unwrap_or(false) =>
            {
                Ok(ir::UnwindAction::Cleanup { block: target.as_u32() })
            }
            _ => Err(format!("cleanup unwinds on {what} are unsupported")),
        },
    }
}

/// Validate that every `block.is_cleanup` basic block in `basic_blocks`
/// obeys Rust MIR's cleanup-boundary invariants for live `-Cpanic=unwind`
/// capture: `START_BLOCK` (`bb0`) is non-cleanup, every normal edge preserves
/// `is_cleanup`, `Return` appears only in non-cleanup blocks, and
/// `UnwindResume` / `UnwindTerminate` appear only in cleanup blocks.
pub(crate) fn validate_unwind_cleanup_blocks(
    basic_blocks: &IndexSlice<mir::BasicBlock, mir::BasicBlockData<'_>>,
) -> Result<Vec<bool>> {
    let cleanup_blocks: Vec<bool> = basic_blocks.iter().map(|block| block.is_cleanup).collect();
    if cleanup_blocks.first().copied().unwrap_or(false) {
        return Err("cleanup entry block bb0 is unsupported".into());
    }
    let check_normal_target = |src: mir::BasicBlock,
                               src_cleanup: bool,
                               target: mir::BasicBlock|
     -> Result<()> {
        let Some(&dst_cleanup) = cleanup_blocks.get(target.as_usize()) else {
            return Err(format!("out-of-range target block {target:?} from {src:?}"));
        };
        if dst_cleanup != src_cleanup {
            return Err(format!(
                "normal control-flow edge from {src:?} (cleanup={src_cleanup}) to {target:?} \
                 (cleanup={dst_cleanup}) crosses the cleanup boundary"
            ));
        }
        Ok(())
    };
    for (bb, data) in basic_blocks.iter_enumerated() {
        let Some(term) = &data.terminator else {
            continue;
        };
        match &term.kind {
            mir::TerminatorKind::Goto { target }
            | mir::TerminatorKind::Assert { target, .. }
            | mir::TerminatorKind::FalseUnwind {
                real_target: target,
                ..
            } => check_normal_target(bb, data.is_cleanup, *target)?,
            mir::TerminatorKind::SwitchInt { targets, .. } => {
                for target in targets.all_targets() {
                    check_normal_target(bb, data.is_cleanup, *target)?;
                }
            }
            mir::TerminatorKind::Call {
                target: Some(target),
                ..
            } => check_normal_target(bb, data.is_cleanup, *target)?,
            mir::TerminatorKind::Drop { target, drop, .. } => {
                check_normal_target(bb, data.is_cleanup, *target)?;
                if let Some(drop_target) = drop {
                    check_normal_target(bb, data.is_cleanup, *drop_target)?;
                }
            }
            mir::TerminatorKind::Yield { resume, drop, .. } => {
                check_normal_target(bb, data.is_cleanup, *resume)?;
                if let Some(drop_target) = drop {
                    check_normal_target(bb, data.is_cleanup, *drop_target)?;
                }
            }
            mir::TerminatorKind::FalseEdge {
                real_target,
                imaginary_target,
            } => {
                check_normal_target(bb, data.is_cleanup, *real_target)?;
                check_normal_target(bb, data.is_cleanup, *imaginary_target)?;
            }
            mir::TerminatorKind::InlineAsm { targets, .. } => {
                for target in targets {
                    check_normal_target(bb, data.is_cleanup, *target)?;
                }
            }
            mir::TerminatorKind::Return => {
                if data.is_cleanup {
                    return Err(format!("Return terminator in cleanup block {bb:?} is unsupported"));
                }
            }
            mir::TerminatorKind::UnwindResume | mir::TerminatorKind::UnwindTerminate(_) => {
                if !data.is_cleanup {
                    return Err(format!(
                        "{:?} terminator in non-cleanup block {bb:?} is unsupported",
                        term.kind
                    ));
                }
            }
            mir::TerminatorKind::Unreachable
            | mir::TerminatorKind::CoroutineDrop
            | mir::TerminatorKind::Call { target: None, .. }
            | mir::TerminatorKind::TailCall { .. } => {}
        }
    }
    Ok(cleanup_blocks)
}

/// Validate that every `block.is_cleanup` basic block in `basic_blocks` is
/// strictly on dead unwind paths before `-Cpanic=abort` Rust-ABI erasure:
/// `START_BLOCK` (`bb0`) must not be a cleanup block, and no non-cleanup block
/// may transfer normal (non-unwind) control flow into a cleanup block.
///
/// Upstream: "If true, this block lies on an unwind path... Unwind blocks must
/// only branch to other unwind blocks."
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/mod.rs#L1337-L1341
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L692-L981
pub(crate) fn validate_dead_cleanup_blocks(
    basic_blocks: &IndexSlice<mir::BasicBlock, mir::BasicBlockData<'_>>,
) -> Result<Vec<bool>> {
    let cleanup_blocks: Vec<bool> = basic_blocks.iter().map(|block| block.is_cleanup).collect();
    if cleanup_blocks.first().copied().unwrap_or(false) {
        return Err("cleanup entry block bb0 is unsupported".into());
    }
    let check_normal_target = |src: mir::BasicBlock, target: mir::BasicBlock| -> Result<()> {
        if cleanup_blocks.get(target.as_usize()).copied().unwrap_or(false) {
            return Err(format!(
                "normal control-flow edge from {src:?} to cleanup block {target:?} is unsupported"
            ));
        }
        Ok(())
    };
    for (bb, data) in basic_blocks.iter_enumerated() {
        if data.is_cleanup {
            continue;
        }
        let Some(term) = &data.terminator else {
            continue;
        };
        match &term.kind {
            mir::TerminatorKind::Goto { target }
            | mir::TerminatorKind::Assert { target, .. }
            | mir::TerminatorKind::FalseUnwind {
                real_target: target,
                ..
            } => check_normal_target(bb, *target)?,
            mir::TerminatorKind::SwitchInt { targets, .. } => {
                for target in targets.all_targets() {
                    check_normal_target(bb, *target)?;
                }
            }
            mir::TerminatorKind::Call {
                target: Some(target),
                ..
            } => check_normal_target(bb, *target)?,
            mir::TerminatorKind::Drop { target, drop, .. } => {
                check_normal_target(bb, *target)?;
                if let Some(drop_target) = drop {
                    check_normal_target(bb, *drop_target)?;
                }
            }
            mir::TerminatorKind::Yield { resume, drop, .. } => {
                check_normal_target(bb, *resume)?;
                if let Some(drop_target) = drop {
                    check_normal_target(bb, *drop_target)?;
                }
            }
            mir::TerminatorKind::FalseEdge {
                real_target,
                imaginary_target,
            } => {
                check_normal_target(bb, *real_target)?;
                check_normal_target(bb, *imaginary_target)?;
            }
            mir::TerminatorKind::InlineAsm { targets, .. } => {
                for target in targets {
                    check_normal_target(bb, *target)?;
                }
            }
            mir::TerminatorKind::Return
            | mir::TerminatorKind::Unreachable
            | mir::TerminatorKind::UnwindResume
            | mir::TerminatorKind::UnwindTerminate(_)
            | mir::TerminatorKind::CoroutineDrop
            | mir::TerminatorKind::Call { target: None, .. }
            | mir::TerminatorKind::TailCall { .. } => {}
        }
    }
    Ok(cleanup_blocks)
}

/// Lower a validated MIR `Drop` terminator once `needs_drop`, `place_ir`, and
/// `unwind_ir` have passed all type, `ManuallyDrop`, drop-glue, and unwind
/// checks: `!needs_drop` drops elide directly to [`ir::Terminator::Goto`],
/// while types with real drop glue preserve [`ir::Terminator::Drop`].
pub(super) fn lower_validated_drop_terminator(
    needs_drop: bool,
    place_ir: ir::Place,
    target: mir::BasicBlock,
    unwind_ir: ir::UnwindAction,
) -> ir::Terminator {
    if !needs_drop {
        ir::Terminator::Goto {
            block: target.as_u32(),
        }
    } else {
        ir::Terminator::Drop {
            place: place_ir,
            target: target.as_u32(),
            unwind: unwind_ir,
        }
    }
}

/// Compute whether the model would treat `t` as needing drop glue when
/// sysroot `core::mem::ManuallyDrop<U>` suppresses drop glue (matching
/// `rustc`'s `needs_drop`), after validating every reached `ManuallyDrop<U>`
/// through [`ty`].
///
/// Used on the `!dropped_ty.needs_drop(...)` path in `extract/calls.rs` before
/// eliding the MIR `Drop` terminator to `ir::Terminator::Goto`: elision is
/// sound because `rustc` resolved `DropGlue(_, None)` and Lean never runs
/// `dropGlueV2` on an elided terminator, while unsupported payloads inside
/// `ManuallyDrop<U>` (such as user `Drop` impls or `UnsafeCell`) still fail
/// closed via [`ty`].
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/manually_drop.rs#L156-L163
pub(super) fn model_needs_drop_ignoring_manually_drop<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<ty::Ty<'tcx>>,
) -> Result<bool> {
    match *t.kind() {
        ty::Bool
        | ty::Char
        | ty::Int(_)
        | ty::Uint(_)
        | ty::Float(_)
        | ty::FnDef(..)
        | ty::FnPtr(..)
        | ty::Never
        | ty::Ref(..)
        | ty::RawPtr(..) => Ok(false),
        ty::Tuple(fields) => {
            for field in fields {
                if model_needs_drop_ignoring_manually_drop(tcx, typing_env, field, visiting)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        ty::Array(elem, len) => {
            let n = len
                .try_to_target_usize(tcx)
                .ok_or_else(|| format!("unevaluated array length in drop check: {t:?}"))?;
            if n == 0 {
                Ok(false)
            } else {
                model_needs_drop_ignoring_manually_drop(tcx, typing_env, elem, visiting)
            }
        }
        ty::Slice(elem) => model_needs_drop_ignoring_manually_drop(tcx, typing_env, elem, visiting),
        ty::Adt(adt, args) => {
            if adt.is_manually_drop() {
                if !is_core_manually_drop_adt(tcx, adt) {
                    return Err(format!(
                        "Drop of non-sysroot ManuallyDrop ({t:?}) is unsupported"
                    ));
                }
                let _ = ty(tcx, t)?;
                return Ok(false);
            }
            if visiting.contains(&t) {
                return Ok(true);
            }
            let model = ty(tcx, t)?;
            match model {
                ir::Ty::Vec { .. } | ir::Ty::Box { .. } => Ok(true),
                ir::Ty::Option { .. } => {
                    let Some(payload) = args.first().and_then(|arg| arg.as_type()) else {
                        return Err(format!("unsupported Option type in drop check: {t:?}"));
                    };
                    model_needs_drop_ignoring_manually_drop(tcx, typing_env, payload, visiting)
                }
                ir::Ty::Enum(_) => Ok(adt.has_dtor(tcx)),
                ir::Ty::NonZero(_)
                | ir::Ty::Ordering
                | ir::Ty::Union(_)
                | ir::Ty::RangeTo { .. }
                | ir::Ty::RangeFrom { .. }
                | ir::Ty::Range { .. } => Ok(false),
                _ => {
                    if adt.has_dtor(tcx) {
                        return Ok(true);
                    }
                    visiting.push(t);
                    let mut any_drop = false;
                    let result = adt.all_fields().try_for_each(|field| {
                        let field_ty = tcx
                            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                            .map_err(|err| {
                                format!("unnormalizable field of {t:?} in drop check: {err:?}")
                            })?;
                        if model_needs_drop_ignoring_manually_drop(
                            tcx, typing_env, field_ty, visiting,
                        )? {
                            any_drop = true;
                        }
                        Ok(())
                    });
                    visiting.pop();
                    result.map(|()| any_drop)
                }
            }
        }
        _ => Ok(ty(tcx, t)?.needs_drop_v2()),
    }
}

/// Whether `t` is the authenticated sysroot `alloc::vec::Vec<_, Global>` or
/// `alloc::boxed::Box<_, Global>` whose own `Drop` impl Lean models natively
/// via `dropVecV2`/`dropBoxV2`.
#[cfg(test)]
fn is_modeled_vec_or_box<'tcx>(tcx: TyCtxt<'tcx>, t: ty::Ty<'tcx>) -> bool {
    let ty::Adt(adt, args) = *t.kind() else {
        return false;
    };
    let is_vec_or_box = (tcx.is_lang_item(adt.did(), rustc_hir::LangItem::OwnedBox)
        && core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::boxed::Box"))
        || core_or_alloc_def_path(tcx, adt.did()).as_deref() == Some("alloc::vec::Vec");
    is_vec_or_box
        && matches!(args.len(), 1 | 2)
        && args
            .get(1)
            .is_none_or(|a| a.as_type().is_some_and(|alloc_ty| is_global_allocator(tcx, alloc_ty)))
}

/// Resolve the crate-local `<T as Drop>::drop` method of an ADT `adt` with
/// `adt.has_dtor(tcx)` and verify that trait resolution agrees with
/// `adt.destructor(tcx)`.
fn local_user_drop_callee<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
) -> Result<LocalCallTarget<'tcx>> {
    let destructor = adt
        .destructor(tcx)
        .ok_or_else(|| format!("missing destructor of a type with a Drop impl ({t:?})"))?;
    let drop_trait = tcx.lang_items().drop_trait().ok_or("missing `Drop` lang item")?;
    let Some(&drop_fn) = tcx
        .associated_item_def_ids(drop_trait)
        .iter()
        .find(|def| tcx.item_name(**def) == rustc_span::sym::drop)
    else {
        return Err("missing `Drop::drop` trait item".into());
    };
    let Some(callee) =
        local_trait_impl_callee(tcx, typing_env, drop_fn, tcx.mk_args(&[t.into()]))?
    else {
        return Err(format!(
            "Drop of a type with a Drop impl ({t:?}) is unsupported: the impl is not crate-local"
        ));
    };
    let resolved = match &callee {
        LocalCallTarget::Def(local) => local.to_def_id(),
        LocalCallTarget::Instance(instance) => instance.def_id(),
    };
    if resolved != destructor.did {
        return Err(format!(
            "Drop of a type with a Drop impl ({t:?}) is unsupported: `Drop::drop` does not \
             resolve to the type's destructor"
        ));
    }
    Ok(callee)
}

/// Verify that sysroot `<core::cell::BorrowRef as Drop>::drop` (`is_mut`
/// false, wrapping `Sub` by `1isize`) or
/// `<core::cell::BorrowRefMut as Drop>::drop` (`is_mut` true, wrapping `Add`
/// by `1isize`) has the exact single-block
/// `instance_mir` shape that [`elaborate_sysroot_borrow_ref_drop`] lowers to
/// `CellGet` + `Sub`/`Add` 1 + `CellReplace`.
///
/// Upstream (`library/core/src/cell.rs:1582-1589, 2050-2057`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
/// `let borrow = self.borrow.get(); self.borrow.replace(borrow -/+ 1);`
pub(super) fn verify_sysroot_borrow_ref_drop_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    dtor_did: DefId,
    is_mut: bool,
) -> Result<()> {
    let label = if is_mut { "core::cell::BorrowRefMut::drop" } else { "core::cell::BorrowRef::drop" };
    if dtor_did.is_local() || Some(dtor_did.krate) != sysroot_core_crate(tcx) {
        return Err(format!("{label}: destructor is outside sysroot core"));
    }
    let body = tcx.instance_mir(ty::InstanceKind::Item(dtor_did));
    if body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.arg_count != 1
        || body.basic_blocks.len() != 1
    {
        return Err(format!("{label}: unexpected sysroot MIR body shape"));
    }
    let bb0 = &body.basic_blocks[mir::START_BLOCK];
    if bb0.is_cleanup {
        return Err(format!("{label}: entry block is unexpectedly cleanup"));
    }
    let Some(term) = bb0.terminator.as_ref() else {
        return Err(format!("{label}: missing terminator"));
    };
    if !matches!(term.kind, mir::TerminatorKind::Return) {
        return Err(format!("{label}: expected Return terminator, got {:?}", term.kind));
    }
    let expected_op = if is_mut { mir::BinOp::Add } else { mir::BinOp::Sub };
    let mut cell_refs: Vec<mir::Local> = Vec::new();
    let mut raw_unsafe_cells: Vec<mir::Local> = Vec::new();
    let mut raw_isize_ptrs: Vec<mir::Local> = Vec::new();
    let mut loaded_val: Option<mir::Local> = None;
    let mut updated_val: Option<mir::Local> = None;
    let mut wrote_back = false;

    let operand_local = |op: &mir::Operand<'tcx>| -> Option<mir::Local> {
        match op {
            mir::Operand::Copy(p) | mir::Operand::Move(p) if p.projection.is_empty() => {
                Some(p.local)
            }
            _ => None,
        }
    };

    for stmt in &bb0.statements {
        match &stmt.kind {
            mir::StatementKind::Nop
            | mir::StatementKind::StorageLive(_)
            | mir::StatementKind::StorageDead(_) => {}
            mir::StatementKind::Assign(assign) => {
                let (dst, rv) = &**assign;
                // Pattern 1: `_c = copy ((*_1).0)` (`&Cell<isize>`)
                if dst.projection.is_empty()
                    && let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) =
                        rv
                    && src.local == mir::Local::from_u32(1)
                    && matches!(
                        src.projection.as_slice(),
                        [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)]
                            if f.as_usize() == 0
                    )
                {
                    cell_refs.push(dst.local);
                    continue;
                }
                // Pattern 2: `_u = &raw const ((*_c).0)` (`*const UnsafeCell`)
                if dst.projection.is_empty()
                    && let mir::Rvalue::RawPtr(_, src) = rv
                    && cell_refs.contains(&src.local)
                    && matches!(
                        src.projection.as_slice(),
                        [mir::ProjectionElem::Deref, mir::ProjectionElem::Field(f, _)]
                            if f.as_usize() == 0
                    )
                {
                    raw_unsafe_cells.push(dst.local);
                    continue;
                }
                // Pattern 3: `_p = copy _u as *mut isize (PtrToPtr)`
                if dst.projection.is_empty()
                    && let mir::Rvalue::Cast(
                        mir::CastKind::PtrToPtr,
                        op,
                        cast_ty,
                    ) = rv
                    && operand_local(op).is_some_and(|l| raw_unsafe_cells.contains(&l))
                    && matches!(
                        cast_ty.kind(),
                        ty::RawPtr(inner, rustc_ast::Mutability::Mut)
                            if matches!(inner.kind(), ty::Int(ty::IntTy::Isize))
                    )
                {
                    raw_isize_ptrs.push(dst.local);
                    continue;
                }
                // Pattern 4: `_cur = copy (*_p)`
                if dst.projection.is_empty()
                    && loaded_val.is_none()
                    && let mir::Rvalue::Use(mir::Operand::Copy(src) | mir::Operand::Move(src), _) =
                        rv
                    && raw_isize_ptrs.contains(&src.local)
                    && matches!(src.projection.as_slice(), [mir::ProjectionElem::Deref])
                {
                    loaded_val = Some(dst.local);
                    continue;
                }
                // Pattern 5: `_next = Sub/Add(copy _cur, const 1_isize)`
                if dst.projection.is_empty()
                    && updated_val.is_none()
                    && let mir::Rvalue::BinaryOp(op, operands) = rv
                    && *op == expected_op
                    && operand_local(&operands.0) == loaded_val
                    && loaded_val.is_some()
                    && let mir::Operand::Constant(c) = &operands.1
                    && c.const_.try_eval_scalar_int(tcx, TypingEnv::fully_monomorphized())
                        .is_some_and(|si| si.to_bits_unchecked() == 1)
                    && matches!(c.const_.ty().kind(), ty::Int(ty::IntTy::Isize))
                {
                    updated_val = Some(dst.local);
                    continue;
                }
                // Pattern 6: `(*_p) = copy/move _next`
                if !wrote_back
                    && raw_isize_ptrs.contains(&dst.local)
                    && matches!(dst.projection.as_slice(), [mir::ProjectionElem::Deref])
                    && let mir::Rvalue::Use(op, _) = rv
                    && operand_local(op) == updated_val
                    && updated_val.is_some()
                {
                    wrote_back = true;
                    continue;
                }
                return Err(format!("{label}: unexpected MIR statement `{stmt:?}`"));
            }
            other => {
                return Err(format!("{label}: unexpected MIR statement `{other:?}`"));
            }
        }
    }
    if loaded_val.is_none() || updated_val.is_none() || !wrote_back {
        return Err(format!("{label}: sysroot MIR did not match expected Cell read/update/write"));
    }
    Ok(())
}

/// Verify that sysroot `core::mem::drop<T>(_x: T)` has the exact 2-block
/// `instance_mir` shape (`bb0: drop(_1) -> bb1; bb1: return`).
///
/// Upstream (`library/core/src/mem/mod.rs:1000-1004`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`):
/// `pub const fn drop<T>(_x: T) {}`.
pub(super) fn verify_sysroot_mem_drop_mir<'tcx>(
    tcx: TyCtxt<'tcx>,
    mem_drop_did: DefId,
) -> Result<()> {
    if mem_drop_did.is_local()
        || core_def_path(tcx, mem_drop_did).as_deref() != Some("core::mem::drop")
    {
        return Err("core::mem::drop verification failed: callee is not sysroot core::mem::drop".into());
    }
    let body = tcx.instance_mir(ty::InstanceKind::Item(mem_drop_did));
    if body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.arg_count != 1
        || body.basic_blocks.len() != 2
    {
        return Err("core::mem::drop: unexpected sysroot MIR body shape".into());
    }
    let bb0 = &body.basic_blocks[mir::START_BLOCK];
    let bb1 = &body.basic_blocks[mir::BasicBlock::from_u32(1)];
    if bb0.is_cleanup || bb1.is_cleanup {
        return Err("core::mem::drop: unexpected cleanup block in sysroot MIR".into());
    }
    let check_noop = |stmts: &[mir::Statement<'tcx>]| -> Result<()> {
        for stmt in stmts {
            if !matches!(
                stmt.kind,
                mir::StatementKind::Nop
                    | mir::StatementKind::StorageLive(_)
                    | mir::StatementKind::StorageDead(_)
            ) {
                return Err(format!("core::mem::drop: unexpected statement `{stmt:?}`"));
            }
        }
        Ok(())
    };
    check_noop(&bb0.statements)?;
    check_noop(&bb1.statements)?;
    let Some(t0) = bb0.terminator.as_ref() else {
        return Err("core::mem::drop: missing bb0 terminator".into());
    };
    if !matches!(
        &t0.kind,
        mir::TerminatorKind::Drop { place, target, drop: None, async_fut: None, .. }
            if place.local == mir::Local::from_u32(1)
                && place.projection.is_empty()
                && *target == mir::BasicBlock::from_u32(1)
    ) {
        return Err(format!("core::mem::drop: unexpected bb0 terminator `{:?}`", t0.kind));
    }
    let Some(t1) = bb1.terminator.as_ref() else {
        return Err("core::mem::drop: missing bb1 terminator".into());
    };
    if !matches!(t1.kind, mir::TerminatorKind::Return) {
        return Err(format!("core::mem::drop: unexpected bb1 terminator `{:?}`", t1.kind));
    }
    Ok(())
}

/// Whether `body` takes the address of `local` (via `Ref`, `AddressOf`, or
/// `Reborrow`), so `local` is promoted to memory in `ir::Body` and cannot use
/// immediate-slot `allowDowncastMove`.
pub(super) fn is_local_address_taken(body: &mir::Body<'_>, local: u32) -> bool {
    for block in body.basic_blocks.iter() {
        for stmt in &block.statements {
            if let mir::StatementKind::Assign(assign) = &stmt.kind {
                let p = match &assign.1 {
                    mir::Rvalue::Ref(_, _, p)
                    | mir::Rvalue::RawPtr(_, p)
                    | mir::Rvalue::Reborrow(_, _, p) => Some(p),
                    _ => None,
                };
                if let Some(p) = p
                    && p.local.as_u32() == local
                {
                    return true;
                }
            }
        }
    }
    false
}

/// Append a field projection onto `place`.
fn place_with_field(place: &ir::Place, index: usize, field_ty: ir::Ty) -> ir::Place {
    let mut projection = place.projection.clone();
    projection.push(ir::PlaceElem::Field { index, ty: field_ty });
    ir::Place { local: place.local, projection }
}

/// Append a downcast + field projection onto `place`.
fn place_with_variant_field(
    place: &ir::Place,
    variant_idx: usize,
    field_idx: usize,
    field_ty: ir::Ty,
) -> ir::Place {
    let mut projection = place.projection.clone();
    projection.push(ir::PlaceElem::Downcast { variant_idx });
    projection.push(ir::PlaceElem::Field { index: field_idx, ty: field_ty });
    ir::Place { local: place.local, projection }
}

/// Lower a `Drop` of authenticated sysroot `core::cell::BorrowRef` or
/// `core::cell::BorrowRefMut` at `place` into `CellGet` + wrapping `Sub`/`Add`
/// `1isize` + `CellReplace`, after verifying `tcx.instance_mir` via
/// [`verify_sysroot_borrow_ref_drop_mir`].
#[allow(clippy::too_many_arguments)]
fn elaborate_sysroot_borrow_ref_drop<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    place: ir::Place,
    t: ty::Ty<'tcx>,
    adt: ty::AdtDef<'tcx>,
    args: ty::GenericArgsRef<'tcx>,
    is_mut: bool,
    target: u32,
    unwind: ir::UnwindAction,
    in_cleanup: bool,
    temps: &mut ClosureTemps<'tcx>,
) -> Result<(Vec<ir::Statement>, RawTerminator)> {
    if current_aliasing_mode() != ir::AliasingMode::TreeBorrowsV3 {
        return Err(format!(
            "Drop of `{t:?}` requires experimental Profile v3 Tree Borrows \
             (--experimental-tree-borrows)"
        ));
    }
    let destructor = adt
        .destructor(tcx)
        .ok_or_else(|| format!("missing destructor of sysroot cell guard {t:?}"))?;
    verify_sysroot_borrow_ref_drop_mir(tcx, destructor.did, is_mut)?;
    let variant = adt.non_enum_variant();
    if variant.fields.len() != 1 {
        return Err(format!("unexpected field count in sysroot cell guard {t:?}"));
    }
    let field0 = &variant.fields[rustc_abi::FieldIdx::from_u32(0)];
    let cell_ref_raw = tcx
        .try_normalize_erasing_regions(typing_env, field0.ty(tcx, args))
        .map_err(|err| format!("unnormalizable field in {t:?}: {err:?}"))?;
    let cell_ref_model = ty(tcx, cell_ref_raw)?;
    let isize_ty = ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: true });
    let cell_ref_local = temps.push_uninit_with_raw(cell_ref_model.clone(), Some(cell_ref_raw))?;
    let cur_local = temps.push_uninit(isize_ty.clone())?;
    let next_local = temps.push_uninit(isize_ty.clone())?;
    let old_local = temps.push_uninit(isize_ty.clone())?;

    let cell_place = place_with_field(&place, 0, cell_ref_model);
    let bb_arith = temps.reserve_block_with_cleanup(in_cleanup)?;
    let arith_op = if is_mut { ir::BinOp::Add } else { ir::BinOp::Sub };
    let arith_stmts = vec![ir::Statement::Assign {
        local: next_local,
        value: ir::Rvalue::Binary {
            op: arith_op,
            left: ir::Operand::Copy { local: cur_local },
            right: ir::Operand::Constant {
                ty: isize_ty.clone(),
                lit: ir::ConstLit::Scalar { bits: 1 },
            },
        },
    }];
    let arith_term = RawTerminator::Resolved(ir::Terminator::CoreCall {
        op: ir::CoreCallOp::CellReplace { inner: isize_ty.clone() },
        args: vec![
            ir::Operand::Copy { local: cell_ref_local },
            ir::Operand::Move { local: next_local },
        ],
        dst: ir::Place { local: old_local, projection: Vec::new() },
        target: Some(target),
        unwind,
    });
    temps.set_block_with_cleanup(bb_arith, arith_stmts, arith_term, in_cleanup);

    let entry_stmts = vec![ir::Statement::Assign {
        local: cell_ref_local,
        value: ir::Rvalue::Use {
            operand: ir::Operand::CopyPlace { place: cell_place },
            with_retag: false,
        },
    }];
    let entry_term = RawTerminator::Resolved(ir::Terminator::CoreCall {
        op: ir::CoreCallOp::CellGet { inner: isize_ty },
        args: vec![ir::Operand::Copy { local: cell_ref_local }],
        dst: ir::Place { local: cur_local, projection: Vec::new() },
        target: Some(bb_arith),
        unwind,
    });
    Ok((entry_stmts, entry_term))
}

const MAX_DROP_ELAB_DEPTH: usize = 64;

/// Return a `cleanup: true` basic block that finishes unwinding according to
/// the outer `unwind` action of an elaborated composite drop.
fn emit_unwind_exit_block<'tcx>(
    unwind: ir::UnwindAction,
    temps: &mut ClosureTemps<'tcx>,
) -> Result<u32> {
    match unwind {
        ir::UnwindAction::Cleanup { block } => Ok(block),
        ir::UnwindAction::Continue => {
            temps.push_block_with_cleanup(Vec::new(), RawTerminator::Resolved(ir::Terminator::UnwindResume), true)
        }
        ir::UnwindAction::Unreachable => {
            temps.push_block_with_cleanup(Vec::new(), RawTerminator::Resolved(ir::Terminator::Unreachable), true)
        }
        ir::UnwindAction::Terminate { reason } => {
            let bb = temps.reserve_block_with_cleanup(true)?;
            temps.set_block_with_cleanup(
                bb,
                Vec::new(),
                RawTerminator::Resolved(unwind_terminate_terminator(bb, reason)),
                true,
            );
            Ok(bb)
        }
    }
}

/// Elaborate the drop glue of `place: t` continuing to `target` with `unwind`,
/// synthesizing helper basic blocks (with `cleanup = in_cleanup` on the normal
/// path and `cleanup = true` on `-Cpanic=unwind` cleanup chains) and
/// temporaries in `temps` as needed.
///
/// Mirrors Rust's destructor rules and `rustc_mir_transform::elaborate_drop` /
/// `shim::build_drop_shim`:
/// 1. `!t.needs_drop` (including `ManuallyDrop<U>` for any `U`): `Goto target`.
/// 2. Modeled `Vec`/`Box` subtrees with no user `Drop` and no
///    `ManuallyDrop<drop-bearing>` (`check_drop_glue_tree` succeeds): emit
///    `ir::Terminator::Drop { place, target, unwind }`.
/// 3. Structs (with optional crate-local `Drop::drop`, or sysroot
///    `core::cell::{BorrowRef, BorrowRefMut}`), tuples, arrays (`[E; N]` loop),
///    and enums (`Option`, `Result`, `ControlFlow`, crate-local fieldless /
///    payload enums, with optional crate-local `Drop::drop` followed by
///    `Discriminant` + `SwitchInt` over active variants): run own `Drop::drop`
///    first if `T: Drop`, then recursively drop live fields in declaration
///    order while skipping `!needs_drop` / `ManuallyDrop` fields.
/// 4. Under `-Cpanic=unwind`, multi-step composite drops synthesize the
///    corresponding `cleanup: true` tail chain (`Terminate(InCleanup)`) ending
///    at [`emit_unwind_exit_block`], matching `rustc`'s `build_drop_shim` so
///    remaining fields/elements still drop if an earlier destructor panics.
///
/// https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/destructors.md?plain=1#L7-L15
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/elaborate_drops.rs
#[allow(clippy::too_many_arguments)]
pub(super) fn elaborate_drop<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    place: ir::Place,
    raw_ty: ty::Ty<'tcx>,
    target: u32,
    unwind: ir::UnwindAction,
    in_cleanup: bool,
    instances: &mut Vec<ty::Instance<'tcx>>,
    temps: &mut ClosureTemps<'tcx>,
    depth: usize,
) -> Result<(Vec<ir::Statement>, RawTerminator)> {
    if depth > MAX_DROP_ELAB_DEPTH {
        return Err(format!("recursive drop glue elaboration depth exceeded on {raw_ty:?}"));
    }
    let t = tcx
        .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(raw_ty))
        .map_err(|_| format!("Drop of unnormalizable type {raw_ty:?} is unsupported"))?;
    let model = ty(tcx, t)?;
    if !t.needs_drop(tcx, typing_env) {
        if !matches!(
            ty::Instance::resolve_drop_glue(tcx, t).def,
            ty::InstanceKind::DropGlue(_, None)
        ) {
            return Err(format!(
                "Drop of {t:?}: `needs_drop` is false but drop glue is not empty"
            ));
        }
        if model_needs_drop_ignoring_manually_drop(tcx, typing_env, t, &mut Vec::new())? {
            return Err(format!(
                "Drop of {t:?}: rustc `needs_drop` is false, but the model's drop-glue predicate \
                 disagrees"
            ));
        }
        return Ok((Vec::new(), RawTerminator::Resolved(ir::Terminator::Goto { block: target })));
    }
    // Fast path: pure modeled drop glue (`Vec`/`Box`/composites with no user
    // `Drop` and no `ManuallyDrop<drop-bearing>`).
    if check_drop_glue_tree(tcx, typing_env, t, &mut Vec::new()).is_ok() {
        if !model.needs_drop_v2() {
            return Err(format!(
                "Drop of {t:?}: rustc `needs_drop` is true, but the model's drop-glue predicate \
                 disagrees"
            ));
        }
        return Ok((
            Vec::new(),
            RawTerminator::Resolved(ir::Terminator::Drop { place, target, unwind }),
        ));
    }
    let is_unwind = tcx.sess.panic_strategy().unwinds();
    let terminate_in_cleanup = ir::UnwindAction::Terminate {
        reason: ir::UnwindTerminateReason::InCleanup,
    };

    match *t.kind() {
        ty::Tuple(fields) => {
            let mut live_fields: Vec<(usize, ty::Ty<'tcx>, ir::Ty)> = Vec::new();
            for (idx, field_ty) in fields.iter().enumerate() {
                let norm = tcx
                    .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(field_ty))
                    .map_err(|_| format!("unnormalizable tuple field {idx} in {t:?}"))?;
                let f_model = ty(tcx, norm)?;
                if norm.needs_drop(tcx, typing_env) {
                    live_fields.push((idx, norm, f_model));
                } else if model_needs_drop_ignoring_manually_drop(
                    tcx,
                    typing_env,
                    norm,
                    &mut Vec::new(),
                )? {
                    return Err(format!(
                        "Drop of {t:?}: tuple field {idx} disagrees with rustc needs_drop"
                    ));
                }
            }
            if live_fields.is_empty() {
                return Ok((
                    Vec::new(),
                    RawTerminator::Resolved(ir::Terminator::Goto { block: target }),
                ));
            }
            let is_layout_struct = matches!(model, ir::Ty::Struct(_));
            if !is_layout_struct && !place.projection.is_empty() {
                return Err(format!(
                    "Drop of projected layout-less tuple ({t:?}) is unsupported"
                ));
            }
            let elaborate_tuple_field = |idx: usize,
                                             fty: ty::Ty<'tcx>,
                                             f_model: ir::Ty,
                                             step_target: u32,
                                             step_unwind: ir::UnwindAction,
                                             step_cleanup: bool,
                                             instances: &mut Vec<ty::Instance<'tcx>>,
                                             temps: &mut ClosureTemps<'tcx>|
             -> Result<(Vec<ir::Statement>, RawTerminator)> {
                if is_layout_struct {
                    let fp = place_with_field(&place, idx, f_model);
                    elaborate_drop(
                        tcx,
                        typing_env,
                        body,
                        fp,
                        fty,
                        step_target,
                        step_unwind,
                        step_cleanup,
                        instances,
                        temps,
                        depth + 1,
                    )
                } else {
                    let tmp = temps.push_uninit_with_raw(f_model.clone(), Some(fty))?;
                    let fp = place_with_field(&place, idx, f_model);
                    let mut stmts = vec![ir::Statement::Assign {
                        local: tmp,
                        value: ir::Rvalue::Use {
                            operand: ir::Operand::MovePlace { place: fp },
                            with_retag: false,
                        },
                    }];
                    let (inner_stmts, inner_term) = elaborate_drop(
                        tcx,
                        typing_env,
                        body,
                        ir::Place { local: tmp, projection: Vec::new() },
                        fty,
                        step_target,
                        step_unwind,
                        step_cleanup,
                        instances,
                        temps,
                        depth + 1,
                    )?;
                    stmts.extend(inner_stmts);
                    Ok((stmts, inner_term))
                }
            };
            let mut uw_blocks = vec![0u32; live_fields.len()];
            if is_unwind && live_fields.len() > 1 {
                let mut uw_next = emit_unwind_exit_block(unwind, temps)?;
                for pos in (1..live_fields.len()).rev() {
                    let (idx, fty, f_model) = live_fields[pos].clone();
                    let (stmts, term) = elaborate_tuple_field(
                        idx,
                        fty,
                        f_model,
                        uw_next,
                        terminate_in_cleanup,
                        true,
                        instances,
                        temps,
                    )?;
                    uw_next = temps.push_block_with_cleanup(stmts, term, true)?;
                    uw_blocks[pos] = uw_next;
                }
            }
            let mut next_target = target;
            for pos in (0..live_fields.len()).rev() {
                let (idx, fty, f_model) = live_fields[pos].clone();
                let step_unwind = if is_unwind && pos + 1 < live_fields.len() {
                    ir::UnwindAction::Cleanup { block: uw_blocks[pos + 1] }
                } else {
                    unwind
                };
                let (stmts, term) = elaborate_tuple_field(
                    idx,
                    fty,
                    f_model,
                    next_target,
                    step_unwind,
                    in_cleanup,
                    instances,
                    temps,
                )?;
                if pos == 0 {
                    return Ok((stmts, term));
                }
                next_target = temps.push_block_with_cleanup(stmts, term, in_cleanup)?;
            }
            unreachable!("live_fields is non-empty")
        }
        ty::Array(elem, len) => {
            let n = len
                .try_to_target_usize(tcx)
                .ok_or_else(|| format!("unevaluated array length in drop glue: {t:?}"))?;
            if n == 0 {
                return Ok((
                    Vec::new(),
                    RawTerminator::Resolved(ir::Terminator::Goto { block: target }),
                ));
            }
            let usize_ty = ir::Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
            let idx_local = temps.push_uninit(usize_ty.clone())?;
            let cond_local = temps.push_uninit(ir::Ty::Bool)?;
            let bb_head = temps.reserve_block_with_cleanup(in_cleanup)?;
            let bb_body = temps.reserve_block_with_cleanup(in_cleanup)?;
            let bb_inc = temps.reserve_block_with_cleanup(in_cleanup)?;

            temps.set_block_with_cleanup(
                bb_head,
                vec![ir::Statement::Assign {
                    local: cond_local,
                    value: ir::Rvalue::Binary {
                        op: ir::BinOp::Lt,
                        left: ir::Operand::Copy { local: idx_local },
                        right: ir::Operand::Constant {
                            ty: usize_ty.clone(),
                            lit: ir::ConstLit::Scalar { bits: u128::from(n) },
                        },
                    },
                }],
                RawTerminator::Resolved(ir::Terminator::SwitchInt {
                    operand: ir::Operand::Move { local: cond_local },
                    targets: vec![(0, target)],
                    otherwise: bb_body,
                }),
                in_cleanup,
            );
            temps.set_block_with_cleanup(
                bb_inc,
                vec![ir::Statement::Assign {
                    local: idx_local,
                    value: ir::Rvalue::Binary {
                        op: ir::BinOp::Add,
                        left: ir::Operand::Copy { local: idx_local },
                        right: ir::Operand::Constant {
                            ty: usize_ty.clone(),
                            lit: ir::ConstLit::Scalar { bits: 1 },
                        },
                    },
                }],
                RawTerminator::Resolved(ir::Terminator::Goto { block: bb_head }),
                in_cleanup,
            );

            let mut elem_proj = place.projection.clone();
            elem_proj.push(ir::PlaceElem::Index { local: idx_local });
            let elem_place = ir::Place { local: place.local, projection: elem_proj };

            let elem_unwind = if is_unwind && n > 1 {
                let uw_exit = emit_unwind_exit_block(unwind, temps)?;
                let bb_uw_inc = temps.reserve_block_with_cleanup(true)?;
                let bb_uw_head = temps.reserve_block_with_cleanup(true)?;
                let bb_uw_body = temps.reserve_block_with_cleanup(true)?;
                temps.set_block_with_cleanup(
                    bb_uw_inc,
                    vec![ir::Statement::Assign {
                        local: idx_local,
                        value: ir::Rvalue::Binary {
                            op: ir::BinOp::Add,
                            left: ir::Operand::Copy { local: idx_local },
                            right: ir::Operand::Constant {
                                ty: usize_ty.clone(),
                                lit: ir::ConstLit::Scalar { bits: 1 },
                            },
                        },
                    }],
                    RawTerminator::Resolved(ir::Terminator::Goto { block: bb_uw_head }),
                    true,
                );
                temps.set_block_with_cleanup(
                    bb_uw_head,
                    vec![ir::Statement::Assign {
                        local: cond_local,
                        value: ir::Rvalue::Binary {
                            op: ir::BinOp::Lt,
                            left: ir::Operand::Copy { local: idx_local },
                            right: ir::Operand::Constant {
                                ty: usize_ty.clone(),
                                lit: ir::ConstLit::Scalar { bits: u128::from(n) },
                            },
                        },
                    }],
                    RawTerminator::Resolved(ir::Terminator::SwitchInt {
                        operand: ir::Operand::Move { local: cond_local },
                        targets: vec![(0, uw_exit)],
                        otherwise: bb_uw_body,
                    }),
                    true,
                );
                let (uw_body_stmts, uw_body_term) = elaborate_drop(
                    tcx,
                    typing_env,
                    body,
                    elem_place.clone(),
                    elem,
                    bb_uw_inc,
                    terminate_in_cleanup,
                    true,
                    instances,
                    temps,
                    depth + 1,
                )?;
                temps.set_block_with_cleanup(bb_uw_body, uw_body_stmts, uw_body_term, true);
                ir::UnwindAction::Cleanup { block: bb_uw_inc }
            } else {
                unwind
            };

            let (body_stmts, body_term) = elaborate_drop(
                tcx,
                typing_env,
                body,
                elem_place,
                elem,
                bb_inc,
                elem_unwind,
                in_cleanup,
                instances,
                temps,
                depth + 1,
            )?;
            temps.set_block_with_cleanup(bb_body, body_stmts, body_term, in_cleanup);

            let entry_stmts = vec![ir::Statement::Assign {
                local: idx_local,
                value: ir::Rvalue::Use {
                    operand: ir::Operand::Constant {
                        ty: usize_ty,
                        lit: ir::ConstLit::Scalar { bits: 0 },
                    },
                    with_retag: false,
                },
            }];
            Ok((entry_stmts, RawTerminator::Resolved(ir::Terminator::Goto { block: bb_head })))
        }
        ty::Adt(adt, args) if adt.is_struct() => {
            if matches!(model, ir::Ty::Vec { .. } | ir::Ty::Box { .. }) {
                return Err(format!(
                    "Drop of Vec/Box with user Drop impl or ManuallyDrop payload ({t:?}) is \
                     unsupported"
                ));
            }
            if let Some(path) = core_def_path(tcx, adt.did()) {
                if path == "core::cell::BorrowRef" {
                    return elaborate_sysroot_borrow_ref_drop(
                        tcx, typing_env, place, t, adt, args, false, target, unwind, in_cleanup,
                        temps,
                    );
                }
                if path == "core::cell::BorrowRefMut" {
                    return elaborate_sysroot_borrow_ref_drop(
                        tcx, typing_env, place, t, adt, args, true, target, unwind, in_cleanup,
                        temps,
                    );
                }
            }
            let variant = adt.non_enum_variant();
            let mut live_fields: Vec<(usize, ty::Ty<'tcx>, ir::Ty)> = Vec::new();
            for (idx, field) in variant.fields.iter().enumerate() {
                let fty = tcx
                    .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                    .map_err(|err| format!("unnormalizable field of {t:?} in drop glue: {err:?}"))?;
                if fty.needs_drop(tcx, typing_env) {
                    let f_model = ty(tcx, fty)?;
                    live_fields.push((idx, fty, f_model));
                } else {
                    // For `Ref`/`RefMut`, `value: NonNull<T>` and
                    // `marker: PhantomData<_>` are already layout-checked by
                    // `sysroot_cell_ref_ty` above; for other structs, validate
                    // skipped fields via
                    // `model_needs_drop_ignoring_manually_drop`.
                    let is_sysroot_cell_ref = matches!(
                        core_def_path(tcx, adt.did()).as_deref(),
                        Some("core::cell::Ref" | "core::cell::RefMut")
                    );
                    if !is_sysroot_cell_ref
                        && model_needs_drop_ignoring_manually_drop(
                            tcx,
                            typing_env,
                            fty,
                            &mut Vec::new(),
                        )?
                    {
                        return Err(format!(
                            "Drop of {t:?}: field {idx} disagrees with rustc needs_drop"
                        ));
                    }
                }
            }

            let has_own_dtor = adt.has_dtor(tcx);
            let mut uw_blocks = vec![0u32; live_fields.len()];
            let need_uw_chain = is_unwind
                && (!live_fields.is_empty() && has_own_dtor || live_fields.len() > 1);
            if need_uw_chain {
                let mut uw_next = emit_unwind_exit_block(unwind, temps)?;
                let uw_start = if has_own_dtor { 0 } else { 1 };
                for pos in (uw_start..live_fields.len()).rev() {
                    let (idx, fty, f_model) = live_fields[pos].clone();
                    let fp = place_with_field(&place, idx, f_model);
                    let (stmts, term) = elaborate_drop(
                        tcx,
                        typing_env,
                        body,
                        fp,
                        fty,
                        uw_next,
                        terminate_in_cleanup,
                        true,
                        instances,
                        temps,
                        depth + 1,
                    )?;
                    uw_next = temps.push_block_with_cleanup(stmts, term, true)?;
                    uw_blocks[pos] = uw_next;
                }
            }
            let mut next_target = target;
            if !live_fields.is_empty() {
                for pos in (0..live_fields.len()).rev() {
                    let (idx, fty, f_model) = live_fields[pos].clone();
                    let fp = place_with_field(&place, idx, f_model);
                    let step_unwind = if is_unwind && pos + 1 < live_fields.len() {
                        ir::UnwindAction::Cleanup { block: uw_blocks[pos + 1] }
                    } else {
                        unwind
                    };
                    let (stmts, term) = elaborate_drop(
                        tcx,
                        typing_env,
                        body,
                        fp,
                        fty,
                        next_target,
                        step_unwind,
                        in_cleanup,
                        instances,
                        temps,
                        depth + 1,
                    )?;
                    if pos == 0 && !has_own_dtor {
                        return Ok((stmts, term));
                    }
                    next_target = temps.push_block_with_cleanup(stmts, term, in_cleanup)?;
                }
            }
            if has_own_dtor {
                let callee = local_user_drop_callee(tcx, typing_env, t, adt)?;
                let mut_ref_raw = ty::Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, t);
                let receiver = temps.push_uninit_with_raw(
                    ir::Ty::Ref {
                        mutability: ir::Mutability::Mut,
                        pointee: Box::new(model),
                    },
                    Some(mut_ref_raw),
                )?;
                let dst = temps.push_uninit(ir::Ty::Unit)?;
                let stmts = vec![ir::Statement::Assign {
                    local: receiver,
                    value: ir::Rvalue::Ref { mutability: ir::Mutability::Mut, place },
                }];
                let args_ir = vec![ir::Operand::Move { local: receiver }];
                let dtor_unwind = if is_unwind && !live_fields.is_empty() {
                    ir::UnwindAction::Cleanup { block: uw_blocks[0] }
                } else {
                    unwind
                };
                let call_term = match callee {
                    LocalCallTarget::Def(callee) => RawTerminator::LocalCall {
                        callee,
                        args: args_ir,
                        dst,
                        target: Some(next_target),
                        unwind: dtor_unwind,
                    },
                    LocalCallTarget::Instance(instance) => RawTerminator::InstanceCall {
                        slot: instance_slot(instances, instance),
                        args: args_ir,
                        dst,
                        target: Some(next_target),
                        unwind: dtor_unwind,
                    },
                };
                return Ok((stmts, call_term));
            }
            Ok((Vec::new(), RawTerminator::Resolved(ir::Terminator::Goto { block: target })))
        }
        ty::Adt(adt, args) if adt.is_enum() => {
            let has_own_dtor = adt.has_dtor(tcx);
            let mut variant_drops: Vec<(usize, u128, Vec<(usize, ty::Ty<'tcx>, ir::Ty)>)> =
                Vec::new();
            for (v_idx, variant) in adt.variants().iter_enumerated() {
                let mut live_fields = Vec::new();
                for (f_idx, field) in variant.fields.iter().enumerate() {
                    let fty = tcx
                        .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                        .map_err(|err| {
                            format!("unnormalizable enum field of {t:?} in drop glue: {err:?}")
                        })?;
                    if fty.needs_drop(tcx, typing_env) {
                        let f_model = ty(tcx, fty)?;
                        live_fields.push((f_idx, fty, f_model));
                    } else if model_needs_drop_ignoring_manually_drop(
                        tcx,
                        typing_env,
                        fty,
                        &mut Vec::new(),
                    )? {
                        return Err(format!(
                            "Drop of {t:?}: variant {:?} field {f_idx} disagrees with rustc \
                             needs_drop",
                            v_idx
                        ));
                    }
                }
                if !live_fields.is_empty() {
                    let discr_val = match &model {
                        ir::Ty::Option { .. } => v_idx.as_usize() as u128,
                        _ => adt.discriminant_for_variant(tcx, v_idx).val,
                    };
                    variant_drops.push((v_idx.as_usize(), discr_val, live_fields));
                }
            }

            let mut after_self_target = target;
            let mut dtor_unwind = unwind;
            if !variant_drops.is_empty() {
                if matches!(place.projection.first(), Some(ir::PlaceElem::Deref)) {
                    return Err(format!(
                        "Drop of enum with elaborated variant glue behind `&mut` dereference \
                         ({t:?}) is unsupported"
                    ));
                }
                let discr_int_ty = match &model {
                    ir::Ty::Option { .. } => IntTy { width: IntWidth::Isize, signed: true },
                    ir::Ty::AdtEnum(aty) => aty.layout().discr(),
                    ir::Ty::Enum(ety) => ety.discr(),
                    ir::Ty::RecAdt { defn, .. } => match &**defn {
                        ir::Ty::AdtEnum(aty) => aty.layout().discr(),
                        _ => {
                            return Err(format!(
                                "Drop of unexpected recursive enum model ({t:?}) is unsupported"
                            ));
                        }
                    },
                    _ => {
                        return Err(format!(
                            "Drop of unexpected enum model ({t:?}) is unsupported"
                        ));
                    }
                };
                let can_move_single_field_root = place.projection.is_empty()
                    && !has_own_dtor
                    && (place.local as usize >= body.local_decls.len()
                        || !is_local_address_taken(body, place.local));
                let can_move_nested_field_chain = matches!(
                    place.projection.first(),
                    Some(ir::PlaceElem::Field { .. })
                ) && place.projection.iter().all(|e| {
                    matches!(e, ir::PlaceElem::Field { .. } | ir::PlaceElem::Downcast { .. })
                });

                let build_variant_switch =
                    |sw_target: u32,
                     sw_unwind: ir::UnwindAction,
                     sw_cleanup: bool,
                     sw_chain_unwind: bool,
                     instances: &mut Vec<ty::Instance<'tcx>>,
                     temps: &mut ClosureTemps<'tcx>|
                     -> Result<(Vec<ir::Statement>, RawTerminator)> {
                        let mut switch_targets = Vec::with_capacity(variant_drops.len());
                        for (v_idx, discr_val, live_fields) in &variant_drops {
                            let v_idx = *v_idx;
                            let total_variant_fields =
                                adt.variant(VariantIdx::from_usize(v_idx)).fields.len();
                            let elaborate_vfield = |f_idx: usize,
                                                    fty: ty::Ty<'tcx>,
                                                    f_model: ir::Ty,
                                                    step_target: u32,
                                                    step_unwind: ir::UnwindAction,
                                                    step_cleanup: bool,
                                                    instances: &mut Vec<ty::Instance<'tcx>>,
                                                    temps: &mut ClosureTemps<'tcx>|
                             -> Result<(Vec<ir::Statement>, RawTerminator)> {
                                let vfp =
                                    place_with_variant_field(&place, v_idx, f_idx, f_model.clone());
                                let is_pure_modeled = check_drop_glue_tree(
                                    tcx,
                                    typing_env,
                                    fty,
                                    &mut Vec::new(),
                                )
                                .is_ok();
                                let move_out = !is_pure_modeled
                                    && ((can_move_single_field_root
                                        && total_variant_fields == 1
                                        && f_idx == 0)
                                        || can_move_nested_field_chain);
                                if move_out {
                                    let tmp = temps.push_uninit_with_raw(f_model, Some(fty))?;
                                    let mut stmts = vec![ir::Statement::Assign {
                                        local: tmp,
                                        value: ir::Rvalue::Use {
                                            operand: ir::Operand::MovePlace { place: vfp },
                                            with_retag: false,
                                        },
                                    }];
                                    let (inner_stmts, inner_term) = elaborate_drop(
                                        tcx,
                                        typing_env,
                                        body,
                                        ir::Place { local: tmp, projection: Vec::new() },
                                        fty,
                                        step_target,
                                        step_unwind,
                                        step_cleanup,
                                        instances,
                                        temps,
                                        depth + 1,
                                    )?;
                                    stmts.extend(inner_stmts);
                                    Ok((stmts, inner_term))
                                } else {
                                    elaborate_drop(
                                        tcx,
                                        typing_env,
                                        body,
                                        vfp,
                                        fty,
                                        step_target,
                                        step_unwind,
                                        step_cleanup,
                                        instances,
                                        temps,
                                        depth + 1,
                                    )
                                }
                            };
                            let mut v_uw_blocks = vec![0u32; live_fields.len()];
                            if sw_chain_unwind && live_fields.len() > 1 {
                                let mut uw_next = emit_unwind_exit_block(sw_unwind, temps)?;
                                for pos in (1..live_fields.len()).rev() {
                                    let (f_idx, fty, f_model) = live_fields[pos].clone();
                                    let (stmts, term) = elaborate_vfield(
                                        f_idx,
                                        fty,
                                        f_model,
                                        uw_next,
                                        terminate_in_cleanup,
                                        true,
                                        instances,
                                        temps,
                                    )?;
                                    uw_next =
                                        temps.push_block_with_cleanup(stmts, term, true)?;
                                    v_uw_blocks[pos] = uw_next;
                                }
                            }
                            let mut v_next = sw_target;
                            for pos in (0..live_fields.len()).rev() {
                                let (f_idx, fty, f_model) = live_fields[pos].clone();
                                let step_unwind = if sw_chain_unwind && pos + 1 < live_fields.len()
                                {
                                    ir::UnwindAction::Cleanup { block: v_uw_blocks[pos + 1] }
                                } else {
                                    sw_unwind
                                };
                                let (stmts, term) = elaborate_vfield(
                                    f_idx,
                                    fty,
                                    f_model,
                                    v_next,
                                    step_unwind,
                                    sw_cleanup,
                                    instances,
                                    temps,
                                )?;
                                v_next = temps.push_block_with_cleanup(stmts, term, sw_cleanup)?;
                            }
                            switch_targets.push((*discr_val, v_next));
                        }

                        let discr_local = temps.push_uninit(ir::Ty::Int(discr_int_ty))?;
                        let switch_stmts = vec![ir::Statement::Assign {
                            local: discr_local,
                            value: ir::Rvalue::Discriminant { place: place.clone() },
                        }];
                        let switch_term = RawTerminator::Resolved(ir::Terminator::SwitchInt {
                            operand: ir::Operand::Copy { local: discr_local },
                            targets: switch_targets,
                            otherwise: sw_target,
                        });
                        Ok((switch_stmts, switch_term))
                    };

                let (switch_stmts, switch_term) = build_variant_switch(
                    target,
                    unwind,
                    in_cleanup,
                    is_unwind,
                    instances,
                    temps,
                )?;
                if !has_own_dtor {
                    return Ok((switch_stmts, switch_term));
                }
                after_self_target =
                    temps.push_block_with_cleanup(switch_stmts, switch_term, in_cleanup)?;
                if is_unwind {
                    let uw_exit = emit_unwind_exit_block(unwind, temps)?;
                    let (uw_sw_stmts, uw_sw_term) = build_variant_switch(
                        uw_exit,
                        terminate_in_cleanup,
                        true,
                        false,
                        instances,
                        temps,
                    )?;
                    let uw_sw_bb = temps.push_block_with_cleanup(uw_sw_stmts, uw_sw_term, true)?;
                    dtor_unwind = ir::UnwindAction::Cleanup { block: uw_sw_bb };
                }
            }

            if has_own_dtor {
                let callee = local_user_drop_callee(tcx, typing_env, t, adt)?;
                let mut_ref_raw = ty::Ty::new_mut_ref(tcx, tcx.lifetimes.re_erased, t);
                let receiver = temps.push_uninit_with_raw(
                    ir::Ty::Ref {
                        mutability: ir::Mutability::Mut,
                        pointee: Box::new(model),
                    },
                    Some(mut_ref_raw),
                )?;
                let dst = temps.push_uninit(ir::Ty::Unit)?;
                let stmts = vec![ir::Statement::Assign {
                    local: receiver,
                    value: ir::Rvalue::Ref { mutability: ir::Mutability::Mut, place },
                }];
                let args_ir = vec![ir::Operand::Move { local: receiver }];
                let call_term = match callee {
                    LocalCallTarget::Def(callee) => RawTerminator::LocalCall {
                        callee,
                        args: args_ir,
                        dst,
                        target: Some(after_self_target),
                        unwind: dtor_unwind,
                    },
                    LocalCallTarget::Instance(instance) => RawTerminator::InstanceCall {
                        slot: instance_slot(instances, instance),
                        args: args_ir,
                        dst,
                        target: Some(after_self_target),
                        unwind: dtor_unwind,
                    },
                };
                return Ok((stmts, call_term));
            }
            Ok((Vec::new(), RawTerminator::Resolved(ir::Terminator::Goto { block: target })))
        }
        _ => Err(format!("unsupported type in elaborated drop glue: {t:?}")),
    }
}

/// Whether `t` mentions, through its type arguments or (transitively) the
/// fields of its ADTs, an ADT with a `Drop` impl other than the modeled
/// `Vec`/`Box` handles.
#[cfg(test)]
pub(super) fn mentions_user_dtor<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<ty::Ty<'tcx>>,
) -> bool {
    for arg in t.walk() {
        let Some(inner) = arg.as_type() else {
            continue;
        };
        let ty::Adt(adt, args) = *inner.kind() else {
            continue;
        };
        if visiting.contains(&inner) {
            continue;
        }
        if is_modeled_vec_or_box(tcx, inner) {
            continue;
        }
        if adt.has_dtor(tcx) {
            return true;
        }
        visiting.push(inner);
        for field in adt.all_fields() {
            let Ok(field_ty) = tcx.try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
            else {
                return true;
            };
            if mentions_user_dtor(tcx, typing_env, field_ty, visiting) {
                return true;
            }
        }
    }
    false
}

/// Refuse a dropped type `t` (with drop glue) whose glue the model does not
/// run exactly. The destructor of a type "consists of: 1. If `T: Drop`,
/// calling `<T as core::ops::Drop>::drop` 2. Recursively running the
/// destructor of all of its fields", so this walks every type the glue
/// reaches:
///
/// - `Vec<T>` and `Box<P>` (with the `Global` allocator) are the only `Drop`
///   impls the model runs (`Trusted.MirSemantics.dropVecV2` and `dropBoxV2`);
///   their elements or pointee are walked in turn.
/// - Any other ADT with a `Drop` impl (`has_dtor`) reached here, and
///   `ManuallyDrop` around a payload with drop glue, are refused. (A struct
///   that is itself dropped and whose whole glue is its crate-local
///   `Drop::drop` is lowered to that call before this walk:
///   [`direct_user_drop_callee`].)
/// - `Option<T>` has no `Drop` impl, so its glue drops the payload of `Some`
///   (`Trusted.MirSemantics.dropGlueV2`); the payload is walked in turn.
/// - Tuples, arrays, slices, and crate-local structs are walked field by
///   field. A non-recursive payload enum (`Result` or a crate-local enum)
///   drops the fields of its active variant (`dropGlueV2`), so the fields of
///   every variant are walked. References, raw pointers, and scalars end the
///   walk because their glue is empty. Every other type is refused.
/// - A self-recursive struct or payload enum runs the same glue through
///   `Trusted.MirSemantics.dropGlueFuelV2`. Its fields are walked once:
///   `visiting` holds the ADTs on the current path, and re-entering one (the
///   back edge under a `Box` or `Vec`) ends the walk, since its glue is the
///   glue already being checked.
///
/// https://github.com/rust-lang/reference/blob/ad35aca481751a06afeb23820a672b0f3b11a476/src/destructors.md?plain=1#L7-L15
pub(super) fn check_drop_glue_tree<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<ty::Ty<'tcx>>,
) -> Result<()> {
    match *t.kind() {
        ty::Bool
        | ty::Char
        | ty::Int(_)
        | ty::Uint(_)
        | ty::Float(_)
        | ty::FnDef(..)
        | ty::FnPtr(..)
        | ty::Never
        | ty::Ref(..)
        | ty::RawPtr(..) => Ok(()),
        ty::Tuple(fields) => {
            for field in fields {
                check_drop_glue_tree(tcx, typing_env, field, visiting)?;
            }
            Ok(())
        }
        ty::Array(elem, _) | ty::Slice(elem) => {
            check_drop_glue_tree(tcx, typing_env, elem, visiting)
        }
        ty::Adt(adt, args) => {
            if adt.is_manually_drop() {
                if !is_core_manually_drop_adt(tcx, adt) {
                    return Err(format!(
                        "Drop of non-sysroot ManuallyDrop ({t:?}) is unsupported"
                    ));
                }
                let _ = ty(tcx, t)?;
                let inner_raw = args
                    .first()
                    .and_then(|arg| arg.as_type())
                    .ok_or_else(|| {
                        format!("missing ManuallyDrop type argument in drop glue: {t:?}")
                    })?;
                let inner = tcx
                    .try_normalize_erasing_regions(typing_env, ty::Unnormalized::new(inner_raw))
                    .map_err(|_| {
                        format!("unnormalizable ManuallyDrop payload in drop glue: {t:?}")
                    })?;
                let inner_model = ty(tcx, inner)?;
                // Without a drop-suppression flag on `MirTy.struct_`, Lean's
                // `dropGlueV2` on a live composite drop would descend into the
                // wrapped field. Admit `ManuallyDrop<U>` inside a live drop
                // only when `U` itself has no drop glue; fail closed otherwise.
                if inner.needs_drop(tcx, typing_env) || inner_model.needs_drop_v2() {
                    return Err(format!(
                        "Drop of a composite type containing ManuallyDrop with drop-bearing \
                         payload ({t:?}) is unsupported"
                    ));
                }
                return Ok(());
            }
            // A back edge of a self-recursive type: its glue is the one being
            // checked further up the path.
            if visiting.contains(&t) {
                return Ok(());
            }
            let model = ty(tcx, t)?;
            match model {
                ir::Ty::Vec { .. } | ir::Ty::Box { .. } => {
                    let Some(inner) = args.first().and_then(|arg| arg.as_type()) else {
                        return Err(format!("unsupported owned handle type in drop glue: {t:?}"));
                    };
                    check_drop_glue_tree(tcx, typing_env, inner, visiting)
                }
                ir::Ty::Option { .. } => {
                    let Some(payload) = args.first().and_then(|arg| arg.as_type()) else {
                        return Err(format!("unsupported Option type in drop glue: {t:?}"));
                    };
                    check_drop_glue_tree(tcx, typing_env, payload, visiting)
                }
                // `ty(tcx, t)` already verified `!adt.has_dtor(tcx)`, and Rust
                // never drops union fields automatically.
                ir::Ty::Union(_) => Ok(()),
                _ => {
                    if adt.has_dtor(tcx) {
                        return Err(format!(
                            "Drop of a type with a Drop impl ({t:?}) is unsupported"
                        ));
                    }
                    visiting.push(t);
                    let result = adt.all_fields().try_for_each(|field| {
                        let field_ty = tcx
                            .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                            .map_err(|err| {
                                format!("unnormalizable field of {t:?} in drop glue: {err:?}")
                            })?;
                        check_drop_glue_tree(tcx, typing_env, field_ty, visiting)
                    });
                    visiting.pop();
                    result
                }
            }
        }
        _ => Err(format!("unsupported type in drop glue: {t:?}")),
    }
}
