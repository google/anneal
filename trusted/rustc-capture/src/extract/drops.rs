// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_index::IndexSlice;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};

use crate::ir;

use super::Result;
use super::types::ty;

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
/// Under `-Cpanic=unwind` or non-Rust ABIs (`erased_cleanup_blocks = None`),
/// `Cleanup(_)` stays refused fail-closed. Under `-Cpanic=abort` for Rust-ABI
/// bodies (`erased_cleanup_blocks = Some(cleanup_blocks)`), all admitted
/// non-foreign Rust/sysroot calls, `Assert`s, and `Drop`s cannot unwind
/// (`rustc_middle::ty::layout::fn_can_unwind` returns `false` when
/// `!tcx.sess.panic_strategy().unwinds()` for non-foreign items and
/// `AbortUnwindingCalls` rewrites non-unwinding terminators' cleanup actions
/// to `UnwindAction::Unreachable`), so `Cleanup(target)` targeting an erased
/// cleanup block lowers to `ir::UnwindAction::Unreachable`. Returning calls to
/// foreign items (`tcx.is_foreign_item(callee_did)`) pass `None` so any live
/// `Cleanup` edge on an unwinding foreign ABI (such as `extern "C-unwind"` or
/// `extern "system-unwind"`) remains refused fail-closed, while any `Cleanup`
/// edge whose target is not an erased cleanup block also remains refused.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1027-L1055
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/ty/layout.rs#L1236-L1297
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/abort_unwinding_calls.rs#L116-L122
pub(super) fn unwind_action(
    unwind: mir::UnwindAction,
    what: &str,
    erased_cleanup_blocks: Option<&[bool]>,
) -> Result<ir::UnwindAction> {
    match unwind {
        mir::UnwindAction::Continue => Ok(ir::UnwindAction::Continue),
        mir::UnwindAction::Unreachable => Ok(ir::UnwindAction::Unreachable),
        mir::UnwindAction::Terminate(reason) => {
            let reason = match reason {
                mir::UnwindTerminateReason::Abi => ir::UnwindTerminateReason::Abi,
                mir::UnwindTerminateReason::InCleanup => ir::UnwindTerminateReason::InCleanup,
            };
            Ok(ir::UnwindAction::Terminate { reason })
        }
        mir::UnwindAction::Cleanup(target) => {
            if erased_cleanup_blocks.is_some_and(|blocks| {
                blocks.get(target.as_usize()).copied().unwrap_or(false)
            }) {
                Ok(ir::UnwindAction::Unreachable)
            } else {
                Err(format!("cleanup unwinds on {what} are unsupported"))
            }
        }
    }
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

/// Refuse `core::mem::ManuallyDrop` anywhere inside `t`, even when
/// `t.needs_drop()` is `false`.
///
/// `ManuallyDrop<T>` (`#[lang = "manually_drop"]`) suppresses automatic drop
/// glue and is outside the admitted type fragment; checking it explicitly
/// before `!needs_drop` `Drop -> Goto` elision ensures wrapper suppression
/// never bypasses the type boundary.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/mem/manually_drop.rs#L156-L163
pub(super) fn check_no_manually_drop_ty<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    t: ty::Ty<'tcx>,
    visiting: &mut Vec<ty::Ty<'tcx>>,
) -> Result<()> {
    match *t.kind() {
        ty::Tuple(fields) => {
            for field in fields {
                check_no_manually_drop_ty(tcx, typing_env, field, visiting)?;
            }
            Ok(())
        }
        ty::Array(elem, _) | ty::Slice(elem) => {
            check_no_manually_drop_ty(tcx, typing_env, elem, visiting)
        }
        ty::Adt(adt, args) => {
            if adt.is_manually_drop() {
                return Err(format!(
                    "Drop of a type containing ManuallyDrop ({t:?}) is unsupported"
                ));
            }
            if visiting.contains(&t) {
                return Ok(());
            }
            visiting.push(t);
            let result = adt.all_fields().try_for_each(|field| {
                let field_ty = tcx
                    .try_normalize_erasing_regions(typing_env, field.ty(tcx, args))
                    .map_err(|err| {
                        format!("unnormalizable field of {t:?} in drop check: {err:?}")
                    })?;
                check_no_manually_drop_ty(tcx, typing_env, field_ty, visiting)
            });
            visiting.pop();
            result
        }
        _ => Ok(()),
    }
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
/// - Any other ADT with a `Drop` impl (`has_dtor`), and `ManuallyDrop`, are
///   refused.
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
                return Err(format!(
                    "Drop of a type containing ManuallyDrop ({t:?}) is unsupported"
                ));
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
