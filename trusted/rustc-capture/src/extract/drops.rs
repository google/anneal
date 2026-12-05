// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};

use crate::ir;

use super::Result;
use super::types::ty;

/// Translate a non-cleanup `UnwindAction` 1:1 into [`ir::UnwindAction`].
///
/// Upstream: `Continue` is "No action is to be taken. Continue unwinding.",
/// `Unreachable` "Triggers undefined behavior if unwind happens.",
/// `Terminate(UnwindTerminateReason)` "Terminates the execution if unwind
/// happens.", and `Cleanup(BasicBlock)` names "Cleanups to be done."
/// `-Cpanic=abort` bodies carry `Unreachable`, and bodies that cannot unwind
/// through their ABI carry `Terminate(Abi)`. Each is preserved rather than
/// normalized to `Continue`, and `UnwindTerminateReason` (`Abi` vs
/// `InCleanup`) is preserved in the capture IR/JSON while
/// `Trusted.MirAst.UnwindAction.terminate` has no reason field. `Cleanup`
/// stays refused: cleanup blocks are refused separately and have no Profile v2
/// interpretation.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_middle/src/mir/syntax.rs#L1027-L1055
pub(super) fn unwind_action(unwind: mir::UnwindAction, what: &str) -> Result<ir::UnwindAction> {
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
        mir::UnwindAction::Cleanup(_) => Err(format!("cleanup unwinds on {what} are unsupported")),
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
