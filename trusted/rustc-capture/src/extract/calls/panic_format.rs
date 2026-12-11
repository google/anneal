// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Erasure of `format_args!` setup feeding diverging sysroot
//! `core::panicking::*` sinks.

use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt, TypingEnv};

use crate::ctfe;
use crate::extract::Result;
use crate::extract::drops::{UnwindMode, unwind_action};
use crate::extract::places::place;
use crate::extract::rvalues::operand;
use crate::ir;

use super::{
    admit_core_panicking_abort, check_call_source, core_def_path, direct_core_call_callee,
    is_core_option,
};

pub(crate) struct PanicFormatErasure {
    pub(crate) erased_blocks: Vec<bool>,
    pub(crate) erased_locals: Vec<bool>,
    /// For each erased block, the `CoreCallOp::PanicAbort` terminator it
    /// lowers to instead of `Terminator::Unsupported` (see
    /// [`compute_panic_abort_lowering`]).
    pub(crate) abort_terminators: Vec<Option<ir::Terminator>>,
    /// Erased locals that are the `!` destination of some terminator in
    /// `abort_terminators`; they keep type `!` rather than `()`.
    pub(crate) never_locals: Vec<bool>,
}

impl PanicFormatErasure {
    pub(crate) fn is_erased_storage_stmt(&self, kind: &mir::StatementKind<'_>) -> bool {
        matches!(
            kind,
            mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                if self.erased_locals[l.as_usize()]
        )
    }
}

/// Diverging sysroot `core::panicking::*` sinks whose `format_args!` setup tail
/// (`core::fmt::Arguments` / `core::fmt::rt::Argument` / `AssertKind`) can be
/// erased to [`ir::Terminator::Unsupported`] (or, for the subset that
/// [`compute_panic_abort_lowering`] admits, to `ir::CoreCallOp::PanicAbort`).
///
/// Under `std`, `std::rt::panic_fmt` and `std::rt::panic_display` are
/// re-exports of `core::panicking::{panic_fmt, panic_display}`
/// (`library/std/src/rt.rs:21`, `rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), so [`direct_core_call_callee`]
/// resolves them to sysroot `core` as well. Plain `core::panicking::panic` and
/// `core::panicking::panic_nounwind` are omitted so `-Cpanic=abort` continues
/// lowering them to [`ir::CoreCallOp::PanicAbort`].
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/panicking.rs#L60-L410
fn is_panic_format_sink<'tcx>(tcx: TyCtxt<'tcx>, func: &mir::Operand<'tcx>) -> bool {
    let Some((_, _, path)) = direct_core_call_callee(tcx, func) else {
        return false;
    };
    matches!(
        path.as_str(),
        "core::panicking::panic_fmt"
            | "core::panicking::panic_nounwind_fmt"
            | "core::panicking::panic_display"
            | "core::panicking::unreachable_display"
            | "core::panicking::const_panic_fmt"
            | "core::panicking::assert_failed"
            | "core::panicking::assert_matches_failed"
    )
}

/// Pure formatting constructors in sysroot `core::fmt` (`Arguments::*` and
/// `rt::Argument::*`) that build arguments solely for a diverging panic sink.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/rt.rs#L89-L135
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L729-L825
fn is_panic_format_helper_call<'tcx>(tcx: TyCtxt<'tcx>, func: &mir::Operand<'tcx>) -> bool {
    let Some((callee_did, _, path)) = direct_core_call_callee(tcx, func) else {
        return false;
    };
    if !path.starts_with("core::fmt::") {
        return false;
    }
    let out_ty = tcx.fn_sig(callee_did).instantiate_identity().skip_binder().output();
    let ty::Adt(adt, _) = *out_ty.kind() else {
        return false;
    };
    matches!(
        core_def_path(tcx, adt.did()).as_deref(),
        Some("core::fmt::Arguments" | "core::fmt::rt::Argument")
    )
}

fn is_erased_panic_format_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    op: &mir::Operand<'tcx>,
) -> bool {
    match op {
        mir::Operand::Copy(_) | mir::Operand::Move(_) => true,
        mir::Operand::Constant(_) => {
            ctfe::check_diverging_call_no_location(tcx, typing_env, body, op, &[]).is_ok()
        }
        mir::Operand::RuntimeChecks(_) => true,
    }
}

fn is_erased_panic_format_stmt<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    stmt: &mir::Statement<'tcx>,
) -> bool {
    match &stmt.kind {
        mir::StatementKind::StorageLive(_)
        | mir::StatementKind::StorageDead(_)
        | mir::StatementKind::PlaceMention(_)
        | mir::StatementKind::Nop
        | mir::StatementKind::FakeRead(_)
        | mir::StatementKind::AscribeUserType(..)
        | mir::StatementKind::Coverage(_)
        | mir::StatementKind::ConstEvalCounter
        | mir::StatementKind::BackwardIncompatibleDropHint { .. } => true,
        mir::StatementKind::Assign(assign) => {
            let (dst, rv) = &**assign;
            if !dst.projection.is_empty() || dst.local.as_usize() <= body.arg_count {
                return false;
            }
            match rv {
                mir::Rvalue::Use(op, _) | mir::Rvalue::Repeat(op, _) => {
                    is_erased_panic_format_operand(tcx, typing_env, body, op)
                }
                mir::Rvalue::Ref(_, mir::BorrowKind::Shared, _) => true,
                mir::Rvalue::Cast(
                    mir::CastKind::PointerCoercion(
                        rustc_middle::ty::adjustment::PointerCoercion::Unsize,
                        _,
                    )
                    | mir::CastKind::PtrToPtr,
                    op,
                    _,
                ) => is_erased_panic_format_operand(tcx, typing_env, body, op),
                mir::Rvalue::Aggregate(agg_kind, ops) => {
                    let agg_ok = match &**agg_kind {
                        mir::AggregateKind::Tuple | mir::AggregateKind::Array(_) => true,
                        mir::AggregateKind::Adt(adt_did, _, _, _, None) => {
                            is_core_option(tcx, *adt_did)
                                || core_def_path(tcx, *adt_did).is_some_and(|p| {
                                    p == "core::panicking::AssertKind"
                                        || p.starts_with("core::fmt::")
                                })
                        }
                        _ => false,
                    };
                    agg_ok
                        && ops
                            .iter()
                            .all(|op| is_erased_panic_format_operand(tcx, typing_env, body, op))
                }
                _ => false,
            }
        }
        _ => false,
    }
}

/// Identify unconditionally diverging panic-formatting subgraphs
/// (`format_args!` and `assert_eq!`/`assert_matches!` formatting tails leading
/// solely to a diverging `core::panicking::*` sink) and, when
/// `erased_cleanup_blocks` is `Some(...)` (under `-Cpanic=abort` for Rust-ABI
/// bodies), validated dead `is_cleanup` blocks so their blocks lower to
/// [`ir::Terminator::Unsupported`] and their purely erased-only temporaries
/// lower to `()` in [`crate::extract::body_inner`] (bypassing
/// [`ir::dead_local_ty`], which keeps supported dead locals such as `&[u8]`
/// that would otherwise violate Profile v2 ref/raw-pointer mixing checks).
///
/// Soundness: every panic-erased block has only pure formatting/setup
/// statements and unconditionally reaches a diverging panic sink
/// (`Terminator::Unsupported`), and every erased cleanup block lies strictly
/// on a dead unwind path under `-Cpanic=abort` (verified unreachable from
/// normal edges by [`crate::extract::drops::validate_dead_cleanup_blocks`]);
/// both fault `.unsupported` in `Trusted.MirSemantics` if ever reached. The
/// exception is the subset of panic-erased blocks that
/// [`compute_panic_abort_lowering`] admits, which abort instead.
/// `eval_required_consts`, `check_call_source`, and
/// `ctfe::check_diverging_call_no_location` still enforce compile-time constant
/// validity, `CallSource::Use` rejection, and `Location` hygiene.
pub(crate) fn compute_panic_format_erasure<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    unwind_mode: UnwindMode<'_>,
) -> Result<PanicFormatErasure> {
    use mir::visit::Visitor;
    let block_count = body.basic_blocks.len();
    let mut erased_blocks = vec![false; block_count];
    let erased_cleanup_blocks = unwind_mode.erased_cleanup_blocks();
    let is_erased_cleanup = |bb: mir::BasicBlock| {
        erased_cleanup_blocks
            .is_some_and(|blocks| blocks.get(bb.as_usize()).copied().unwrap_or(false))
    };

    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if is_erased_cleanup(bb) {
            continue;
        }
        let Some(term) = &data.terminator else {
            continue;
        };
        let mir::TerminatorKind::Call {
            func,
            args,
            destination,
            target: None,
            unwind,
            call_source,
            ..
        } = &term.kind
        else {
            continue;
        };
        if !is_panic_format_sink(tcx, func) {
            continue;
        }
        check_call_source(*call_source)?;
        if unwind_action(*unwind, "call", unwind_mode).is_err()
            || !destination.projection.is_empty()
        {
            continue;
        }
        ctfe::check_diverging_call_no_location(tcx, typing_env, body, func, args)?;
        if data
            .statements
            .iter()
            .all(|stmt| is_erased_panic_format_stmt(tcx, typing_env, body, stmt))
        {
            erased_blocks[bb.as_usize()] = true;
        }
    }

    let mut changed = true;
    while changed {
        changed = false;
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            if is_erased_cleanup(bb) || erased_blocks[bb.as_usize()] {
                continue;
            }
            let Some(term) = &data.terminator else {
                continue;
            };
            let reaches_erased = match &term.kind {
                mir::TerminatorKind::Goto { target }
                | mir::TerminatorKind::FalseEdge {
                    real_target: target,
                    ..
                }
                | mir::TerminatorKind::FalseUnwind {
                    real_target: target,
                    ..
                } => erased_blocks[target.as_usize()],
                mir::TerminatorKind::Call {
                    func,
                    args,
                    destination,
                    target: Some(target),
                    unwind,
                    call_source,
                    ..
                } if erased_blocks[target.as_usize()] && is_panic_format_helper_call(tcx, func) => {
                    check_call_source(*call_source)?;
                    unwind_action(*unwind, "call", unwind_mode).is_ok()
                        && destination.projection.is_empty()
                        && destination.local.as_usize() > body.arg_count
                        && ctfe::check_diverging_call_no_location(tcx, typing_env, body, func, args)
                            .is_ok()
                }
                _ => false,
            };
            if reaches_erased
                && data
                    .statements
                    .iter()
                    .all(|stmt| is_erased_panic_format_stmt(tcx, typing_env, body, stmt))
            {
                erased_blocks[bb.as_usize()] = true;
                changed = true;
            }
        }
    }

    if let Some(cleanup_blocks) = erased_cleanup_blocks {
        for (erased, &is_cleanup) in erased_blocks.iter_mut().zip(cleanup_blocks) {
            if is_cleanup {
                *erased = true;
            }
        }
    }

    struct LocalRecorder(Vec<bool>);
    impl<'tcx> Visitor<'tcx> for LocalRecorder {
        fn visit_local(
            &mut self,
            local: mir::Local,
            _context: mir::visit::PlaceContext,
            _location: mir::Location,
        ) {
            self.0[local.as_usize()] = true;
        }
    }
    let local_count = body.local_decls.len();
    let mut in_erased = LocalRecorder(vec![false; local_count]);
    let mut in_non_erased_use = LocalRecorder(vec![false; local_count]);
    for (block, data) in body.basic_blocks.iter_enumerated() {
        let target = if erased_blocks[block.as_usize()] {
            &mut in_erased
        } else {
            &mut in_non_erased_use
        };
        for (statement_index, stmt) in data.statements.iter().enumerate() {
            if !matches!(
                stmt.kind,
                mir::StatementKind::StorageLive(_) | mir::StatementKind::StorageDead(_)
            ) {
                target.visit_statement(stmt, mir::Location { block, statement_index });
            }
        }
        if let Some(term) = &data.terminator {
            target.visit_terminator(
                term,
                mir::Location {
                    block,
                    statement_index: data.statements.len(),
                },
            );
        }
    }
    let erased_locals: Vec<bool> = (0..local_count)
        .map(|idx| idx > body.arg_count && in_erased.0[idx] && !in_non_erased_use.0[idx])
        .collect();
    let mut abort_terminators = vec![None; block_count];
    let mut never_locals = vec![false; local_count];
    if admit_core_panicking_abort(tcx) {
        abort_terminators = compute_panic_abort_lowering(
            tcx,
            typing_env,
            body,
            unwind_mode,
            &erased_blocks,
            &erased_locals,
        )?;
        for term in abort_terminators.iter().flatten() {
            if let ir::Terminator::CoreCall { dst, .. } = term {
                never_locals[dst.local as usize] = true;
            }
        }
    }
    Ok(PanicFormatErasure {
        erased_blocks,
        erased_locals,
        abort_terminators,
        never_locals,
    })
}

/// Whether `func` is sysroot `core::fmt::Arguments::from_str` or
/// `from_str_nonconst`, which build the static-string representation of
/// `Arguments` that `format_args!` emits for a message without arguments.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/fmt/mod.rs#L737-L823
fn is_arguments_from_str<'tcx>(tcx: TyCtxt<'tcx>, func: &mir::Operand<'tcx>) -> bool {
    let Some((callee, _, _)) = direct_core_call_callee(tcx, func) else {
        return false;
    };
    let Some(impl_did) = tcx.impl_of_assoc(callee) else {
        return false;
    };
    if tcx.associated_item(callee).trait_item_def_id().is_some() {
        return false;
    }
    let self_ty = tcx.type_of(impl_did).instantiate_identity().skip_norm_wip();
    let ty::Adt(adt, _) = *self_ty.kind() else {
        return false;
    };
    core_def_path(tcx, adt.did()).as_deref() == Some("core::fmt::Arguments")
        && matches!(tcx.item_name(callee).as_str(), "from_str" | "from_str_nonconst")
}

/// Whether `op` is a constant of type `&str`.
fn is_str_constant(op: &ir::Operand) -> bool {
    matches!(
        op,
        ir::Operand::Constant {
            ty: ir::Ty::Ref {
                mutability: ir::Mutability::Shared,
                pointee,
            },
            ..
        } if **pointee == ir::Ty::Str
    )
}

/// The `&'static str` message of an admitted sink, or `None` if the diverging
/// call is not one: `core::panicking::panic_fmt(args)`, where `args` is a
/// local that no statement assigns and that exactly one call defines, an
/// `Arguments::from_str(s)` or `Arguments::from_str_nonconst(s)` call in a
/// block of the sink's region with a constant `&str` operand `s`.
///
/// `panic_fmt(Arguments::from_str(s))` is the body of
/// `core::panicking::panic(s)`, which capture lowers to
/// `CoreCallOp::PanicAbort` with operand `s`; this lowers it the same way.
/// Captured crates cannot call `panic_fmt` directly (`core::panicking` is
/// behind the `panic_internals` feature, which capture always refuses), so
/// `s` is always the literal that `format_args!` passes; the checks on
/// `args` and `s` keep that assumption from being load-bearing.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/core/src/panicking.rs#L138-L151
fn abort_sink_message<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    in_region: impl Fn(mir::BasicBlock) -> bool,
    func: &mir::Operand<'tcx>,
    args: &[rustc_span::Spanned<mir::Operand<'tcx>>],
) -> Option<ir::Operand> {
    let (_, generic_args, path) = direct_core_call_callee(tcx, func)?;
    let [arg] = args else {
        return None;
    };
    if path != "core::panicking::panic_fmt" || !generic_args.is_empty() {
        return None;
    }
    let (mir::Operand::Copy(fmt) | mir::Operand::Move(fmt)) = &arg.node else {
        return None;
    };
    let fmt = fmt.as_local()?;
    let mut message = None;
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if data.statements.iter().any(
            |stmt| matches!(&stmt.kind, mir::StatementKind::Assign(a) if a.0.local == fmt),
        ) {
            return None;
        }
        let Some(mir::TerminatorKind::Call {
            func, args, destination, ..
        }) = data.terminator.as_ref().map(|t| &t.kind)
        else {
            continue;
        };
        if destination.local != fmt {
            continue;
        }
        let [s] = &args[..] else {
            return None;
        };
        if message.is_some()
            || !destination.projection.is_empty()
            || !in_region(bb)
            || !is_arguments_from_str(tcx, func)
        {
            return None;
        }
        let op = operand(tcx, typing_env, &s.node).ok()?;
        if !is_str_constant(&op) {
            return None;
        }
        message = Some(op);
    }
    message
}

/// Under an eligible `-Cpanic=abort` capture ([`admit_core_panicking_abort`]),
/// select the erased panic-formatting blocks that lower to a diverging
/// `CoreCallOp::PanicAbort` (terminating as `.aborted`) instead of
/// `Terminator::Unsupported`.
///
/// The erased blocks that reach one diverging sink form a region (each erased
/// block has a single successor until the sink). Every block of a region
/// lowers to the same `PanicAbort` when the sink is admitted
/// ([`abort_sink_message`]), every statement in the region is a storage
/// marker or `Nop`, and every call in the region is an
/// [`is_arguments_from_str`] call; otherwise the whole
/// region stays `Unsupported`. Each block then aborts immediately, which
/// matches the program: the dropped steps only change the storage of locals
/// of the current frame and build `Arguments` values from `&'static str`s
/// (which `Arguments::from_str` stores without reading), and the sink never
/// returns.
///
/// Panics whose message has arguments stay `Unsupported`. Their arguments are
/// read only after `panic_fmt` is called, outside the model, but before the
/// process aborts: without a crate-local `#[panic_handler]`, `std`'s handler
/// runs the panic hook first, and the default hook formats the message. Those
/// reads can be undefined behavior (for example, of a `bool` local whose
/// byte a raw-pointer write made invalid), and a user `Display` or `Debug`
/// implementation can loop or exhibit undefined behavior, none of which an
/// abort would model.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/library/std/src/panicking.rs#L776-L840
///
/// The `!` destination of the sink must be an erased-only local so that, in
/// lowered MIR, it has no storage markers and is live in every block that
/// aborts into it.
fn compute_panic_abort_lowering<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    unwind_mode: UnwindMode<'_>,
    erased_blocks: &[bool],
    erased_locals: &[bool],
) -> Result<Vec<Option<ir::Terminator>>> {
    let block_count = body.basic_blocks.len();
    let erased_cleanup_blocks = unwind_mode.erased_cleanup_blocks();
    let is_region_block = |bb: mir::BasicBlock| {
        erased_blocks[bb.as_usize()]
            && !erased_cleanup_blocks
                .is_some_and(|blocks| blocks.get(bb.as_usize()).copied().unwrap_or(false))
    };
    // For each erased non-cleanup block: its successor within the erased
    // region (`None` at a sink) and whether the block is admissible by itself.
    let mut succ = vec![None; block_count];
    let mut own_ok = vec![false; block_count];
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        if !is_region_block(bb) {
            continue;
        }
        let storage_only = data.statements.iter().all(|stmt| {
            matches!(
                stmt.kind,
                mir::StatementKind::StorageLive(_)
                    | mir::StatementKind::StorageDead(_)
                    | mir::StatementKind::Nop
                    | mir::StatementKind::FakeRead(_)
                    | mir::StatementKind::AscribeUserType(..)
                    | mir::StatementKind::Coverage(_)
                    | mir::StatementKind::ConstEvalCounter
                    | mir::StatementKind::BackwardIncompatibleDropHint { .. }
            )
        });
        let term_ok = match data.terminator.as_ref().map(|t| &t.kind) {
            Some(
                mir::TerminatorKind::Goto { target }
                | mir::TerminatorKind::FalseEdge {
                    real_target: target,
                    ..
                }
                | mir::TerminatorKind::FalseUnwind {
                    real_target: target,
                    ..
                },
            ) => {
                succ[bb.as_usize()] = Some(*target);
                true
            }
            Some(mir::TerminatorKind::Call {
                func,
                target: Some(target),
                ..
            }) => {
                succ[bb.as_usize()] = Some(*target);
                is_arguments_from_str(tcx, func)
            }
            Some(mir::TerminatorKind::Call { target: None, .. }) => true,
            _ => false,
        };
        own_ok[bb.as_usize()] = storage_only && term_ok;
    }
    // The erasure only adds a block whose successor is already erased, so
    // following successors reaches a sink within `block_count` steps.
    let sink_of = |bb: mir::BasicBlock| {
        let mut cur = bb;
        for _ in 0..=block_count {
            match succ[cur.as_usize()] {
                Some(next) => cur = next,
                None => return Some(cur),
            }
        }
        None
    };
    let sinks: Vec<Option<mir::BasicBlock>> = body
        .basic_blocks
        .indices()
        .map(|bb| if is_region_block(bb) { sink_of(bb) } else { None })
        .collect();
    let mut sink_term = vec![None; block_count];
    for (bb, data) in body.basic_blocks.iter_enumerated() {
        let Some(mir::TerminatorKind::Call {
            func,
            args,
            destination,
            target: None,
            unwind,
            ..
        }) = data.terminator.as_ref().map(|t| &t.kind)
        else {
            continue;
        };
        let Some(dst) = destination.as_local() else {
            continue;
        };
        let region_ok = sinks
            .iter()
            .zip(&own_ok)
            .all(|(sink, &ok)| ok || *sink != Some(bb));
        if !is_region_block(bb)
            || !region_ok
            || !erased_locals[dst.as_usize()]
            || !body.local_decls[dst].ty.is_never()
        {
            continue;
        }
        let Ok(unwind) = unwind_action(*unwind, "call", unwind_mode) else {
            continue;
        };
        let in_region = |b: mir::BasicBlock| sinks[b.as_usize()] == Some(bb);
        let Some(message) = abort_sink_message(tcx, typing_env, body, in_region, func, args)
        else {
            continue;
        };
        sink_term[bb.as_usize()] = Some(ir::Terminator::CoreCall {
            op: ir::CoreCallOp::PanicAbort,
            args: vec![message],
            dst: place(tcx, destination)?,
            target: None,
            unwind,
        });
    }
    Ok(sinks
        .iter()
        .map(|sink| sink.and_then(|s| sink_term[s.as_usize()].clone()))
        .collect())
}
