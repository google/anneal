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
use crate::extract::drops::unwind_action;

use super::{check_call_source, core_def_path, direct_core_call_callee, is_core_option};

pub(in crate::extract) struct PanicFormatErasure {
    pub(in crate::extract) erased_blocks: Vec<bool>,
    pub(in crate::extract) erased_locals: Vec<bool>,
}

impl PanicFormatErasure {
    pub(in crate::extract) fn is_erased_storage_stmt(&self, kind: &mir::StatementKind<'_>) -> bool {
        matches!(
            kind,
            mir::StatementKind::StorageLive(l) | mir::StatementKind::StorageDead(l)
                if self.erased_locals[l.as_usize()]
        )
    }
}

/// Diverging sysroot `core::panicking::*` sinks whose `format_args!` setup tail
/// (`core::fmt::Arguments` / `core::fmt::rt::Argument` / `AssertKind`) can be
/// erased to [`ir::Terminator::Unsupported`].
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
        mir::Operand::RuntimeChecks(_) => false,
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
        | mir::StatementKind::Nop => true,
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
/// both fault `.unsupported` in `Trusted.MirSemantics` if ever reached.
/// `eval_required_consts`, `check_call_source`, and
/// `ctfe::check_diverging_call_no_location` still enforce compile-time constant
/// validity, `CallSource::Use` rejection, and `Location` hygiene.
pub(in crate::extract) fn compute_panic_format_erasure<'tcx>(
    tcx: TyCtxt<'tcx>,
    typing_env: TypingEnv<'tcx>,
    body: &mir::Body<'tcx>,
    erased_cleanup_blocks: Option<&[bool]>,
) -> Result<PanicFormatErasure> {
    use mir::visit::Visitor;
    let block_count = body.basic_blocks.len();
    let mut erased_blocks = vec![false; block_count];
    let is_erased_cleanup = |bb: mir::BasicBlock| {
        erased_cleanup_blocks.is_some_and(|blocks| blocks.get(bb.as_usize()).copied().unwrap_or(false))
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
        if unwind_action(*unwind, "call", erased_cleanup_blocks).is_err()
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
                mir::TerminatorKind::Goto { target } => erased_blocks[target.as_usize()],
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
                    unwind_action(*unwind, "call", erased_cleanup_blocks).is_ok()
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
    let erased_locals = (0..local_count)
        .map(|idx| idx > body.arg_count && in_erased.0[idx] && !in_non_erased_use.0[idx])
        .collect();
    Ok(PanicFormatErasure {
        erased_blocks,
        erased_locals,
    })
}
