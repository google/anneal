// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Verification of sysroot `core::num` arithmetic calls whose MIR is
//! checked against the captured sysroot body.

use rustc_abi::ExternAbi;
use rustc_middle::mir;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::def_id::DefId;

use crate::extract::types::int_ty;
use crate::extract::{Result, codegen_attrs_for_def};
use crate::ir::{self, IntTy, IntWidth};

/// Map a printed `core::num` method path to its operand type and
/// [`ir::SysrootNumKind`]. The kind alone selects the Lean semantics, so
/// [`verify_sysroot_num_call`] checks the callee's MIR against the operator
/// that [`sysroot_kind_mir_op`] derives from this kind, not against a second
/// entry in this table.
pub(in crate::extract) fn parse_sysroot_num_path(path: &str) -> Option<(IntTy, ir::SysrootNumKind)> {
    let rest = path.strip_prefix("core::num::<impl ")?;
    let (ty_name, method) = rest.split_once(">::")?;
    let ity = match ty_name {
        "i8" => IntTy { width: IntWidth::I8, signed: true },
        "i16" => IntTy { width: IntWidth::I16, signed: true },
        "i32" => IntTy { width: IntWidth::I32, signed: true },
        "i64" => IntTy { width: IntWidth::I64, signed: true },
        "i128" => IntTy { width: IntWidth::I128, signed: true },
        "isize" => IntTy { width: IntWidth::Isize, signed: true },
        "u8" => IntTy { width: IntWidth::I8, signed: false },
        "u16" => IntTy { width: IntWidth::I16, signed: false },
        "u32" => IntTy { width: IntWidth::I32, signed: false },
        "u64" => IntTy { width: IntWidth::I64, signed: false },
        "u128" => IntTy { width: IntWidth::I128, signed: false },
        "usize" => IntTy { width: IntWidth::Isize, signed: false },
        _ => return None,
    };
    let kind = match method {
        "unchecked_add" => ir::SysrootNumKind::UncheckedAdd,
        "unchecked_sub" => ir::SysrootNumKind::UncheckedSub,
        "unchecked_mul" => ir::SysrootNumKind::UncheckedMul,
        "wrapping_add" => ir::SysrootNumKind::WrappingAdd,
        "wrapping_sub" => ir::SysrootNumKind::WrappingSub,
        "wrapping_mul" => ir::SysrootNumKind::WrappingMul,
        _ => return None,
    };
    Some((ity, kind))
}

/// The MIR operator that the pinned `core` body of `kind` applies to its two
/// arguments, mirroring `Trusted.MirSemantics.sysrootNumBinOp`. Deriving the
/// expected operator from the emitted kind means a wrong method-to-kind entry
/// in [`parse_sysroot_num_path`] fails the callee shape check instead of
/// silently selecting another operation's semantics.
pub(in crate::extract) fn sysroot_kind_mir_op(kind: ir::SysrootNumKind) -> mir::BinOp {
    match kind {
        ir::SysrootNumKind::UncheckedAdd => mir::BinOp::AddUnchecked,
        ir::SysrootNumKind::UncheckedSub => mir::BinOp::SubUnchecked,
        ir::SysrootNumKind::UncheckedMul => mir::BinOp::MulUnchecked,
        ir::SysrootNumKind::WrappingAdd => mir::BinOp::Add,
        ir::SysrootNumKind::WrappingSub => mir::BinOp::Sub,
        ir::SysrootNumKind::WrappingMul => mir::BinOp::Mul,
    }
}

pub(in crate::extract) fn is_sysroot_pure_noop_stmt(stmt: &mir::StatementKind<'_>) -> bool {
    match stmt {
        mir::StatementKind::Nop => true,
        mir::StatementKind::StorageLive(local) | mir::StatementKind::StorageDead(local) => {
            local.as_u32() > 2
        }
        _ => false,
    }
}

pub(in crate::extract) fn is_arg_local_operand(op: &mir::Operand<'_>, expected_local: u32) -> bool {
    match op {
        mir::Operand::Copy(place) | mir::Operand::Move(place) => {
            place.projection.is_empty() && place.local.as_u32() == expected_local
        }
        mir::Operand::Constant(_) | mir::Operand::RuntimeChecks(_) => false,
    }
}

pub(in crate::extract) fn is_binop_assign_on_args(stmt: &mir::StatementKind<'_>, expected_op: mir::BinOp) -> bool {
    let mir::StatementKind::Assign(assign) = stmt else {
        return false;
    };
    let (place, rvalue) = &**assign;
    if !place.projection.is_empty() || place.local.as_u32() != 0 {
        return false;
    }
    let mir::Rvalue::BinaryOp(op, operands) = rvalue else {
        return false;
    };
    *op == expected_op
        && is_arg_local_operand(&operands.0, 1)
        && is_arg_local_operand(&operands.1, 2)
}

pub(in crate::extract) fn verify_sysroot_arith_block<'tcx>(
    block: &mir::BasicBlockData<'tcx>,
    expected_op: mir::BinOp,
    context: &str,
) -> Result<()> {
    if block.is_cleanup {
        return Err(format!("{context}: unexpected cleanup block in sysroot MIR"));
    }
    let mut saw_assign = false;
    for stmt in &block.statements {
        if is_binop_assign_on_args(&stmt.kind, expected_op) {
            if saw_assign {
                return Err(format!("{context}: multiple binary assignments in sysroot MIR"));
            }
            saw_assign = true;
        } else if !is_sysroot_pure_noop_stmt(&stmt.kind) {
            return Err(format!(
                "{context}: unexpected statement {:?} in sysroot MIR",
                stmt.kind
            ));
        }
    }
    if !saw_assign {
        return Err(format!(
            "{context}: missing expected binary assignment {expected_op:?} in sysroot MIR"
        ));
    }
    let Some(term) = block.terminator.as_ref() else {
        return Err(format!("{context}: missing terminator in sysroot MIR"));
    };
    if !matches!(term.kind, mir::TerminatorKind::Return) {
        return Err(format!(
            "{context}: expected Return terminator in sysroot MIR, got {:?}",
            term.kind
        ));
    }
    Ok(())
}

/// Admits a call to one of the six pinned `core::num` methods
/// (`unchecked_{add,sub,mul}`, `wrapping_{add,sub,mul}`) only if the callee's
/// `instance_mir` has exactly the shape that `Trusted.MirSemantics`
/// `sysrootNumBody` models: `_0 = op(copy _1, copy _2); return`.
///
/// `wrapping_*` must be a single block. Its source, in
/// `library/core/src/num/uint_macros.rs` (`rust-lang/rust`
/// `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`), is:
///
/// > pub const fn wrapping_add(self, rhs: Self) -> Self {
/// >     intrinsics::wrapping_add(self, rhs)
/// > }
///
/// `unchecked_*` opens with `assert_unsafe_precondition!(check_language_ub,
/// ...)`. In `library/core/src/ub_checks.rs`, that macro expands to:
///
/// > if ::core::ub_checks::$kind() {
/// >     precondition_check($($arg,)*);
/// > }
///
/// and `check_language_ub` ends in `&& intrinsics::ub_checks()`, which lowers
/// to `Operand::RuntimeChecks(RuntimeChecks::UbChecks)`. Per
/// `compiler/rustc_middle/src/mir/syntax.rs`:
///
/// > /// Returns whether we should perform some UB-checking at runtime.
/// > /// See the `ub_checks` intrinsic docs for details.
/// > UbChecks,
///
/// and `RuntimeChecks::value` evaluates it as `sess.ub_checks()`. So the
/// entry block must be `SwitchInt(UbChecks)` with a `0` edge to the
/// arithmetic block and an `otherwise` edge to the `precondition_check` call,
/// and capture requires `ub_checks`, `overflow_checks` and `debug_assertions`
/// to be off. The checked block is then dead in the compiled program, and the
/// model reduces the body to the unchecked binary operation.
pub(in crate::extract) fn verify_sysroot_num_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    callee_did: DefId,
    path: &str,
) -> Result<ir::SysrootNumOp> {
    let Some((ity, kind)) = parse_sysroot_num_path(path) else {
        return Err(format!("calls to external function `{path}` are unsupported"));
    };
    let mir_op = sysroot_kind_mir_op(kind);
    if tcx.intrinsic(callee_did).is_some() {
        return Err(format!(
            "sysroot numeric function `{path}` unexpectedly marked intrinsic"
        ));
    }
    if tcx.generics_of(callee_did).count() != 0 {
        return Err(format!(
            "sysroot numeric function `{path}` unexpectedly generic"
        ));
    }
    let is_unchecked = matches!(
        kind,
        ir::SysrootNumKind::UncheckedAdd
            | ir::SysrootNumKind::UncheckedSub
            | ir::SysrootNumKind::UncheckedMul
    );
    if is_unchecked
        && (tcx.sess.ub_checks()
            || tcx.sess.overflow_checks()
            || tcx.sess.opts.debug_assertions)
    {
        return Err(format!(
            "unchecked sysroot call `{path}` requires -Cdebug-assertions=no -Coverflow-checks=no"
        ));
    }
    codegen_attrs_for_def(tcx, callee_did, is_unchecked)?;
    let sig = tcx.fn_sig(callee_did).instantiate_identity().skip_binder();
    if sig.abi() != ExternAbi::Rust
        || sig.c_variadic()
        || sig.inputs().len() != 2
        || int_ty(sig.inputs()[0]) != Ok(ity)
        || int_ty(sig.inputs()[1]) != Ok(ity)
        || int_ty(sig.output()) != Ok(ity)
    {
        return Err(format!(
            "sysroot numeric function `{path}` signature disagrees with ({ity:?}, {ity:?}) -> {ity:?}"
        ));
    }
    let body = tcx.instance_mir(ty::InstanceKind::Item(callee_did));
    if body.arg_count != 2
        || body.tainted_by_errors.is_some()
        || body.coroutine.is_some()
        || body.spread_arg.is_some()
        || body.local_decls.len() < 3
    {
        return Err(format!(
            "sysroot numeric function `{path}` MIR shape does not match binary scalar operation"
        ));
    }
    for local_idx in 0..=2 {
        let local_ty = body.local_decls[mir::Local::from_usize(local_idx)].ty;
        if int_ty(local_ty) != Ok(ity) {
            return Err(format!(
                "sysroot numeric function `{path}` local _{local_idx} type disagrees with {ity:?}"
            ));
        }
    }
    let entry_bb = &body.basic_blocks[mir::START_BLOCK];
    if entry_bb.is_cleanup {
        return Err(format!(
            "sysroot numeric function `{path}` entry block is unexpectedly cleanup"
        ));
    }
    if is_unchecked {
        if !entry_bb
            .statements
            .iter()
            .all(|stmt| is_sysroot_pure_noop_stmt(&stmt.kind))
        {
            return Err(format!(
                "sysroot numeric function `{path}` entry block contains unexpected statements: {:?}",
                entry_bb.statements
            ));
        }
        let Some(entry_term) = entry_bb.terminator.as_ref() else {
            return Err(format!("sysroot numeric function `{path}` missing entry terminator"));
        };
        let mir::TerminatorKind::SwitchInt {
            discr: mir::Operand::RuntimeChecks(mir::RuntimeChecks::UbChecks),
            targets,
        } = &entry_term.kind
        else {
            return Err(format!(
                "sysroot numeric function `{path}` expected SwitchInt(UbChecks), got {:?}",
                entry_term.kind
            ));
        };
        let target_pairs: Vec<(u128, mir::BasicBlock)> = targets.iter().collect();
        let arith_bb = match target_pairs.as_slice() {
            [(0, arith_bb)] => *arith_bb,
            _ => {
                return Err(format!(
                    "sysroot numeric function `{path}` unexpected UbChecks switch targets: {target_pairs:?}"
                ));
            }
        };
        let check_bb = targets.otherwise();
        if arith_bb == mir::START_BLOCK || check_bb == mir::START_BLOCK || arith_bb == check_bb {
            return Err(format!(
                "sysroot numeric function `{path}` unexpected UbChecks block topology"
            ));
        }
        verify_sysroot_arith_block(
            &body.basic_blocks[arith_bb],
            mir_op,
            path,
        )?;
        // Also ensure the untaken precondition_check block cannot corrupt state
        // if inspected.
        if body.basic_blocks.len() > 3 {
            return Err(format!(
                "sysroot numeric function `{path}` has unexpected extra blocks ({})",
                body.basic_blocks.len()
            ));
        }
    } else {
        if body.basic_blocks.len() != 1 {
            return Err(format!(
                "sysroot wrapping function `{path}` expected single-block MIR, got {} blocks",
                body.basic_blocks.len()
            ));
        }
        verify_sysroot_arith_block(entry_bb, mir_op, path)?;
    }
    Ok(ir::SysrootNumOp { kind, ty: ity })
}
