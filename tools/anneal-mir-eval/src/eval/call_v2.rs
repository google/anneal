// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Profile v2 multi-frame intra-crate call and return evaluation aligned
//! with `Trusted.MirSemantics.Step` (`bodyCallAdmittedV2`, `evalCallV2`,
//! `evalCallViaV2` [`RefPartialEq`, `BoxClone`; `PartialOrd` fails closed
//! as `Unsupported`], `storeBoxCloneResultV2`, `evalReturnToCallerV2`).

use alloc::{boxed::Box, collections::BTreeSet, format, string::String, vec::Vec};

use super::{
    CallReturnTarget, EvalConfig, FrameState, LocalSlot as LS, MachineState, MoveTracker, MoveView,
    PlaceDestV2, StepOutcome, active_frame_body, alloc_ops::AllocCtx,
    body_fake_address_of_valid_v2, body_mixes_refs_and_raw_ptrs_v2, call_in_place_args_v2,
    cast_types_valid, clear_move_deinit_span, deallocate_local, discriminant_types_valid,
    eval_arg_operands_v2, init_locals, local_is_indirect_v2, move_definitely_disjoint,
    storage_annotations_in_bounds, uninit_class, write_place_dest_v2,
};
use crate::{
    ir::{
        Block, Body, CallVia as CV, Mutability as Mut, Operand, Program, Terminator as T, Ty,
        UnwindAction,
    },
    memory::{
        MemPlace, MemoryState, TargetEndian, dangling_aligned, encode_val, layout_of_ty,
        load_indirect, rec_ty_wf_v2, ref_access_spans_list, refs_valid_in_mem,
        refs_valid_in_mem_list, spans_pairwise_disjoint, value_access_spans,
        value_access_spans_list,
    },
    value::{
        FaultDetail, UbClass, Val, check_args_match, check_val, is_owned_data_ty_v2,
        is_supported_v2_local_ty,
    },
};

type Res<T> = Result<T, FaultDetail>;
fn unsup(msg: &'static str) -> FaultDetail {
    FaultDetail::unsupported(msg)
}
fn req(ok: bool, msg: &'static str) -> Res<()> {
    ok.then_some(()).ok_or_else(|| unsup(msg))
}
fn ud(class: UbClass, msg: &'static str) -> FaultDetail {
    FaultDetail::undefined_classified(class, msg)
}

/// Check that every `Assert` condition in `body` whose operand is an
/// unprojected local or constant has type `bool` (`assertConditionTypesValid`).
pub(super) fn assert_condition_types_valid(body: &Body) -> bool {
    body.blocks.iter().all(|bb| match &bb.terminator {
        T::Assert { cond, .. } => match cond.as_place() {
            Some((l, [], _)) => body.local_tys.get(l as usize).is_none_or(|t| *t == Ty::Bool),
            Some(_) => true,
            None => !matches!(cond, Operand::Constant { ty, .. } if *ty != Ty::Bool),
        },
        _ => true,
    })
}

/// Return `true` when `_0..=arg_count` of `body` contains a two-level `&&T` /
/// `& &mut T` reference (`Trusted.MirSemantics.bodyHasNestedRefSignatureV2`).
pub fn body_has_nested_ref_signature_v2(body: &Body) -> bool {
    body.local_tys.iter().take(body.arg_count.saturating_add(1)).any(Ty::has_nested_ref_v2)
}

/// Static admission of a Profile v2 callee (`bodyCallAdmittedV2`).
pub fn body_call_admitted_v2(callee: &Body) -> bool {
    !callee.is_unsafe
        && !callee.blocks.is_empty()
        && callee.arg_count < callee.local_tys.len()
        && storage_annotations_in_bounds(callee)
        && discriminant_types_valid(callee)
        && cast_types_valid(callee)
        && assert_condition_types_valid(callee)
        && callee.local_tys.iter().all(is_supported_v2_local_ty)
        && !body_mixes_refs_and_raw_ptrs_v2(callee)
        && body_fake_address_of_valid_v2(callee)
        && !body_has_nested_ref_signature_v2(callee)
        && callee.local_tys.iter().all(|ty| rec_ty_wf_v2(None, ty))
}

fn deref_shared_ref_args_v2(
    m: &MemoryState,
    e: TargetEndian,
    args: &[(Ty, Val)],
) -> Res<Vec<(Ty, Val)>> {
    args.iter()
        .map(|(ty, val)| {
            let (Ty::Ref { mutability: Mut::Shared, pointee: pt }, Val::Ptr(p)) = (ty, val) else {
                return Err(unsup("CallVia::RefPartialEq requires shared &&T pointer args"));
            };
            req(
                matches!(pt.as_ref(), Ty::Ref { mutability: Mut::Shared, .. }),
                "RefPartialEq &&T",
            )?;
            let aid = p.alloc_id.ok_or_else(|| ud(UbClass::NullOrNoProvPtrAccess, "no prov"))?;
            let mp = MemPlace { alloc_id: aid, offset: p.offset_bytes };
            let inner = load_indirect(m, e, pt, mp, true)?
                .ok_or_else(|| ud(UbClass::UninitMemoryRead, "uninit outer ref slot"))?;
            Ok((pt.as_ref().clone(), inner))
        })
        .collect()
}

fn check_outer_refs_v2(m: &MemoryState, e: TargetEndian, args: &[(Ty, Val)]) -> Res<()> {
    let (tys, vals): (Vec<_>, Vec<_>) = args.iter().cloned().unzip();
    refs_valid_in_mem_list(m, e, &tys, &vals)?;
    if spans_pairwise_disjoint(&ref_access_spans_list(&tys, &vals)) {
        Ok(())
    } else {
        Err(ud(UbClass::EntryInvalidRefArg, "overlapping &mut args in CallVia"))
    }
}

struct CallTxn {
    locals: Vec<LS>,
    moved: BTreeSet<u32>,
    mb: BTreeSet<(u64, u64)>,
    mem: MemoryState,
}

impl CallTxn {
    fn from(st: &MachineState, fi: usize) -> Self {
        let (locals, moved) = (st.frames[fi].locals.clone(), st.moved_locals_per_frame[fi].clone());
        Self { locals, moved, mb: st.move_deinit_bytes.clone(), mem: st.mem.clone() }
    }

    fn eval(
        &mut self,
        tys: &[Ty],
        args: &[Operand],
        dst: u32,
        e: TargetEndian,
    ) -> Res<Vec<(Ty, Val)>> {
        let mut mv = MoveTracker { locals: &mut self.moved, bytes: &mut self.mb };
        let out = eval_arg_operands_v2(tys, &mut self.locals, &mut mv, &mut self.mem, args, e)?;
        match self.locals.get(dst as usize) {
            None => Err(unsup("call destination local OOB")),
            Some(LS::Dead) => Err(ud(UbClass::DeadLocalAccess, "call dst is dead")),
            Some(_) => Ok(out),
        }
    }

    fn push(
        self,
        st: &mut MachineState,
        (fi, cid, dst, tgt, e): (usize, u32, u32, u32, TargetEndian),
        (cb, ta, val_spans, summary): (&Body, &[(Ty, Val)], bool, String),
    ) -> Res<String> {
        let ps = cb.param_tys().ok_or_else(|| unsup("callee arg_count OOB"))?;
        let vals: Vec<Val> = ta.iter().map(|(_, v)| v.clone()).collect();
        let ok = ta.len() == ps.len()
            && ta.iter().zip(ps).all(|((t, _), p)| t.structural_eq(p))
            && check_args_match(&vals, ps, true);
        req(ok, "Profile v2 call arguments disagree with callee parameter types")?;
        refs_valid_in_mem_list(&self.mem, e, ps, &vals)?;
        let spans = if val_spans {
            value_access_spans_list(&self.mem, e, ps, &vals)?
        } else {
            ref_access_spans_list(ps, &vals)
        };
        if !spans_pairwise_disjoint(&spans) {
            return Err(ud(UbClass::EntryInvalidRefArg, "overlapping &mut args passed to callee"));
        }
        st.frames[fi].locals = self.locals;
        st.moved_locals_per_frame[fi] = self.moved;
        (st.move_deinit_bytes, st.mem) = (self.mb, self.mem);
        let (block_idx, dst_local, dst_projection) = (Some(tgt as usize), dst, Vec::new());
        let return_to = Some(CallReturnTarget { block_idx, dst_local, dst_projection });
        let (def_id, block_idx, stmt_idx, sysroot_op) = (cid as usize, 0, 0, None);
        let locals = init_locals(cb, &vals);
        st.frames.push(FrameState { def_id, block_idx, stmt_idx, locals, sysroot_op, return_to });
        st.moved_locals_per_frame.push(BTreeSet::new());
        Ok(summary)
    }
}

/// Evaluate `Terminator::{Call, CallNe, CallVia}` in Profile v2, matching
/// `Trusted.MirSemantics.{evalCallV2, evalCallViaV2}`.
pub(super) fn eval_call_terminator_v2(
    st: &mut MachineState,
    prog: &Program,
    body: &Body,
    fi: usize,
    term: &T,
    cfg: &EvalConfig,
) -> StepOutcome {
    let e = cfg.endian;
    let res: Res<String> = (|| {
        use T::{Call, CallNe, CallVia};
        let (via, ne, cid, args, dst, dp, target, unwind) = match term {
            Call { callee, args, dst_local, dst_projection, target, unwind } => {
                (None, false, *callee, args, *dst_local, dst_projection, *target, *unwind)
            }
            CallNe { eq_callee, args, dst_local, dst_projection, target, unwind } => {
                (None, true, *eq_callee, args, *dst_local, dst_projection, *target, *unwind)
            }
            CallVia { via, callee, args, dst_local, dst_projection, target, unwind } => {
                (Some(via), false, *callee, args, *dst_local, dst_projection, *target, *unwind)
            }
            _ => return Err(unsup("unmodeled Profile v2 MIR terminator")),
        };
        let tgt = match (target, unwind) {
            (Some(t), u) if !matches!(u, UnwindAction::Cleanup { .. }) => t,
            _ => return Err(unsup("Profile v2 calls require return target without cleanup")),
        };
        let locs = &st.frames[fi].locals;
        req(move_definitely_disjoint(args, dst, dp), "call moved args/dst not disjoint")?;
        req(!call_in_place_args_v2(locs, args), "Profile v2 refuses in-place indirect args")?;
        req(!local_is_indirect_v2(locs, dst), "Profile v2 refuses indirect call destinations")?;
        let dst_ty = body.local_tys.get(dst as usize).ok_or_else(|| unsup("dst OOB"))?;
        let cb = prog.bodies.get(cid as usize).ok_or_else(|| unsup("callee body id OOB"))?;
        req(body_call_admitted_v2(cb), "callee rejected by bodyCallAdmittedV2")?;
        let ret_ty = cb.local_tys.first().ok_or_else(|| unsup("callee missing _0"))?;
        let (mut txn, ctx) = (CallTxn::from(st, fi), (fi, cid, dst, tgt, e));
        match via {
            None => {
                req(ret_ty.structural_eq(dst_ty), "call dst disagrees with callee return")?;
                let ta = txn.eval(&body.local_tys, args, dst, e)?;
                let tag = if ne { "call_ne" } else { "call" };
                txn.push(st, ctx, (cb, &ta, true, format!("{tag}(body_{cid})")))
            }
            Some(CV::RefPartialEq { .. }) => {
                let ok = *ret_ty == Ty::Bool && *dst_ty == Ty::Bool && args.len() == 2;
                req(ok, "CallVia::RefPartialEq requires 2 args and bool return/dst")?;
                let outer = txn.eval(&body.local_tys, args, dst, e)?;
                check_outer_refs_v2(&txn.mem, e, &outer)?;
                let ta = deref_shared_ref_args_v2(&txn.mem, e, &outer)?;
                txn.push(st, ctx, (cb, &ta, false, format!("call_via(ref_partial_eq,body_{cid})")))
            }
            Some(CV::BoxClone { pointee: pt }) => {
                let bty = Ty::Box { pointee: Box::new(pt.clone()) };
                let ok = ret_ty.structural_eq(pt) && dst_ty.structural_eq(&bty);
                req(ok && !pt.is_unsized() && is_owned_data_ty_v2(pt), "BoxClone pointee/dst")?;
                let lay = layout_of_ty(pt, true).ok_or_else(|| unsup("BoxClone layout"))?;
                let outer = txn.eval(&body.local_tys, args, dst, e)?;
                check_outer_refs_v2(&txn.mem, e, &outer)?;
                let [(Ty::Ref { mutability: Mut::Shared, pointee: ab }, Val::Ptr(sp))] =
                    outer.as_slice()
                else {
                    return Err(unsup("CallVia::BoxClone requires single &Box<T> argument"));
                };
                let ok = matches!(ab.as_ref(), Ty::Box { pointee: p } if p.structural_eq(pt));
                req(ok, "CallVia::BoxClone argument must be &Box<pointee>")?;
                let (bp, bl) = (AllocCtx { m: &txn.mem, e }).read_box(false, pt, *sp)?;
                req(bl.is_none(), "CallVia::BoxClone requires thin Box<T> handle")?;
                let np = if lay.size == 0 {
                    dangling_aligned(lay.align_log2)
                } else {
                    txn.mem.try_alloc_heap_buffer(lay.size, lay.align_log2)?
                };
                let mut mv = MoveTracker { locals: &mut txn.moved, bytes: &mut txn.mb };
                let (pd, bv) = (PlaceDestV2::Local(dst), Val::BoxPtr { ptr: np, len: None });
                write_place_dest_v2(&mut txn.locals, &mut mv, &mut txn.mem, &pd, &bty, bv, e)?;
                let rty = Ty::Ref { mutability: Mut::Shared, pointee: Box::new(pt.clone()) };
                let s = format!("call_via(box_clone,body_{cid})");
                txn.push(st, ctx, (cb, &[(rty, Val::Ptr(bp))], false, s))
            }
            Some(CV::PartialOrd { .. }) => {
                Err(unsup("CallVia::PartialOrd is not yet evaluated in Profile v2"))
            }
        }
    })();
    res.map_or_else(StepOutcome::Fault, |summary| StepOutcome::Stepped { summary })
}

fn load_ret_slot_v2(st: &MachineState, fi: usize, ret_ty: &Ty, e: TargetEndian) -> Res<Val> {
    match st.frames[fi].locals.first() {
        Some(LS::Immediate { val: Some(v) }) => Ok(v.clone()),
        Some(LS::Immediate { val: None }) => {
            Err(ud(uninit_class(&st.moved_locals_per_frame[fi], 0), "uninit _0"))
        }
        Some(LS::PartialTuple { .. }) => Err(ud(UbClass::MoveDeinitLocalRead, "partial tuple _0")),
        Some(LS::Dead) => Err(ud(UbClass::DeadLocalAccess, "dead _0")),
        Some(LS::Indirect { place: mp }) => load_indirect(&st.mem, e, ret_ty, *mp, true)?
            .ok_or_else(|| {
                let mv = MoveView {
                    locals: &st.moved_locals_per_frame[fi],
                    bytes: &st.move_deinit_bytes,
                };
                ud(mv.uninit_indirect_local(0, *mp, ret_ty, true), "uninit indirect _0")
            }),
        None => Err(unsup("frame missing return local _0")),
    }
}

/// Evaluate a non-root `Terminator::Ret` in Profile v2, matching
/// `Trusted.MirSemantics.{evalReturnToCallerV2, storeBoxCloneResultV2}`.
pub(super) fn eval_return_to_caller_v2(
    st: &mut MachineState,
    prog: &Program,
    body: &Body,
    bb: &Block,
    fi: usize,
    cfg: &EvalConfig,
) -> StepOutcome {
    let e = cfg.endian;
    let res: Res<String> = (|| {
        req(!bb.cleanup, "Return from cleanup block is unsupported")?;
        let ret_ty = body.local_tys.first().ok_or_else(|| unsup("body missing _0 type"))?;
        let ret_val = load_ret_slot_v2(st, fi, ret_ty, e)?;
        let (mut next_mem, mut next_mb) = (st.mem.clone(), st.move_deinit_bytes.clone());
        for slot in &st.frames[fi].locals {
            deallocate_local(&mut next_mem, &mut next_mb, slot)?;
        }
        refs_valid_in_mem(&next_mem, e, ret_ty, &ret_val)?;
        if !spans_pairwise_disjoint(&value_access_spans(&next_mem, e, ret_ty, &ret_val)?) {
            return Err(ud(UbClass::OverlappingMutRefsReturned, "returned &mut refs overlap"));
        }
        let ret_to = st.frames[fi].return_to.clone().ok_or_else(|| {
            unsup(
                "non-root Profile v2 frame missing return continuation \
                 (Profile v2 requires single active frame without a call continuation)",
            )
        })?;
        let tgt = ret_to.block_idx.ok_or_else(|| unsup("non-root frame missing target block"))?;
        let ci = fi - 1;
        let cb = active_frame_body(prog, &st.frames[ci]).ok_or_else(|| unsup("caller body OOB"))?;
        let cbb = cb.blocks.get(st.frames[ci].block_idx).ok_or_else(|| unsup("caller bb OOB"))?;
        req(
            st.frames[ci].stmt_idx == cbb.statements.len() && ret_to.dst_projection.is_empty(),
            "caller stmt/proj",
        )?;
        let updated = if let T::CallVia { via: CV::BoxClone { pointee: pt }, .. } = &cbb.terminator
        {
            req(check_val(&ret_val, pt, true), "BoxClone callee return value type mismatch")?;
            let bty = Ty::Box { pointee: Box::new(pt.clone()) };
            let bval = match st.frames[ci].locals.get(ret_to.dst_local as usize) {
                Some(LS::Immediate { val }) => val.clone(),
                Some(LS::Indirect { place }) => load_indirect(&next_mem, e, &bty, *place, true)?,
                _ => return Err(unsup("BoxClone destination local unavailable on return")),
            };
            let (Some(Val::BoxPtr { ptr, len: None }), Some(lay)) = (bval, layout_of_ty(pt, true))
            else {
                return Err(unsup("BoxClone destination does not hold pending Box handle"));
            };
            if lay.size != 0 {
                let aid =
                    ptr.alloc_id.ok_or_else(|| ud(UbClass::NullOrNoProvPtrAccess, "no prov"))?;
                let bytes = encode_val(e, pt, &ret_val, true)?;
                let mp = MemPlace { alloc_id: aid, offset: ptr.offset_bytes };
                next_mem.write_bytes(mp, lay.align_log2, &bytes)?;
                clear_move_deinit_span(&mut next_mb, mp, lay.size);
            }
            None
        } else {
            let res_val = match (&cbb.terminator, ret_val) {
                (T::Call { .. }, v) => v,
                (T::CallNe { .. }, Val::Bool(b)) => Val::Bool(!b),
                (T::CallVia { via: CV::RefPartialEq { negate }, .. }, Val::Bool(b)) => {
                    Val::Bool(if *negate { !b } else { b })
                }
                _ => return Err(unsup("caller terminator incompatible with Profile v2 return")),
            };
            let dst_ty =
                cb.local_tys.get(ret_to.dst_local as usize).ok_or_else(|| unsup("dst OOB"))?;
            let (mut nloc, mut nmv) =
                (st.frames[ci].locals.clone(), st.moved_locals_per_frame[ci].clone());
            let mut mv = MoveTracker { locals: &mut nmv, bytes: &mut next_mb };
            let pd = PlaceDestV2::Local(ret_to.dst_local);
            write_place_dest_v2(&mut nloc, &mut mv, &mut next_mem, &pd, dst_ty, res_val, e)?;
            Some((nloc, nmv))
        };
        st.frames.pop();
        st.moved_locals_per_frame.pop();
        if let Some((nloc, nmv)) = updated {
            (st.frames[ci].locals, st.moved_locals_per_frame[ci]) = (nloc, nmv);
        }
        (st.frames[ci].block_idx, st.frames[ci].stmt_idx) = (tgt, 0);
        (st.move_deinit_bytes, st.mem) = (next_mb, next_mem);
        Ok(format!("return(->bb{tgt})"))
    })();
    res.map_or_else(StepOutcome::Fault, |summary| StepOutcome::Stepped { summary })
}
