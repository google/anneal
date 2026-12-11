#![feature(rustc_private)]

extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;

use std::collections::{BTreeMap, HashMap};
use std::env;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::process::Command;
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

use rustc_data_structures::steal::Steal;
use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{LOCAL_CRATE, LocalDefId};
use rustc_interface::interface;
use rustc_middle::mir::{
    BinOp, Body, BorrowKind, Mutability, Operand, Place, ProjectionElem, Rvalue, StatementKind,
    TerminatorKind, UnOp, UnwindAction, WithRetag,
};
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;

// Plain Rust mirror of MirBase.lean so we can snapshot bodies pre-steal without holding 'tcx
#[derive(Clone)]
enum MProj {
    Deref,
    Field(u64),
    Index(u64),
    ConstIndex(u64),
    Subslice,
    Downcast(u64),
    OpaqueCast,
}

#[derive(Clone)]
struct MPlace {
    local: u64,
    projs: Vec<MProj>,
}

#[derive(Clone)]
enum MOperand {
    Copy(MPlace),
    Move(MPlace),
    ConstVal(u64),
}

#[derive(Clone)]
enum MRval {
    Use(MOperand, bool),
    Ref(bool, MPlace),
    RawPtr(bool, MPlace),
    Len(MPlace),
    Cast(u64, MOperand),
    BinOp(u8, MOperand, MOperand),
    UnOp(u8, MOperand),
    Aggregate(u64, Vec<MOperand>),
    Discriminant(MPlace),
    Repeat(MOperand, u64),
    ShallowInitBox(MOperand),
    CopyForDeref(MPlace),
    Other(u64),
}

#[derive(Clone)]
enum MStmt {
    Assign(MPlace, MRval),
    PlaceMention(MPlace),
    StorageLive(u64),
    StorageDead(u64),
    SetDiscriminant(MPlace, u64),
    Nop,
    Other(u64),
}

#[derive(Clone)]
enum MTerm {
    Goto(u64),
    SwitchInt(MOperand, Vec<(u64, u64)>, u64),
    Return,
    Unreachable,
    Drop(MPlace, u64, Option<u64>),
    Call(u64, Vec<MOperand>, MPlace, Option<u64>),
    Assert(MOperand, bool, u64),
    Resume,
    Terminate,
    Other(u64),
}

#[derive(Clone)]
struct MBlock {
    is_cleanup: bool,
    stmts: Vec<MStmt>,
    term: MTerm,
}

#[derive(Clone)]
struct MBody {
    name: String,
    arg_count: u64,
    local_count: u64,
    blocks: Vec<MBlock>,
}

fn lower_place(p: &Place<'_>) -> MPlace {
    let mut projs = Vec::with_capacity(p.projection.len());
    for elem in p.projection.iter() {
        let mp = match elem {
            ProjectionElem::Deref | ProjectionElem::PhantomDeref => MProj::Deref,
            ProjectionElem::Field(f, _) => MProj::Field(f.as_u32() as u64),
            ProjectionElem::Index(l) => MProj::Index(l.as_u32() as u64),
            ProjectionElem::ConstantIndex { offset, .. } => MProj::ConstIndex(offset),
            ProjectionElem::Subslice { .. } => MProj::Subslice,
            ProjectionElem::Downcast(_, v) => MProj::Downcast(v.as_u32() as u64),
            ProjectionElem::OpaqueCast(_) | ProjectionElem::UnwrapUnsafeBinder(_) => {
                MProj::OpaqueCast
            }
        };
        projs.push(mp);
    }
    MPlace {
        local: p.local.as_u32() as u64,
        projs,
    }
}

fn lower_operand(op: &Operand<'_>) -> MOperand {
    match op {
        Operand::Copy(p) => MOperand::Copy(lower_place(p)),
        Operand::Move(p) => MOperand::Move(lower_place(p)),
        Operand::Constant(c) => {
            // Compact deterministic tag from constant discriminant/size
            let tag = match c.const_ {
                rustc_middle::mir::Const::Val(v, _) => match v {
                    rustc_middle::mir::ConstValue::Scalar(s) => match s {
                        rustc_middle::mir::interpret::Scalar::Int(si) => {
                            (si.to_bits_unchecked() & 0xffff_ffff) as u64
                        }
                        rustc_middle::mir::interpret::Scalar::Ptr(_, sz) => {
                            0x1_0000_0000u64 | (sz.get() as u64)
                        }
                    },
                    rustc_middle::mir::ConstValue::ZeroSized => 0,
                    _ => 1,
                },
                rustc_middle::mir::Const::Ty(_, _) => 2,
                rustc_middle::mir::Const::Unevaluated(_, _) => 3,
            };
            MOperand::ConstVal(tag)
        }
        Operand::RuntimeChecks(_) => MOperand::ConstVal(4),
    }
}

fn binop_idx(op: BinOp) -> u8 {
    match op {
        BinOp::Add | BinOp::AddUnchecked | BinOp::AddWithOverflow => 0,
        BinOp::Sub | BinOp::SubUnchecked | BinOp::SubWithOverflow => 1,
        BinOp::Mul | BinOp::MulUnchecked | BinOp::MulWithOverflow => 2,
        BinOp::Div => 3,
        BinOp::Rem => 4,
        BinOp::BitXor => 5,
        BinOp::BitAnd => 6,
        BinOp::BitOr => 7,
        BinOp::Shl | BinOp::ShlUnchecked => 8,
        BinOp::Shr | BinOp::ShrUnchecked => 9,
        BinOp::Eq => 10,
        BinOp::Lt => 11,
        BinOp::Le => 12,
        BinOp::Ne => 13,
        BinOp::Ge => 14,
        BinOp::Gt => 15,
        BinOp::Cmp => 16,
        BinOp::Offset => 17,
    }
}

fn unop_idx(op: UnOp) -> u8 {
    match op {
        UnOp::Not => 0,
        UnOp::Neg => 1,
        UnOp::PtrMetadata => 2,
    }
}

fn lower_rvalue(rv: &Rvalue<'_>) -> MRval {
    match rv {
        Rvalue::Use(op, rt) => MRval::Use(lower_operand(op), matches!(rt, WithRetag::Yes)),
        Rvalue::Ref(_, bk, p) => {
            MRval::Ref(matches!(bk, BorrowKind::Mut { .. }), lower_place(p))
        }
        Rvalue::RawPtr(kind, p) => {
            MRval::RawPtr(matches!(kind, rustc_middle::mir::RawPtrKind::Mut), lower_place(p))
        }
        Rvalue::Cast(ck, op, _) => {
            let tag = match ck {
                rustc_middle::mir::CastKind::IntToInt => 1,
                rustc_middle::mir::CastKind::PtrToPtr => 2,
                rustc_middle::mir::CastKind::Transmute => 3,
                rustc_middle::mir::CastKind::PointerCoercion(_, _) => 4,
                rustc_middle::mir::CastKind::PointerExposeProvenance => 5,
                rustc_middle::mir::CastKind::PointerWithExposedProvenance => 6,
                _ => 7,
            };
            MRval::Cast(tag, lower_operand(op))
        }
        Rvalue::BinaryOp(op, box_ops) => {
            MRval::BinOp(binop_idx(*op), lower_operand(&box_ops.0), lower_operand(&box_ops.1))
        }
        Rvalue::UnaryOp(op, val) => MRval::UnOp(unop_idx(*op), lower_operand(val)),
        Rvalue::Aggregate(kind, ops) => {
            let k = match kind.as_ref() {
                rustc_middle::mir::AggregateKind::Array(_) => 1,
                rustc_middle::mir::AggregateKind::Tuple => 2,
                rustc_middle::mir::AggregateKind::Adt(_, v, _, _, _) => 10 + v.as_u32() as u64,
                rustc_middle::mir::AggregateKind::Closure(_, _) => 3,
                rustc_middle::mir::AggregateKind::Coroutine(_, _) => 4,
                rustc_middle::mir::AggregateKind::CoroutineClosure(_, _) => 5,
                rustc_middle::mir::AggregateKind::RawPtr(_, m) => {
                    if matches!(m, Mutability::Mut) { 6 } else { 7 }
                }
            };
            MRval::Aggregate(k, ops.iter().map(|o| lower_operand(o)).collect())
        }
        Rvalue::Discriminant(p) => MRval::Discriminant(lower_place(p)),
        Rvalue::Repeat(op, _) => MRval::Repeat(lower_operand(op), 1),
        Rvalue::CopyForDeref(p) => MRval::CopyForDeref(lower_place(p)),
        Rvalue::ThreadLocalRef(_) => MRval::Other(1),
        Rvalue::WrapUnsafeBinder(op, _) => MRval::Cast(8, lower_operand(op)),
        Rvalue::Reborrow(_, m, p) => MRval::Ref(matches!(m, Mutability::Mut), lower_place(p)),
    }
}

fn lower_body<'tcx>(tcx: TyCtxt<'tcx>, def: LocalDefId, b: &Body<'tcx>) -> MBody {
    let mut blocks = Vec::with_capacity(b.basic_blocks.len());
    for bb in b.basic_blocks.iter() {
        let mut stmts = Vec::with_capacity(bb.statements.len());
        for st in &bb.statements {
            let ms = match &st.kind {
                StatementKind::Assign(ab) => MStmt::Assign(lower_place(&ab.0), lower_rvalue(&ab.1)),
                StatementKind::PlaceMention(p) => MStmt::PlaceMention(lower_place(p)),
                StatementKind::StorageLive(l) => MStmt::StorageLive(l.as_u32() as u64),
                StatementKind::StorageDead(l) => MStmt::StorageDead(l.as_u32() as u64),
                StatementKind::SetDiscriminant { place, variant_index } => {
                    MStmt::SetDiscriminant(lower_place(place), variant_index.as_u32() as u64)
                }
                StatementKind::Nop => MStmt::Nop,
                StatementKind::Intrinsic(_) => MStmt::Other(1),
                StatementKind::ConstEvalCounter => MStmt::Other(2),
                _ => MStmt::Other(3),
            };
            stmts.push(ms);
        }
        let term = if let Some(t) = &bb.terminator {
            match &t.kind {
                TerminatorKind::Goto { target, .. } => MTerm::Goto(target.as_u32() as u64),
                TerminatorKind::SwitchInt { discr, targets } => {
                    let arms: Vec<(u64, u64)> = targets
                        .iter()
                        .map(|(v, bb)| ((v & 0xffff_ffff) as u64, bb.as_u32() as u64))
                        .collect();
                    MTerm::SwitchInt(lower_operand(discr), arms, targets.otherwise().as_u32() as u64)
                }
                TerminatorKind::Return => MTerm::Return,
                TerminatorKind::Unreachable => MTerm::Unreachable,
                TerminatorKind::Drop { place, target, unwind, .. } => {
                    let u = match unwind {
                        UnwindAction::Cleanup(bb) => Some(bb.as_u32() as u64),
                        _ => None,
                    };
                    MTerm::Drop(lower_place(place), target.as_u32() as u64, u)
                }
                TerminatorKind::Call { func, args, destination, target, .. } => {
                    let callee_tag = func
                        .const_fn_def()
                        .map(|(did, _)| ((did.krate.as_u32() as u64) << 20) | (did.index.as_u32() as u64))
                        .unwrap_or(0);
                    let margs: Vec<MOperand> = args.iter().map(|a| lower_operand(&a.node)).collect();
                    MTerm::Call(
                        callee_tag,
                        margs,
                        lower_place(destination),
                        target.map(|bb| bb.as_u32() as u64),
                    )
                }
                TerminatorKind::Assert { cond, expected, target, .. } => {
                    MTerm::Assert(lower_operand(cond), *expected, target.as_u32() as u64)
                }
                TerminatorKind::UnwindResume => MTerm::Resume,
                TerminatorKind::UnwindTerminate(_) => MTerm::Terminate,
                _ => MTerm::Other(1),
            }
        } else {
            MTerm::Unreachable
        };
        blocks.push(MBlock {
            is_cleanup: bb.is_cleanup,
            stmts,
            term,
        });
    }
    MBody {
        name: tcx.def_path_str(def.to_def_id()),
        arg_count: b.arg_count as u64,
        local_count: b.local_decls.len() as u64,
        blocks,
    }
}

// --- NDJSON Emitter with strict Expr DAG hash-consing ---
struct BaseMeta {
    base_bytes: Vec<u8>,
    base_lines: usize,
    next_in: u32,
    next_ie: u32,
    const_ie: HashMap<String, u32>,
    existing_apps: HashMap<(u32, u32), u32>,
    existing_consts: HashMap<u32, u32>,
}

fn parse_u32_field(line: &str, key: &str) -> Option<u32> {
    let idx = line.find(key)?;
    let rest = &line[idx + key.len()..];
    let end = rest.find(|c: char| !c.is_ascii_digit()).unwrap_or(rest.len());
    rest[..end].parse().ok()
}

fn parse_str_field(line: &str, key: &str) -> Option<String> {
    let idx = line.find(key)?;
    let rest = &line[idx + key.len()..];
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

fn load_base_ndjson(path: &str) -> BaseMeta {
    let base_bytes = fs::read(path).expect("read MirBase.ndjson");
    let mut names: HashMap<u32, String> = HashMap::new();
    names.insert(0, String::new());
    let mut max_in = 0u32;
    let mut max_ie = 0u32;
    let mut const_ie: HashMap<String, u32> = HashMap::new();
    let mut existing_apps: HashMap<(u32, u32), u32> = HashMap::new();
    let mut existing_consts: HashMap<u32, u32> = HashMap::new();
    let mut base_lines = 0usize;

    for line_res in BufReader::new(&base_bytes[..]).lines() {
        let line = line_res.unwrap();
        if line.is_empty() {
            continue;
        }
        base_lines += 1;
        if let Some(id) = parse_u32_field(&line, "\"in\":") {
            if id > max_in {
                max_in = id;
            }
            if line.contains("\"str\":{") {
                if let (Some(pre), Some(s)) = (
                    parse_u32_field(&line, "\"pre\":"),
                    parse_str_field(&line, "\"str\":\""),
                ) {
                    let par = names.get(&pre).cloned().unwrap_or_default();
                    let full = if par.is_empty() { s } else { format!("{par}.{s}") };
                    names.insert(id, full);
                }
            } else if line.contains("\"num\":{") {
                if let (Some(pre), Some(num)) = (
                    parse_u32_field(&line, "\"pre\":"),
                    parse_u32_field(&line, "\"i\":"),
                ) {
                    let par = names.get(&pre).cloned().unwrap_or_default();
                    let full = if par.is_empty() {
                        num.to_string()
                    } else {
                        format!("{par}.{num}")
                    };
                    names.insert(id, full);
                }
            }
        } else if let Some(id) = parse_u32_field(&line, "\"ie\":") {
            if id > max_ie {
                max_ie = id;
            }
            if line.contains("\"const\":{") && line.contains("\"us\":[]") {
                if let Some(nid) = parse_u32_field(&line, "\"name\":") {
                    existing_consts.insert(nid, id);
                    if let Some(nm) = names.get(&nid) {
                        const_ie.insert(nm.clone(), id);
                    }
                }
            } else if line.contains("\"app\":{") {
                if let (Some(f), Some(a)) = (
                    parse_u32_field(&line, "\"fn\":"),
                    parse_u32_field(&line, "\"arg\":"),
                ) {
                    existing_apps.insert((f, a), id);
                }
            }
        }
    }

    BaseMeta {
        base_bytes,
        base_lines,
        next_in: max_in + 1,
        next_ie: max_ie + 1,
        const_ie,
        existing_apps,
        existing_consts,
    }
}

struct SymIds {
    mbool_ff: u32,
    mbool_tt: u32,
    bn_z: u32,
    bn_b0: u32,
    bn_b1: u32,
    opt_none: u32,
    opt_some: u32,
    mut_not: u32,
    mut_mut: u32,
    pe_deref: u32,
    pe_field: u32,
    pe_index: u32,
    pe_cidx: u32,
    pe_subslice: u32,
    pe_downcast: u32,
    pe_opaque: u32,
    pl_nil: u32,
    pl_cons: u32,
    place_mk: u32,
    op_copy: u32,
    op_move: u32,
    op_const: u32,
    ol_nil: u32,
    ol_cons: u32,
    binops: [u32; 18],
    unops: [u32; 3],
    rv_use: u32,
    rv_ref: u32,
    rv_rawptr: u32,
    rv_len: u32,
    rv_cast: u32,
    rv_binop: u32,
    rv_unop: u32,
    rv_agg: u32,
    rv_discr: u32,
    rv_repeat: u32,
    rv_shallow: u32,
    rv_cfd: u32,
    rv_other: u32,
    st_assign: u32,
    st_pm: u32,
    st_sl: u32,
    st_sd: u32,
    st_setd: u32,
    st_nop: u32,
    st_other: u32,
    sl_nil: u32,
    sl_cons: u32,
    sw_arm: u32,
    tl_nil: u32,
    tl_cons: u32,
    tm_goto: u32,
    tm_sw: u32,
    tm_ret: u32,
    tm_unr: u32,
    tm_drop: u32,
    tm_call: u32,
    tm_assert: u32,
    tm_resume: u32,
    tm_term: u32,
    tm_other: u32,
    bb_mk: u32,
    bl_nil: u32,
    bl_cons: u32,
    body_ty: u32,
    body_mk: u32,
    meq: u32,
    meq_refl: u32,
}

impl SymIds {
    fn from_base(m: &BaseMeta) -> Self {
        let g = |k: &str| -> u32 {
            *m.const_ie
                .get(k)
                .unwrap_or_else(|| panic!("missing base const_ie for {k}"))
        };
        Self {
            mbool_ff: g("MBool.ff"),
            mbool_tt: g("MBool.tt"),
            bn_z: g("BinNat.z"),
            bn_b0: g("BinNat.b0"),
            bn_b1: g("BinNat.b1"),
            opt_none: g("OptBinNat.none"),
            opt_some: g("OptBinNat.some"),
            mut_not: g("Mutability.notMut"),
            mut_mut: g("Mutability.mut_"),
            pe_deref: g("ProjElem.deref"),
            pe_field: g("ProjElem.field"),
            pe_index: g("ProjElem.index"),
            pe_cidx: g("ProjElem.constIndex"),
            pe_subslice: g("ProjElem.subslice"),
            pe_downcast: g("ProjElem.downcast"),
            pe_opaque: g("ProjElem.opaqueCast"),
            pl_nil: g("ProjList.nil"),
            pl_cons: g("ProjList.cons"),
            place_mk: g("Place.mk"),
            op_copy: g("Operand.copy"),
            op_move: g("Operand.move"),
            op_const: g("Operand.constVal"),
            ol_nil: g("OpList.nil"),
            ol_cons: g("OpList.cons"),
            binops: [
                g("BinOp.add"), g("BinOp.sub"), g("BinOp.mul"), g("BinOp.div"),
                g("BinOp.rem"), g("BinOp.bitXor"), g("BinOp.bitAnd"), g("BinOp.bitOr"),
                g("BinOp.shl"), g("BinOp.shr"), g("BinOp.eq"), g("BinOp.lt"),
                g("BinOp.le"), g("BinOp.ne"), g("BinOp.ge"), g("BinOp.gt"),
                g("BinOp.cmp"), g("BinOp.offset"),
            ],
            unops: [g("UnOp.not"), g("UnOp.neg"), g("UnOp.ptrMeta")],
            rv_use: g("Rvalue.useOp"),
            rv_ref: g("Rvalue.ref_"),
            rv_rawptr: g("Rvalue.rawPtr"),
            rv_len: g("Rvalue.len"),
            rv_cast: g("Rvalue.cast"),
            rv_binop: g("Rvalue.binOp"),
            rv_unop: g("Rvalue.unOp"),
            rv_agg: g("Rvalue.aggregate"),
            rv_discr: g("Rvalue.discriminant"),
            rv_repeat: g("Rvalue.repeat_"),
            rv_shallow: g("Rvalue.shallowInitBox"),
            rv_cfd: g("Rvalue.copyForDeref"),
            rv_other: g("Rvalue.other"),
            st_assign: g("Statement.assign"),
            st_pm: g("Statement.placeMention"),
            st_sl: g("Statement.storageLive"),
            st_sd: g("Statement.storageDead"),
            st_setd: g("Statement.setDiscriminant"),
            st_nop: g("Statement.nop"),
            st_other: g("Statement.other"),
            sl_nil: g("StmtList.nil"),
            sl_cons: g("StmtList.cons"),
            sw_arm: g("SwitchTarget.arm"),
            tl_nil: g("TargetList.nil"),
            tl_cons: g("TargetList.cons"),
            tm_goto: g("Terminator.goto_"),
            tm_sw: g("Terminator.switchInt"),
            tm_ret: g("Terminator.return_"),
            tm_unr: g("Terminator.unreachable"),
            tm_drop: g("Terminator.drop_"),
            tm_call: g("Terminator.call_"),
            tm_assert: g("Terminator.assert_"),
            tm_resume: g("Terminator.resume"),
            tm_term: g("Terminator.terminate"),
            tm_other: g("Terminator.other"),
            bb_mk: g("BasicBlock.mk"),
            bl_nil: g("BlockList.nil"),
            bl_cons: g("BlockList.cons"),
            body_ty: g("MirBody"),
            body_mk: g("MirBody.mk"),
            meq: g("MEq"),
            meq_refl: g("MEq.refl"),
        }
    }
}

struct NdjsonEmitter<'a, W: Write> {
    w: W,
    syms: &'a SymIds,
    next_in: u32,
    next_ie: u32,
    apps: HashMap<(u32, u32), u32>,
    consts: HashMap<u32, u32>,
    tree_sizes: HashMap<u32, u64>,
    binnat_cache: HashMap<u64, u32>,
    lines_emitted: usize,
    new_exprs_emitted: u64,
    naive_tree_exprs: u64,
    decls_emitted: u64,
    dedup_enabled: bool,
}

impl<'a, W: Write> NdjsonEmitter<'a, W> {
    fn new(mut w: W, base: &BaseMeta, syms: &'a SymIds, dedup_enabled: bool) -> Self {
        w.write_all(&base.base_bytes).expect("write base");
        let mut tree_sizes = HashMap::new();
        for &ie in base.const_ie.values() {
            tree_sizes.insert(ie, 1);
        }
        Self {
            w,
            syms,
            next_in: base.next_in,
            next_ie: base.next_ie,
            apps: base.existing_apps.clone(),
            consts: base.existing_consts.clone(),
            tree_sizes,
            binnat_cache: HashMap::new(),
            lines_emitted: base.base_lines,
            new_exprs_emitted: 0,
            naive_tree_exprs: 0,
            decls_emitted: 0,
            dedup_enabled,
        }
    }

    fn emit_name_str(&mut self, pre: u32, s: &str) -> u32 {
        let id = self.next_in;
        self.next_in += 1;
        writeln!(self.w, "{{\"in\":{id},\"str\":{{\"pre\":{pre},\"str\":\"{s}\"}}}}").unwrap();
        self.lines_emitted += 1;
        id
    }

    fn emit_const(&mut self, name_id: u32) -> u32 {
        if let Some(&id) = self.consts.get(&name_id) {
            return id;
        }
        let id = self.next_ie;
        self.next_ie += 1;
        writeln!(self.w, "{{\"const\":{{\"name\":{name_id},\"us\":[]}},\"ie\":{id}}}").unwrap();
        self.lines_emitted += 1;
        self.new_exprs_emitted += 1;
        self.consts.insert(name_id, id);
        self.tree_sizes.insert(id, 1);
        id
    }

    fn app(&mut self, f: u32, a: u32) -> u32 {
        if self.dedup_enabled {
            if let Some(&id) = self.apps.get(&(f, a)) {
                return id;
            }
        }
        let id = self.next_ie;
        self.next_ie += 1;
        writeln!(self.w, "{{\"app\":{{\"arg\":{a},\"fn\":{f}}},\"ie\":{id}}}").unwrap();
        self.lines_emitted += 1;
        self.new_exprs_emitted += 1;
        let ts = 1 + self.tree_sizes.get(&f).copied().unwrap_or(1)
            + self.tree_sizes.get(&a).copied().unwrap_or(1);
        self.tree_sizes.insert(id, ts);
        if self.dedup_enabled {
            self.apps.insert((f, a), id);
        }
        id
    }

    fn app2(&mut self, f: u32, a: u32, b: u32) -> u32 {
        let t = self.app(f, a);
        self.app(t, b)
    }

    fn app3(&mut self, f: u32, a: u32, b: u32, c: u32) -> u32 {
        let t = self.app2(f, a, b);
        self.app(t, c)
    }

    fn app4(&mut self, f: u32, a: u32, b: u32, c: u32, d: u32) -> u32 {
        let t = self.app3(f, a, b, c);
        self.app(t, d)
    }

    fn emit_bool(&self, b: bool) -> u32 {
        if b { self.syms.mbool_tt } else { self.syms.mbool_ff }
    }

    fn emit_binnat(&mut self, n: u64) -> u32 {
        if self.dedup_enabled {
            if let Some(&id) = self.binnat_cache.get(&n) {
                return id;
            }
        }
        let id = if n == 0 {
            self.syms.bn_z
        } else {
            let sub = self.emit_binnat(n >> 1);
            let ctor = if (n & 1) == 0 { self.syms.bn_b0 } else { self.syms.bn_b1 };
            self.app(ctor, sub)
        };
        if self.dedup_enabled {
            self.binnat_cache.insert(n, id);
        }
        id
    }

    fn emit_opt_nat(&mut self, o: Option<u64>) -> u32 {
        match o {
            None => self.syms.opt_none,
            Some(v) => {
                let n = self.emit_binnat(v);
                self.app(self.syms.opt_some, n)
            }
        }
    }

    fn emit_place(&mut self, p: &MPlace) -> u32 {
        let loc = self.emit_binnat(p.local);
        let mut list = self.syms.pl_nil;
        for elem in p.projs.iter().rev() {
            let pe = match *elem {
                MProj::Deref => self.syms.pe_deref,
                MProj::Field(i) => {
                    let n = self.emit_binnat(i);
                    self.app(self.syms.pe_field, n)
                }
                MProj::Index(i) => {
                    let n = self.emit_binnat(i);
                    self.app(self.syms.pe_index, n)
                }
                MProj::ConstIndex(i) => {
                    let n = self.emit_binnat(i);
                    self.app(self.syms.pe_cidx, n)
                }
                MProj::Subslice => self.syms.pe_subslice,
                MProj::Downcast(i) => {
                    let n = self.emit_binnat(i);
                    self.app(self.syms.pe_downcast, n)
                }
                MProj::OpaqueCast => self.syms.pe_opaque,
            };
            list = self.app2(self.syms.pl_cons, pe, list);
        }
        self.app2(self.syms.place_mk, loc, list)
    }

    fn emit_operand(&mut self, op: &MOperand) -> u32 {
        match op {
            MOperand::Copy(p) => {
                let pe = self.emit_place(p);
                self.app(self.syms.op_copy, pe)
            }
            MOperand::Move(p) => {
                let pe = self.emit_place(p);
                self.app(self.syms.op_move, pe)
            }
            MOperand::ConstVal(t) => {
                let n = self.emit_binnat(*t);
                self.app(self.syms.op_const, n)
            }
        }
    }

    fn emit_oplist(&mut self, ops: &[MOperand]) -> u32 {
        let mut list = self.syms.ol_nil;
        for o in ops.iter().rev() {
            let oe = self.emit_operand(o);
            list = self.app2(self.syms.ol_cons, oe, list);
        }
        list
    }

    fn emit_rvalue(&mut self, rv: &MRval) -> u32 {
        match rv {
            MRval::Use(op, rt) => {
                let oe = self.emit_operand(op);
                let b = self.emit_bool(*rt);
                self.app2(self.syms.rv_use, oe, b)
            }
            MRval::Ref(is_mut, p) => {
                let m = if *is_mut { self.syms.mut_mut } else { self.syms.mut_not };
                let pe = self.emit_place(p);
                self.app2(self.syms.rv_ref, m, pe)
            }
            MRval::RawPtr(is_mut, p) => {
                let m = if *is_mut { self.syms.mut_mut } else { self.syms.mut_not };
                let pe = self.emit_place(p);
                self.app2(self.syms.rv_rawptr, m, pe)
            }
            MRval::Len(p) => {
                let pe = self.emit_place(p);
                self.app(self.syms.rv_len, pe)
            }
            MRval::Cast(tag, op) => {
                let t = self.emit_binnat(*tag);
                let oe = self.emit_operand(op);
                self.app2(self.syms.rv_cast, t, oe)
            }
            MRval::BinOp(op, l, r) => {
                let bo = self.syms.binops[*op as usize];
                let le = self.emit_operand(l);
                let re = self.emit_operand(r);
                self.app3(self.syms.rv_binop, bo, le, re)
            }
            MRval::UnOp(op, v) => {
                let uo = self.syms.unops[*op as usize];
                let ve = self.emit_operand(v);
                self.app2(self.syms.rv_unop, uo, ve)
            }
            MRval::Aggregate(k, ops) => {
                let ke = self.emit_binnat(*k);
                let ole = self.emit_oplist(ops);
                self.app2(self.syms.rv_agg, ke, ole)
            }
            MRval::Discriminant(p) => {
                let pe = self.emit_place(p);
                self.app(self.syms.rv_discr, pe)
            }
            MRval::Repeat(op, cnt) => {
                let oe = self.emit_operand(op);
                let c = self.emit_binnat(*cnt);
                self.app2(self.syms.rv_repeat, oe, c)
            }
            MRval::ShallowInitBox(op) => {
                let oe = self.emit_operand(op);
                self.app(self.syms.rv_shallow, oe)
            }
            MRval::CopyForDeref(p) => {
                let pe = self.emit_place(p);
                self.app(self.syms.rv_cfd, pe)
            }
            MRval::Other(tag) => {
                let t = self.emit_binnat(*tag);
                self.app(self.syms.rv_other, t)
            }
        }
    }

    fn emit_stmt(&mut self, st: &MStmt) -> u32 {
        match st {
            MStmt::Assign(p, rv) => {
                let pe = self.emit_place(p);
                let rve = self.emit_rvalue(rv);
                self.app2(self.syms.st_assign, pe, rve)
            }
            MStmt::PlaceMention(p) => {
                let pe = self.emit_place(p);
                self.app(self.syms.st_pm, pe)
            }
            MStmt::StorageLive(l) => {
                let n = self.emit_binnat(*l);
                self.app(self.syms.st_sl, n)
            }
            MStmt::StorageDead(l) => {
                let n = self.emit_binnat(*l);
                self.app(self.syms.st_sd, n)
            }
            MStmt::SetDiscriminant(p, v) => {
                let pe = self.emit_place(p);
                let ve = self.emit_binnat(*v);
                self.app2(self.syms.st_setd, pe, ve)
            }
            MStmt::Nop => self.syms.st_nop,
            MStmt::Other(t) => {
                let n = self.emit_binnat(*t);
                self.app(self.syms.st_other, n)
            }
        }
    }

    fn emit_term(&mut self, tm: &MTerm) -> u32 {
        match tm {
            MTerm::Goto(bb) => {
                let n = self.emit_binnat(*bb);
                self.app(self.syms.tm_goto, n)
            }
            MTerm::SwitchInt(discr, arms, ow) => {
                let de = self.emit_operand(discr);
                let mut tl = self.syms.tl_nil;
                for &(val, bb) in arms.iter().rev() {
                    let ve = self.emit_binnat(val);
                    let be = self.emit_binnat(bb);
                    let arm = self.app2(self.syms.sw_arm, ve, be);
                    tl = self.app2(self.syms.tl_cons, arm, tl);
                }
                let owe = self.emit_binnat(*ow);
                self.app3(self.syms.tm_sw, de, tl, owe)
            }
            MTerm::Return => self.syms.tm_ret,
            MTerm::Unreachable => self.syms.tm_unr,
            MTerm::Drop(p, tgt, unw) => {
                let pe = self.emit_place(p);
                let te = self.emit_binnat(*tgt);
                let ue = self.emit_opt_nat(*unw);
                self.app3(self.syms.tm_drop, pe, te, ue)
            }
            MTerm::Call(callee, args, dest, tgt) => {
                let ce = self.emit_binnat(*callee);
                let ae = self.emit_oplist(args);
                let de = self.emit_place(dest);
                let te = self.emit_opt_nat(*tgt);
                self.app4(self.syms.tm_call, ce, ae, de, te)
            }
            MTerm::Assert(cond, exp, tgt) => {
                let ce = self.emit_operand(cond);
                let ee = self.emit_bool(*exp);
                let te = self.emit_binnat(*tgt);
                self.app3(self.syms.tm_assert, ce, ee, te)
            }
            MTerm::Resume => self.syms.tm_resume,
            MTerm::Terminate => self.syms.tm_term,
            MTerm::Other(t) => {
                let n = self.emit_binnat(*t);
                self.app(self.syms.tm_other, n)
            }
        }
    }

    fn emit_body_decl(&mut self, ns_id: u32, idx: usize, body: &MBody, emit_thm: bool) {
        let arg_e = self.emit_binnat(body.arg_count);
        let loc_e = self.emit_binnat(body.local_count);
        let mut bl = self.syms.bl_nil;
        for bb in body.blocks.iter().rev() {
            let cl = self.emit_bool(bb.is_cleanup);
            let mut sl = self.syms.sl_nil;
            for st in bb.stmts.iter().rev() {
                let se = self.emit_stmt(st);
                sl = self.app2(self.syms.sl_cons, se, sl);
            }
            let te = self.emit_term(&bb.term);
            let bbe = self.app3(self.syms.bb_mk, cl, sl, te);
            bl = self.app2(self.syms.bl_cons, bbe, bl);
        }
        let body_val = self.app3(self.syms.body_mk, arg_e, loc_e, bl);
        self.naive_tree_exprs += self.tree_sizes.get(&body_val).copied().unwrap_or(1);

        let def_name = self.emit_name_str(ns_id, &format!("b{idx}"));
        let body_ty = self.syms.body_ty;
        writeln!(
            self.w,
            "{{\"def\":{{\"all\":[{def_name}],\"hints\":{{\"regular\":1}},\"levelParams\":[],\"name\":{def_name},\"safety\":\"safe\",\"type\":{body_ty},\"value\":{body_val}}}}}"
        )
        .unwrap();
        self.lines_emitted += 1;
        self.decls_emitted += 1;

        if emit_thm {
            let body_const = self.emit_const(def_name);
            let eq_ty = self.app3(self.syms.meq, body_ty, body_const, body_const);
            let eq_prf = self.app2(self.syms.meq_refl, body_ty, body_const);
            self.naive_tree_exprs += self.tree_sizes.get(&eq_ty).copied().unwrap_or(1);
            self.naive_tree_exprs += self.tree_sizes.get(&eq_prf).copied().unwrap_or(1);
            let thm_name = self.emit_name_str(ns_id, &format!("wf{idx}"));
            writeln!(
                self.w,
                "{{\"thm\":{{\"all\":[{thm_name}],\"levelParams\":[],\"name\":{thm_name},\"type\":{eq_ty},\"value\":{eq_prf}}}}}"
            )
            .unwrap();
            self.lines_emitted += 1;
            self.decls_emitted += 1;
        }
    }
}

type OrigMirFn = for<'tcx> fn(TyCtxt<'tcx>, LocalDefId) -> &'tcx Steal<Body<'tcx>>;
static ORIG_MIR: OnceLock<OrigMirFn> = OnceLock::new();
static BODIES: OnceLock<Mutex<BTreeMap<u32, MBody>>> = OnceLock::new();

fn bodies_map() -> &'static Mutex<BTreeMap<u32, MBody>> {
    BODIES.get_or_init(|| Mutex::new(BTreeMap::new()))
}

fn hooked_mir<'tcx>(tcx: TyCtxt<'tcx>, def: LocalDefId) -> &'tcx Steal<Body<'tcx>> {
    let orig = ORIG_MIR.get().unwrap();
    let steal = orig(tcx, def);
    {
        let guard = steal.borrow();
        let mb = lower_body(tcx, def, &guard);
        bodies_map().lock().unwrap().insert(def.local_def_index.as_u32(), mb);
    }
    steal
}

fn override_queries(_sess: &rustc_session::Session, providers: &mut Providers) {
    let _ = ORIG_MIR.set(providers.queries.mir_drops_elaborated_and_const_checked);
    providers.queries.mir_drops_elaborated_and_const_checked = hooked_mir;
}

fn read_vmhwm_kb() -> u64 {
    if let Ok(s) = fs::read_to_string("/proc/self/status") {
        for line in s.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                return rest.split_whitespace().next().and_then(|x| x.parse().ok()).unwrap_or(0);
            }
        }
    }
    0
}

struct NdjsonCallbacks;

impl Callbacks for NdjsonCallbacks {
    fn config(&mut self, config: &mut interface::Config) {
        config.opts.unstable_opts.mir_preserve_ub = true;
        config.override_queries = Some(override_queries);
    }

    fn after_analysis<'tcx>(
        &mut self,
        _compiler: &interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        let t_capture0 = Instant::now();
        let keys = tcx.mir_keys(());
        for &local_def in keys.iter() {
            let def_id = local_def.to_def_id();
            if matches!(tcx.def_kind(def_id), DefKind::Ctor(..)) {
                let b = tcx.optimized_mir(def_id);
                let mb = lower_body(tcx, local_def, b);
                bodies_map().lock().unwrap().insert(local_def.local_def_index.as_u32(), mb);
            } else if !bodies_map().lock().unwrap().contains_key(&local_def.local_def_index.as_u32()) {
                let _ = tcx.mir_drops_elaborated_and_const_checked(local_def);
            }
        }
        let capture_ms = t_capture0.elapsed().as_secs_f64() * 1000.0;

        let mut all_bodies: Vec<MBody> = bodies_map().lock().unwrap().values().cloned().collect();
        // Sort deterministically by body complexity (largest first? No: deterministic by name,
        // or preserve DefId order so 100/1000 slices are representative mixes across modules!)
        all_bodies.sort_by(|a, b| a.name.cmp(&b.name));

        let base_path = env::var("NDJSON_BASE").expect("NDJSON_BASE");
        let out_dir = env::var("NDJSON_OUT_DIR").expect("NDJSON_OUT_DIR");
        let stats_path = env::var("NDJSON_STATS_OUT").expect("NDJSON_STATS_OUT");
        let emit_thms = env::var("NDJSON_EMIT_THMS").as_deref() != Ok("0");
        let limits_str = env::var("NDJSON_LIMITS").unwrap_or_else(|_| "100,1000,0".to_string());
        let replicas: usize = env::var("NDJSON_REPLICAS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(1);
        let shard_count: usize = env::var("NDJSON_SHARD_COUNT")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(0);

        fs::create_dir_all(&out_dir).unwrap();
        let base = load_base_ndjson(&base_path);
        let syms = SymIds::from_base(&base);

        let total_bodies = all_bodies.len();
        let total_bbs: usize = all_bodies.iter().map(|b| b.blocks.len()).sum();
        let total_stmts: usize = all_bodies
            .iter()
            .map(|b| b.blocks.iter().map(|bb| bb.stmts.len()).sum::<usize>())
            .sum();

        let mut runs_json = Vec::new();
        for lim_tok in limits_str.split(',') {
            let lim: usize = lim_tok.trim().parse().unwrap_or(0);
            let slice_len = if lim == 0 || lim > total_bodies {
                total_bodies
            } else {
                lim
            };
            let label = if lim == 0 {
                format!("all_{slice_len}")
            } else {
                format!("n_{slice_len}")
            };
            let out_file = format!("{out_dir}/zerocopy_{label}.ndjson");

            let t0 = Instant::now();
            let f = File::create(&out_file).unwrap();
            let bw = BufWriter::with_capacity(1 << 20, f);
            let mut em = NdjsonEmitter::new(bw, &base, &syms, true);
            let ns_id = em.emit_name_str(0, "ZerocopyMir");
            for (i, body) in all_bodies[..slice_len].iter().enumerate() {
                em.emit_body_decl(ns_id, i, body, emit_thms);
            }
            em.w.flush().unwrap();
            let emit_s = t0.elapsed().as_secs_f64();
            let file_bytes = fs::metadata(&out_file).unwrap().len();
            let ratio = if em.new_exprs_emitted > 0 {
                em.naive_tree_exprs as f64 / em.new_exprs_emitted as f64
            } else {
                1.0
            };
            let vmhwm_kb = read_vmhwm_kb();

            runs_json.push(format!(
                "{{\"label\":\"{label}\",\"path\":\"{out_file}\",\"bodies\":{slice_len},\"decls\":{},\"lines\":{},\"bytes\":{file_bytes},\"new_exprs_deduped\":{},\"naive_tree_exprs\":{},\"dedup_ratio\":{:.2},\"emit_s\":{:.4},\"vmhwm_kb\":{vmhwm_kb}}}",
                em.decls_emitted, em.lines_emitted, em.new_exprs_emitted, em.naive_tree_exprs, ratio, emit_s
            ));
        }

        // Optional multi-replica scaled cone (for ~100MB / ~350-500MB real-MIR stress tests)
        let mut replica_json = String::from("null");
        if replicas > 1 {
            let out_file = format!("{out_dir}/zerocopy_x{replicas}.ndjson");
            let t0 = Instant::now();
            let f = File::create(&out_file).unwrap();
            let bw = BufWriter::with_capacity(1 << 20, f);
            // Emit distinct body namespaces; note: if we want the file to grow linearly in Expr records
            // (as distinct functions in distinct crates would), we perturb one tag (replica ID as arg_count offset)
            // OR keep exact bodies with distinct defs. Actually, real multi-crate code has distinct bodies
            // (different local counts/block layouts/callees), so adding replica offset to callee_tag gives realistic
            // cross-crate Expr sharing (shared BinNats/Places/Operands, distinct Call/Block/Body nodes)!
            let mut em = NdjsonEmitter::new(bw, &base, &syms, true);
            for r in 0..replicas {
                let ns_id = em.emit_name_str(0, &format!("ZcCrate{r}"));
                for (i, body) in all_bodies.iter().enumerate() {
                    let mut b_copy = body.clone();
                    if r > 0 {
                        // Make each crate replica's bodies distinct ASTs while preserving realistic MIR structure
                        b_copy.arg_count = body.arg_count + (r as u64) * 1000;
                        for bb in &mut b_copy.blocks {
                            if let MTerm::Call(ref mut ctag, _, _, _) = bb.term {
                                *ctag = ctag.wrapping_add((r as u64) << 28);
                            }
                        }
                    }
                    em.emit_body_decl(ns_id, i, &b_copy, emit_thms);
                }
            }
            em.w.flush().unwrap();
            let emit_s = t0.elapsed().as_secs_f64();
            let file_bytes = fs::metadata(&out_file).unwrap().len();
            let ratio = if em.new_exprs_emitted > 0 {
                em.naive_tree_exprs as f64 / em.new_exprs_emitted as f64
            } else {
                1.0
            };
            replica_json = format!(
                "{{\"replicas\":{replicas},\"path\":\"{out_file}\",\"bodies\":{},\"decls\":{},\"lines\":{},\"bytes\":{file_bytes},\"new_exprs_deduped\":{},\"naive_tree_exprs\":{},\"dedup_ratio\":{:.2},\"emit_s\":{:.4},\"vmhwm_kb\":{}}}",
                total_bodies * replicas, em.decls_emitted, em.lines_emitted, em.new_exprs_emitted, em.naive_tree_exprs, ratio, emit_s, read_vmhwm_kb()
            );
        }

        // Optional per-item shards
        let mut shards_emitted = 0usize;
        let mut shard_bytes_total = 0u64;
        if shard_count > 0 {
            let shard_dir = format!("{out_dir}/shards");
            fs::create_dir_all(&shard_dir).unwrap();
            let n = shard_count.min(total_bodies);
            for (i, body) in all_bodies[..n].iter().enumerate() {
                let sp = format!("{shard_dir}/item_{i:04}.ndjson");
                let f = File::create(&sp).unwrap();
                let bw = BufWriter::with_capacity(64 * 1024, f);
                let mut em = NdjsonEmitter::new(bw, &base, &syms, true);
                let ns_id = em.emit_name_str(0, "ZerocopyMir");
                em.emit_body_decl(ns_id, i, body, emit_thms);
                em.w.flush().unwrap();
                shard_bytes_total += fs::metadata(&sp).unwrap().len();
                shards_emitted += 1;
            }
        }

        let summary = format!(
            "{{\"crate\":\"{}\",\"total_bodies\":{total_bodies},\"total_bbs\":{total_bbs},\"total_stmts\":{total_stmts},\"capture_ms\":{:.2},\"base_lines\":{},\"base_bytes\":{},\"runs\":[{}],\"replica_run\":{replica_json},\"shards_emitted\":{shards_emitted},\"shard_bytes_total\":{shard_bytes_total}}}",
            tcx.crate_name(LOCAL_CRATE).as_str(),
            capture_ms,
            base.base_lines,
            base.base_bytes.len(),
            runs_json.join(","),
        );
        fs::write(&stats_path, summary).unwrap();
        Compilation::Stop
    }
}

fn crate_name_from_args(args: &[String]) -> Option<String> {
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--crate-name" && i + 1 < args.len() {
            return Some(args[i + 1].clone());
        }
        if let Some(rest) = args[i].strip_prefix("--crate-name=") {
            return Some(rest.to_string());
        }
        i += 1;
    }
    None
}

fn main() {
    let raw_args: Vec<String> = env::args().collect();
    let (is_wrapper, real_rustc, compiler_args) = if raw_args.len() >= 2
        && (raw_args[1].ends_with("/rustc") || raw_args[1] == "rustc")
    {
        let mut v = vec![raw_args[1].clone()];
        v.extend_from_slice(&raw_args[2..]);
        (true, Some(raw_args[1].clone()), v)
    } else {
        (false, None, raw_args.clone())
    };

    if let Ok(filter) = env::var("PROBE_CRATE_FILTER") {
        let cname = crate_name_from_args(&compiler_args);
        if cname.as_deref() != Some(filter.as_str()) {
            if is_wrapper {
                let status = Command::new(real_rustc.unwrap())
                    .args(&compiler_args[1..])
                    .status()
                    .expect("exec real rustc");
                std::process::exit(status.code().unwrap_or(1));
            }
        }
    }

    let mut cb = NdjsonCallbacks;
    rustc_driver::compiler_entrypoint(&compiler_args, &mut cb);
}
