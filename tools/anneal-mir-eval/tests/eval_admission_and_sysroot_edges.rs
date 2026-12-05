// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Static admission, Profile v2 raw-pointer/metadata checks, sysroot number
//! helpers, and unmodeled Profile v2 evaluator dispatch edge cases.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    AggregateKind, AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallerMemory, CastKind,
    ConstLit, CoreCallOp, EvalConfig, FaultDetail, FaultKind, IntTy, IntWidth, Mutability, Operand,
    Outcome, PanicStrategy, Place, Program, ProjectionElem, PtrVal, Rvalue, ScalarVal, Scope,
    Statement, SysrootNumKind, SysrootNumOp, TargetEndian, Terminator, Ty, UnOp, UnwindAction, Val,
    eval::{
        body_fake_address_of_valid_v2, body_has_raw_ptr_local_v2, is_fake_ptr_metadata_local_v2,
    },
    eval_body_with_caller_mem, eval_body_with_config, sysroot_num_bin_op, sysroot_num_body,
    validate_body_entry, validate_body_in_program, validate_program_config,
};

const U8_ITY: IntTy = IntTy { width: IntWidth::I8, signed: false };
const U8_TY: Ty = Ty::Int(U8_ITY);
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
const CONT: UnwindAction = UnwindAction::Continue;

fn p_slice(elem: Ty) -> Ty {
    let inner = Box::new(Ty::Slice { elem: Box::new(elem) });
    Ty::RawPtr { mutability: Mutability::Shared, pointee: inner }
}

fn r_slice() -> Ty {
    let inner = Box::new(Ty::Slice { elem: Box::new(U8_TY) });
    Ty::Ref { mutability: Mutability::Shared, pointee: inner }
}

fn copy(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn mv(local: u32) -> Operand {
    Operand::Move { local, projection: Vec::new() }
}

fn c_u8(bits: u8) -> Operand {
    Operand::Constant { ty: U8_TY, lit: ConstLit::Scalar { bits: u128::from(bits) } }
}

fn deref(local: u32) -> Place {
    Place { local, projection: vec![ProjectionElem::Deref] }
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}

fn b_with(id: &str, arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: id.to_string() }
}

fn r_body(arg_count: usize, local_tys: Vec<Ty>, stmts: Vec<Statement>) -> Body {
    b_with("f", arg_count, local_tys, vec![blk(stmts, Terminator::Ret)])
}

fn two_bb(t: Terminator, ty: Ty) -> Body {
    b_with("two", 0, vec![ty], vec![blk(Vec::new(), t), blk(Vec::new(), Terminator::Ret)])
}

fn call_t(callee: u32, args: Vec<Operand>, tgt: Option<u32>, unwind: UnwindAction) -> Terminator {
    Terminator::Call { callee, args, dst_local: 0, dst_projection: Vec::new(), target: tgt, unwind }
}

fn prog(ver: u32, bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::Crate,
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: false,
        mir_profile_version: ver,
    }
}

fn fail_adm(res: Result<(), FaultDetail>, needle: &str) {
    let err = res.unwrap_err();
    assert_eq!(err.kind, FaultKind::Unsupported, "{err:?}");
    assert!(err.reason.contains(needle), "expected {needle:?} in {:?}", err.reason);
}

fn fail_out(outcome: &Outcome, needle: &str) {
    let Outcome::Fault(err) = outcome else {
        panic!("expected Unsupported fault ({needle}), got {outcome:?}");
    };
    assert_eq!(err.kind, FaultKind::Unsupported, "{err:?}");
    assert!(err.reason.contains(needle), "expected {needle:?} in {:?}", err.reason);
}

#[test]
fn validate_body_in_program_v1_call_and_transitive_admission_edges() {
    let v1 = EvalConfig::profile_v1();
    assert!(v1.is_strict_profile_v1());
    assert!(!v1.enable_profile_v2());

    let use1 = assign(0, Rvalue::Use { operand: copy(1), with_retag: false });
    let callee = b_with("id", 1, vec![U8_TY, U8_TY], vec![blk(vec![use1], Terminator::Ret)]);
    let c_t = call_t(1, vec![copy(1)], Some(1), CONT);
    let caller_ok =
        b_with("c", 1, vec![U8_TY, U8_TY], vec![blk(vec![], c_t), blk(vec![], Terminator::Ret)]);
    let good = prog(1, vec![caller_ok.clone(), callee.clone()]);
    validate_body_in_program(&good, &good.bodies[0], &v1).unwrap();

    let with_call = |t: Terminator| {
        let mut p = good.clone();
        p.bodies[0].blocks[0].terminator = t;
        p
    };
    let mut unsafe_c = good.clone();
    unsafe_c.bodies[1].is_unsafe = true;
    let mut clean_b = good.clone();
    clean_b.bodies[0].blocks[0].cleanup = true;
    let mut bad_arg = good.clone();
    bad_arg.bodies[0].local_tys = vec![U8_TY, U16_TY];
    let mut bad_ret = good.clone();
    bad_ret.bodies[1].local_tys[0] = U16_TY;

    let proj_c = Terminator::Call {
        callee: 1,
        args: vec![copy(1)],
        dst_local: 0,
        dst_projection: vec![ProjectionElem::Field { field_idx: 0, ty: U8_TY }],
        target: Some(1),
        unwind: CONT,
    };
    for p in [
        with_call(call_t(9, vec![copy(1)], Some(1), CONT)),
        unsafe_c,
        clean_b,
        with_call(call_t(1, vec![copy(1)], Some(1), UnwindAction::Cleanup { block: 1 })),
        with_call(call_t(1, vec![copy(1)], Some(9), CONT)),
        with_call(proj_c),
        with_call(call_t(1, vec![mv(0)], Some(1), CONT)),
        with_call(call_t(1, Vec::new(), Some(1), CONT)),
        bad_arg,
        bad_ret,
    ] {
        fail_adm(validate_body_in_program(&p, &p.bodies[0], &v1), "Profile v1 call terminator");
    }

    let bad_op = Rvalue::Binary { op: BinOp::Add, left: copy(1), right: c_u8(1) };
    let bad_sib =
        b_with("s", 1, vec![U8_TY, U16_TY], vec![blk(vec![assign(0, bad_op)], Terminator::Ret)]);
    for sib in [bad_sib, b_with("ty", 0, vec![Ty::Str], vec![blk(vec![], Terminator::Ret)])] {
        let p = prog(1, vec![caller_ok.clone(), callee.clone(), sib]);
        fail_adm(validate_body_in_program(&p, &p.bodies[0], &v1), "transitive Profile v1");
    }

    // SysrootCall passes when well-typed and fails on mismatched destination.
    let sys_t = Terminator::SysrootCall {
        op: SysrootNumOp { kind: SysrootNumKind::UncheckedAdd, ty: U8_ITY },
        args: vec![copy(1), c_u8(2)],
        dst_local: 0,
        dst_projection: Vec::new(),
        target: Some(1),
        unwind: CONT,
    };
    let mut sys_b = two_bb(sys_t, U8_TY);
    sys_b.arg_count = 1;
    sys_b.local_tys.push(U8_TY);
    let sys_ok = prog(1, vec![sys_b]);
    validate_body_in_program(&sys_ok, &sys_ok.bodies[0], &v1).unwrap();
    let mut sys_bad = sys_ok;
    sys_bad.bodies[0].local_tys[0] = U16_TY;
    fail_adm(validate_body_in_program(&sys_bad, &sys_bad.bodies[0], &v1), "Profile v1 call");
}

#[test]
fn validate_program_config_body_entry_and_v2_raw_ptr_edges() {
    let v1 = EvalConfig::profile_v1();
    let v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let b1 = b_with("id_a", 0, vec![U8_TY], vec![blk(vec![], Terminator::Ret)]);
    let b2 = b_with("id_b", 0, vec![U8_TY], vec![blk(vec![], Terminator::Ret)]);
    let p_err = |p: Program, c: EvalConfig, n: &str| fail_adm(validate_program_config(&p, &c), n);
    let b_err = |b: Body, c: EvalConfig, n: &str| fail_adm(validate_body_entry(&b, &c), n);

    let mut p32 = prog(1, vec![b1.clone()]);
    p32.pointer_width_bits = 32;
    let mut oob_entry = prog(1, vec![b1.clone()]);
    oob_entry.entry_def_id = 1;
    p_err(p32, v1, "only 64-bit targets are supported");
    p_err(prog(2, vec![b1.clone()]), v1, "strict Profile v1 requires mir_profile_version == 1");
    p_err(prog(1, vec![b1.clone()]), v2, "Profile v2 requires mir_profile_version == 2 (got 1)");
    p_err(prog(2, vec![b1.clone()]), EvalConfig::profile_v2(TargetEndian::Big), "little-endian");
    p_err(prog(1, Vec::new()), v1, "MIR program has no bodies");
    p_err(oob_entry, v1, "entry_def_id out of bounds");
    p_err(prog(1, vec![b_with("", 0, vec![U8_TY], vec![])]), v1, "MIR body identity is empty");
    p_err(prog(1, vec![b1.clone(), b_with("id_a", 0, vec![U8_TY], vec![])]), v1, "duplicate");
    validate_program_config(&prog(1, vec![b1, b2]), &v1).unwrap();

    // Structural `validate_body_entry` checks.
    let mut bad_stor = r_body(0, vec![U8_TY], vec![Statement::StorageLive { local: 1 }]);
    let bad_discr = assign(0, Rvalue::Discriminant { place: Place::local(1) });
    let bad_cast =
        assign(0, Rvalue::Cast { cast_kind: CastKind::IntToInt, operand: copy(1), ty: U8_TY });
    b_err(b_with("", 0, vec![U8_TY], vec![blk(vec![], Terminator::Ret)]), v1, "identity is empty");
    b_err(b_with("e", 0, vec![U8_TY], Vec::new()), v1, "no basic blocks");
    b_err(r_body(1, vec![U8_TY], Vec::new()), v1, "exceeds local_tys");
    b_err(bad_stor.clone(), v1, "storage annotation local id out of bounds");
    bad_stor.blocks[0].statements[0] = Statement::StorageDead { local: 1 };
    b_err(bad_stor, v1, "storage annotation local id out of bounds");
    b_err(r_body(1, vec![U16_TY, Ty::Ordering], vec![bad_discr]), v1, "discriminant assignment");
    b_err(r_body(1, vec![U16_TY, U8_TY], vec![bad_cast]), v1, "cast assignment destination");
    b_err(r_body(0, vec![Ty::Str], Vec::new()), v2, "unsupported local variable type");

    // Valid `FakeForPtrMetadata` temporary vs ordinary raw pointer and misuse.
    let ps = p_slice(U8_TY);
    let mut valid_fake = r_body(
        1,
        vec![USIZE_TY, r_slice(), ps.clone()],
        vec![
            assign(2, Rvalue::FakeAddressOf { place: deref(1) }),
            assign(0, Rvalue::Unary { op: UnOp::PtrMetadata, operand: mv(2) }),
        ],
    );
    assert!(is_fake_ptr_metadata_local_v2(&valid_fake, 2));
    assert!(!body_has_raw_ptr_local_v2(&valid_fake));
    assert!(body_fake_address_of_valid_v2(&valid_fake));
    validate_body_entry(&valid_fake, &v2).unwrap();

    valid_fake.blocks[0].statements.clear();
    assert!(!is_fake_ptr_metadata_local_v2(&valid_fake, 2));
    assert!(body_has_raw_ptr_local_v2(&valid_fake));
    b_err(valid_fake, v2, "mixing reference and raw-pointer locals");

    // Non-metadata `FakeAddressOf` shapes fail without `&T` masking them.
    let fao = |loc| Rvalue::FakeAddressOf { place: deref(loc) };
    let proj_st =
        Statement::Assign { local: 2, projection: vec![ProjectionElem::Deref], value: fao(1) };
    let sw_term = Terminator::SwitchInt { operand: copy(2), targets: Vec::new(), otherwise: 0 };
    let bad_use =
        vec![assign(2, fao(1)), assign(0, Rvalue::Use { operand: mv(2), with_retag: false })];
    for b in [
        r_body(2, vec![USIZE_TY, ps.clone(), ps.clone()], vec![assign(1, fao(2))]),
        r_body(1, vec![ps.clone(); 3], vec![proj_st]),
        r_body(1, vec![USIZE_TY, ps.clone(), p_slice(U16_TY)], vec![assign(2, fao(1))]),
        r_body(1, vec![ps.clone(), ps.clone(), ps.clone()], bad_use),
        b_with(
            "term",
            1,
            vec![USIZE_TY, ps.clone(), ps],
            vec![blk(vec![assign(2, fao(1))], sw_term)],
        ),
    ] {
        assert!(!is_fake_ptr_metadata_local_v2(&b, 2));
        assert!(!body_fake_address_of_valid_v2(&b));
        b_err(b, v2, "FakeAddressOf outside metadata-only");
    }
}

#[test]
fn sysroot_num_bin_op_and_sysroot_num_body_exhaustive() {
    let cases = [
        (SysrootNumKind::UncheckedAdd, BinOp::AddUnchecked, true),
        (SysrootNumKind::UncheckedSub, BinOp::SubUnchecked, true),
        (SysrootNumKind::UncheckedMul, BinOp::MulUnchecked, true),
        (SysrootNumKind::WrappingAdd, BinOp::Add, false),
        (SysrootNumKind::WrappingSub, BinOp::Sub, false),
        (SysrootNumKind::WrappingMul, BinOp::Mul, false),
    ];
    let i32_ity = IntTy { width: IntWidth::I32, signed: true };
    for (kind, expected_op, expected_unsafe) in cases {
        assert_eq!(sysroot_num_bin_op(kind), expected_op);
        let b = sysroot_num_body(SysrootNumOp { kind, ty: i32_ity });
        assert_eq!(b.arg_count, 2);
        assert_eq!(b.is_unsafe, expected_unsafe);
        assert_eq!(b.local_tys, vec![Ty::Int(i32_ity); 3]);
        assert_eq!(b.blocks.len(), 1);
        assert_eq!(b.blocks[0].terminator, Terminator::Ret);
        assert!(matches!(
            b.blocks[0].statements.as_slice(),
            [Statement::Assign { local: 0, projection, value: Rvalue::Binary { op, .. } }]
                if projection.is_empty() && *op == expected_op
        ));
    }
}

#[test]
fn eval_body_v2_panic_abort_and_unmodeled_dispatch_edges() {
    let v2 = EvalConfig::profile_v2(TargetEndian::Little);
    let run_v2 = |b: Body, needle: &str| {
        fail_out(&eval_body_with_config(&prog(2, vec![b]), 0, &[], 8, &v2).outcome, needle);
    };
    let str_ref = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Str) };
    let str_ptr = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
        len: 2,
    };

    for (arg_ty, arg, b0, h, unwind, needle) in [
        (
            U8_TY,
            Val::Scalar(ScalarVal::new(IntWidth::I8, false, 1)),
            b'o',
            false,
            CONT,
            "one shared `&str`",
        ),
        (str_ref.clone(), str_ptr.clone(), 0xff, false, CONT, "not valid UTF-8"),
        (str_ref.clone(), str_ptr.clone(), b'o', true, CONT, "crate-local #[panic_handler]"),
        (
            str_ref,
            str_ptr,
            b'o',
            false,
            UnwindAction::Cleanup { block: 0 },
            "non-cleanup unwind action",
        ),
    ] {
        let term = Terminator::CoreCall {
            op: CoreCallOp::PanicAbort,
            args: vec![copy(1)],
            dst: Place::local(0),
            target: None,
            unwind,
        };
        let mut p = prog(2, vec![b_with("p", 1, vec![Ty::Never, arg_ty], vec![blk(vec![], term)])]);
        p.panic = PanicStrategy::Abort;
        p.has_local_panic_handler = h;
        let bytes = vec![
            AllocByte::Init { byte: b0, prov: None },
            AllocByte::Init { byte: b'k', prov: None },
        ];
        let mem = CallerMemory {
            allocations: vec![Allocation {
                alloc_id: 1,
                align_log2: 0,
                mutability: Mutability::Shared,
                bytes,
                live: true,
            }],
        };
        fail_out(&eval_body_with_caller_mem(&p, 0, &[arg], mem, 8, &v2).outcome, needle);
    }

    // Unmodeled terminators, AssertKind, CoreCallOp, and Rvalue dispatch edges.
    for t in [Terminator::UnwindResume, Terminator::Unsupported] {
        run_v2(
            b_with("term", 0, vec![Ty::Unit], vec![blk(Vec::new(), t)]),
            "Profile v2 MIR terminator",
        );
    }
    let cond = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
    for msg in [
        AssertKind::DivByZero,
        AssertKind::RemByZero,
        AssertKind::OverflowNeg,
        AssertKind::Unsupported,
    ] {
        let a =
            Terminator::Assert { cond: cond.clone(), expected: true, msg, target: 1, unwind: CONT };
        run_v2(two_bb(a, Ty::Unit), "panicking Assert");
    }
    for op in [
        CoreCallOp::SliceIndexRange { mutability: Mutability::Shared, elem: U8_TY },
        CoreCallOp::SliceSplitAt { mutability: Mutability::Shared, elem: U8_TY },
        CoreCallOp::MemReplace { ty: U8_TY },
        CoreCallOp::CmpMin(U8_ITY),
    ] {
        let c = Terminator::CoreCall {
            op,
            args: vec![],
            dst: Place::local(0),
            target: Some(1),
            unwind: CONT,
        };
        run_v2(two_bb(c, U8_TY), "invalid CoreCallOp");
    }
    for rv in [
        Rvalue::Aggregate { aggregate_kind: AggregateKind::Array { elem: U8_TY }, fields: vec![] },
        Rvalue::Unsupported,
    ] {
        run_v2(r_body(0, vec![U8_TY], vec![assign(0, rv)]), "unmodeled Profile v2 MIR rvalue");
    }
}
