// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `format_rust_panic_reproducer` type/value/site
//! rendering, `find_panic_body_with_policy` `skip_unsafe` handling,
//! `eval_bin_op` char comparisons, and CLI `--seed` / `--arg equal` edges.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    fs,
    path::PathBuf,
    process::{self, Command},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_mir_eval::{
    AssertKind, BinOp, Block, Body, CallerMemory, ConstLit, EvalConfig, IntTy, IntWidth,
    Mutability, Operand, OrderingVal, PanicStrategy, ProbeConfig, ProbeReport, Program, PtrVal,
    Rvalue, Scope, Statement, TargetEndian, Terminator, TraceLocation, Ty, UnwindAction, Val,
    eval_bin_op, find_panic_body_with_policy, format_rust_panic_reproducer,
};

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U64_TY: Ty = Ty::Int(IntTy { width: IntWidth::I64, signed: false });
const USIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        let seq = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("{prefix}_{}_{seq}", process::id()));
        fs::create_dir_all(&dir).expect("create temp test directory");
        Self { path: dir }
    }

    fn write_file(&self, name: &str, contents: &str) -> PathBuf {
        let p = self.path.join(name);
        fs::write(&p, contents).expect("write temp capture file");
        p
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn copy(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn const_bool(b: bool) -> Operand {
    Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: u128::from(b) } }
}

fn const_u64(v: u64) -> Operand {
    Operand::Constant { ty: U64_TY, lit: ConstLit::Scalar { bits: u128::from(v) } }
}

fn make_program(bodies: Vec<Body>) -> Program {
    let mut roots = BTreeSet::new();
    for b in &bodies {
        roots.insert(b.identity.clone());
    }
    Program {
        scope: Scope::SelectedUnit { roots, instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    }
}

fn aborting_body(identity: &str, is_unsafe: bool, msg: AssertKind) -> Body {
    Body {
        arg_count: 0,
        is_unsafe,
        local_tys: vec![Ty::Unit],
        blocks: vec![
            Block {
                statements: Vec::new(),
                terminator: Terminator::Assert {
                    cond: const_bool(false),
                    expected: true,
                    msg,
                    target: 1,
                    unwind: UnwindAction::Terminate,
                },
                cleanup: false,
            },
            Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
        ],
        identity: identity.to_owned(),
    }
}

#[test]
fn find_panic_body_with_policy_respects_skip_unsafe() {
    let probe = ProbeConfig { max_cases: 4, fuel: 100, seed: 1 };
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);

    let safe_prog = make_program(vec![aborting_body(
        "rust-path-v1::demo::safe_abort",
        false,
        AssertKind::BoundsCheck,
    )]);
    let safe_res = find_panic_body_with_policy(&safe_prog, 0, &probe, &cfg, true);
    assert!(!safe_res.report.skipped_unsafe);
    assert!(safe_res.panic_counterexample.is_some());

    let unsafe_prog = make_program(vec![aborting_body(
        "rust-path-v1::demo::unsafe_abort",
        true,
        AssertKind::BoundsCheck,
    )]);
    let skipped = find_panic_body_with_policy(&unsafe_prog, 0, &probe, &cfg, true);
    assert!(skipped.report.skipped_unsafe);
    assert!(skipped.panic_counterexample.is_none());

    let included = find_panic_body_with_policy(&unsafe_prog, 0, &probe, &cfg, false);
    assert!(!included.report.skipped_unsafe);
    assert!(included.panic_counterexample.is_some());
}

#[test]
fn reproducer_formats_ordering_ranges_one_tuple_and_zst_ref() {
    let params = vec![
        Ty::Ordering,
        Ty::RangeTo { elem: Box::new(USIZE_TY) },
        Ty::RangeFrom { elem: Box::new(USIZE_TY) },
        Ty::Tuple { fields: vec![U8_TY] },
        Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(Ty::Unit) },
    ];
    let mut local_tys = vec![Ty::Unit];
    local_tys.extend(params);
    let body = Body {
        arg_count: 5,
        is_unsafe: false,
        local_tys,
        blocks: vec![Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false }],
        identity: "rust-path-v1::demo::format_types".to_owned(),
    };
    let prog = make_program(vec![body]);
    let args = [
        Val::Ordering(OrderingVal::Equal),
        Val::RangeTo(5),
        Val::RangeFrom(5),
        Val::Tuple(vec![Val::u8(1)]),
        Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 1, width: IntWidth::Isize }),
    ];

    let out = format_rust_panic_reproducer(
        &prog,
        0,
        &args,
        &CallerMemory::default(),
        None,
        TargetEndian::Little,
    );
    for needle in [
        "let arg0: core::cmp::Ordering = core::cmp::Ordering::Equal;",
        "let arg1: core::ops::RangeTo<usize> = ..5usize;",
        "let arg2: core::ops::RangeFrom<usize> = 5usize..;",
        "let arg3: (u8,) = (1u8,);",
        "let arg4: &() = &();",
        "#[should_panic]",
    ] {
        assert!(out.contains(needle), "missing `{needle}` in:\n{out}");
    }
    assert!(!out.contains("#[ignore"), "unexpected ignore attribute in:\n{out}");
}

#[test]
fn reproducer_expected_panic_messages_and_generic_site() {
    let loc = TraceLocation {
        step: 0,
        def_id: 0,
        is_sysroot: false,
        body_identity: None,
        block_idx: 0,
        stmt_idx: 0,
        is_terminator: true,
        kind: Some("abort".to_owned()),
    };
    for (msg, expected) in [
        (AssertKind::Overflow { op: BinOp::Sub }, "attempt to subtract with overflow"),
        (AssertKind::Overflow { op: BinOp::Mul }, "attempt to multiply with overflow"),
        (AssertKind::Overflow { op: BinOp::Shl }, "attempt to shift left with overflow"),
        (AssertKind::OverflowNeg, "attempt to negate with overflow"),
        (AssertKind::RemByZero, "attempt to calculate the remainder with a divisor of zero"),
    ] {
        let prog = make_program(vec![aborting_body("rust-path-v1::demo::panic_site", false, msg)]);
        let out = format_rust_panic_reproducer(
            &prog,
            0,
            &[],
            &CallerMemory::default(),
            Some(&loc),
            TargetEndian::Little,
        );
        let attr = format!("#[should_panic(expected = \"{expected}\")]");
        assert!(out.contains(&attr), "missing `{attr}` in:\n{out}");
    }

    let generic_prog = make_program(vec![aborting_body(
        "rust-path-v1::demo::catchable_abort",
        false,
        AssertKind::BoundsCheck,
    )]);
    let generic_out = format_rust_panic_reproducer(
        &generic_prog,
        0,
        &[],
        &CallerMemory::default(),
        None,
        TargetEndian::Little,
    );
    assert!(generic_out.contains("#[should_panic]"), "missing #[should_panic] in:\n{generic_out}");
    assert!(!generic_out.contains("#[ignore"), "unexpected ignore in:\n{generic_out}");
}

#[test]
fn eval_bin_op_cmp_equal_chars_returns_equal() {
    assert_eq!(
        eval_bin_op(BinOp::Cmp, &Val::Char('a'), &Val::Char('a')),
        Ok(Val::Ordering(OrderingVal::Equal))
    );
}

#[test]
fn cli_probe_seed_and_eval_ordering_equal() {
    // Abort only for random `x > 1000` with even LSB and low byte not in
    // `{0, 254}`, bypassing all `u64` boundary candidates while triggering on
    // roughly half of sampled inputs.
    let seed_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, U64_TY, U64_TY, Ty::Bool],
        blocks: vec![
            Block {
                statements: vec![
                    assign(
                        2,
                        Rvalue::Binary { op: BinOp::Rem, left: copy(1), right: const_u64(256) },
                    ),
                    assign(3, Rvalue::Binary { op: BinOp::Eq, left: copy(2), right: const_u64(0) }),
                ],
                terminator: Terminator::SwitchInt {
                    operand: copy(3),
                    targets: vec![(1, 4)],
                    otherwise: 1,
                },
                cleanup: false,
            },
            Block {
                statements: vec![assign(
                    3,
                    Rvalue::Binary { op: BinOp::Eq, left: copy(2), right: const_u64(254) },
                )],
                terminator: Terminator::SwitchInt {
                    operand: copy(3),
                    targets: vec![(1, 4)],
                    otherwise: 2,
                },
                cleanup: false,
            },
            Block {
                statements: vec![
                    assign(
                        2,
                        Rvalue::Binary { op: BinOp::BitAnd, left: copy(1), right: const_u64(1) },
                    ),
                    assign(3, Rvalue::Binary { op: BinOp::Eq, left: copy(2), right: const_u64(0) }),
                ],
                terminator: Terminator::SwitchInt {
                    operand: copy(3),
                    targets: vec![(1, 3)],
                    otherwise: 4,
                },
                cleanup: false,
            },
            Block {
                statements: vec![assign(
                    3,
                    Rvalue::Binary { op: BinOp::Le, left: copy(1), right: const_u64(1000) },
                )],
                terminator: Terminator::Assert {
                    cond: copy(3),
                    expected: true,
                    msg: AssertKind::BoundsCheck,
                    target: 4,
                    unwind: UnwindAction::Terminate,
                },
                cleanup: false,
            },
            Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
        ],
        identity: "rust-path-v1::demo::seed_abort".to_owned(),
    };

    let ord_body = Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Ordering, Ty::Ordering],
        blocks: vec![Block {
            statements: vec![assign(0, Rvalue::Use { operand: copy(1), with_retag: false })],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: "rust-path-v1::demo::id_ord".to_owned(),
    };

    let dir = TempDirGuard::new("mir_eval_cli_edges");
    let prog = make_program(vec![seed_body, ord_body]);
    let json_path =
        dir.write_file("capture.json", &serde_json::to_string(&prog).expect("serialize program"));
    let path_str = json_path.to_str().expect("utf8 path");
    let bin = env!("CARGO_BIN_EXE_anneal-mir-eval");

    let run_probe = |seed: &str| {
        let out = Command::new(bin)
            .args([
                "probe",
                path_str,
                "--body",
                "demo::seed_abort",
                "--cases",
                "64",
                "--seed",
                seed,
                "--json",
            ])
            .output()
            .expect("spawn probe");
        let reps: Vec<ProbeReport> =
            serde_json::from_slice(&out.stdout).expect("parse ProbeReport JSON array");
        reps.into_iter().next().expect("single ProbeReport").first_aborted.expect("aborted").args
    };

    let args_11a = run_probe("11");
    let args_11b = run_probe("11");
    let args_22 = run_probe("22");
    assert_eq!(args_11a, args_11b, "same seed must reproduce identical witness");
    assert_ne!(args_11a, args_22, "distinct --seed values must sample distinct witnesses");

    let eval_ord = Command::new(bin)
        .args(["eval", path_str, "--body", "demo::id_ord", "--arg", "equal", "--json"])
        .output()
        .expect("spawn eval");
    assert!(eval_ord.status.success(), "eval failed: {:?}", eval_ord);
    let stdout = String::from_utf8_lossy(&eval_ord.stdout);
    assert!(stdout.contains("\"equal\"") && !stdout.contains("\"less\""), "got:\n{stdout}");
}
