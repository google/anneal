// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-mir-eval` CLI `--find-panic` exit codes,
//! `eval` flags (`--query`, `--trace`, `--overflow-checks`, `--strict-v1`,
//! `--profile-v2`), `probe --include-unsafe`, and validation error contracts.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_mir_eval::{
    AllocByte, Allocation, AssertKind, BinOp, Block, Body, CallerMemory, ConstLit, CoreCallOp,
    FindPanicReport, IntTy, IntWidth, Mutability, Operand, PanicStrategy, Place, ProbeReport,
    Program, ProjectionElem, PtrVal, Query, Rvalue, Scope, Statement, Terminator, Ty, UnwindAction,
    Val,
};

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Self {
        static CTR: AtomicU64 = AtomicU64::new(0);
        let base = fs::canonicalize(std::env::temp_dir()).expect("canonical temp_dir");
        for _ in 0..1024 {
            let n = CTR.fetch_add(1, Ordering::Relaxed);
            let dir = base.join(format!("anneal-mir-eval-cli-{tag}-{}-{n}", std::process::id()));
            match fs::create_dir(&dir) {
                Ok(()) => return Self(dir),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("create temp dir {dir:?}: {e}"),
            }
        }
        panic!("exhausted temp dir attempts");
    }

    fn write_json<T: serde::Serialize>(&self, name: &str, val: &T) -> PathBuf {
        let p = self.0.join(name);
        let text = serde_json::to_string_pretty(val).expect("serialize json");
        fs::write(&p, text).expect("write json fixture");
        p
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_cli(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-mir-eval")).args(args).output().expect("spawn")
}

fn chk_out(args: &[&str], code: i32, needle: &str) -> String {
    let out = run_cli(args);
    assert_eq!(out.status.code(), Some(code), "{args:?}: {out:?}");
    let s = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(needle.is_empty() || s.contains(needle), "missing {needle:?} in {s}");
    s
}

fn chk_err(args: &[&str], code: i32, needle: &str) {
    let out = run_cli(args);
    assert_eq!(out.status.code(), Some(code), "{args:?}: {out:?}");
    let s = String::from_utf8_lossy(&out.stderr);
    assert!(s.contains(needle), "missing {needle:?} in {s}");
}

fn p_str(p: &Path) -> &str {
    p.to_str().expect("utf8 temp path")
}

const fn u8_ty() -> Ty {
    Ty::Int(IntTy { width: IntWidth::I8, signed: false })
}

fn prog(ver: u32, bits: u64, panic: PanicStrategy, ovf: bool, bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::Crate,
        bodies,
        entry_def_id: 0,
        pointer_width_bits: bits,
        overflow_checks: ovf,
        panic,
        has_local_panic_handler: false,
        mir_profile_version: ver,
    }
}

fn blk(statements: Vec<Statement>, terminator: Terminator) -> Block {
    Block { statements, terminator, cleanup: false }
}

fn body_safe(id: &str, arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: id.into() }
}

fn copy_op(local: u32) -> Operand {
    Operand::Copy { local, projection: Vec::new() }
}

fn assign(local: u32, value: Rvalue) -> Statement {
    Statement::Assign { local, projection: Vec::new(), value }
}

fn id_u8_body(id: &str) -> Body {
    let u = Rvalue::Use { operand: copy_op(1), with_retag: false };
    body_safe(id, 1, vec![u8_ty(), u8_ty()], vec![blk(vec![assign(0, u)], Terminator::Ret)])
}

fn ub_u8_body(id: &str, is_unsafe: bool) -> Body {
    let c1 = Operand::Constant { ty: u8_ty(), lit: ConstLit::Scalar { bits: 1 } };
    let add = Rvalue::Binary { op: BinOp::AddUnchecked, left: copy_op(1), right: c1 };
    let mut b =
        body_safe(id, 1, vec![u8_ty(), u8_ty()], vec![blk(vec![assign(0, add)], Terminator::Ret)]);
    b.is_unsafe = is_unsafe;
    b
}

// Profile v2 body asserting checked `u8::add(arg, 1)` does not overflow.
fn ovf_add_assert_body(id: &str) -> Body {
    let pair_ty = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    let pair_f = |idx: u32, ty: Ty| Operand::Copy {
        local: 2,
        projection: vec![ProjectionElem::Field { field_idx: idx, ty }],
    };
    let c1 = Operand::Constant { ty: u8_ty(), lit: ConstLit::Scalar { bits: 1 } };
    let add = Rvalue::Binary { op: BinOp::AddWithOverflow, left: copy_op(1), right: c1 };
    let f1 = Rvalue::Use { operand: pair_f(1, Ty::Bool), with_retag: false };
    let f0 = Rvalue::Use { operand: pair_f(0, u8_ty()), with_retag: false };
    body_safe(
        id,
        1,
        vec![u8_ty(), u8_ty(), pair_ty, Ty::Bool],
        vec![
            blk(
                vec![assign(2, add), assign(3, f1)],
                Terminator::Assert {
                    cond: copy_op(3),
                    expected: false,
                    msg: AssertKind::Overflow { op: BinOp::Add },
                    target: 1,
                    unwind: UnwindAction::Continue,
                },
            ),
            blk(vec![assign(0, f0)], Terminator::Ret),
        ],
    )
}

fn unsup_body(id: &str) -> Body {
    body_safe(id, 0, vec![Ty::Unit], vec![blk(vec![Statement::Unsupported], Terminator::Ret)])
}

fn loop_body(id: &str) -> Body {
    body_safe(id, 0, vec![Ty::Unit], vec![blk(Vec::new(), Terminator::Goto { block: 0 })])
}

fn slice_len_body(id: &str) -> Body {
    let usize_ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: false });
    let ref_slice = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(u8_ty()) }),
    };
    let call = Terminator::CoreCall {
        op: CoreCallOp::SliceLen,
        args: vec![copy_op(1)],
        dst: Place::local(0),
        target: Some(1),
        unwind: UnwindAction::Continue,
    };
    body_safe(
        id,
        1,
        vec![usize_ty, ref_slice],
        vec![blk(Vec::new(), call), blk(Vec::new(), Terminator::Ret)],
    )
}

#[test]
fn find_panic_exit_codes_precedence_and_json_text_outputs() {
    let tmp = TempDir::new("find_panic");

    // Exit 0: panic-free function in text and `--json`.
    let clean_f = tmp.write_json(
        "c.json",
        &prog(1, 64, PanicStrategy::Unwind, false, vec![id_u8_body("d::ok")]),
    );
    chk_out(&["--find-panic", p_str(&clean_f)], 0, "cases=");
    let j0 = chk_out(&["probe", p_str(&clean_f), "--find-panic", "--json"], 0, "");
    let r0: Vec<FindPanicReport> = serde_json::from_str(&j0).expect("clean FindPanicReport");
    assert!(r0.len() == 1 && r0[0].panic_counterexample.is_none());

    // Exit 4: minimized panic counterexample + Rust reproducer.
    let panic_f = tmp.write_json(
        "p.json",
        &prog(2, 64, PanicStrategy::Abort, true, vec![ovf_add_assert_body("d::inc")]),
    );
    let t4 = chk_out(&["--find-panic", p_str(&panic_f)], 4, "PANIC_COUNTEREXAMPLE (minimized)");
    assert!(t4.contains("#[test]"), "{t4}");
    let j4 = chk_out(&["probe", p_str(&panic_f), "--find-panic", "--json"], 4, "");
    let r4: Vec<FindPanicReport> = serde_json::from_str(&j4).expect("abort FindPanicReport");
    let pcex = r4[0].panic_counterexample.as_ref().expect("panic_counterexample");
    assert!(pcex.counterexample.args.len() == 1 && pcex.reproducer_rust.contains("#[test]"));

    // Exit 3: incomplete via unsupported stmt, out-of-fuel, bad version/bits.
    let unsup_f = tmp
        .write_json("u.json", &prog(1, 64, PanicStrategy::Unwind, false, vec![unsup_body("d::u")]));
    let loop_f = tmp
        .write_json("l.json", &prog(1, 64, PanicStrategy::Unwind, false, vec![loop_body("d::s")]));
    let v99_f = tmp.write_json(
        "v99.json",
        &prog(99, 64, PanicStrategy::Unwind, false, vec![id_u8_body("d::v")]),
    );
    let b32_f = tmp.write_json(
        "b32.json",
        &prog(1, 32, PanicStrategy::Unwind, false, vec![id_u8_body("d::b")]),
    );
    chk_out(&["--find-panic", p_str(&unsup_f)], 3, "unsupported=");
    chk_out(&["--find-panic", p_str(&loop_f), "--fuel", "2"], 3, "OUT_OF_FUEL");
    chk_err(&["--find-panic", p_str(&v99_f)], 3, "unsupported program:");
    chk_err(&["probe", p_str(&b32_f), "--find-panic"], 3, "unsupported program:");

    // Precedence: UB (2) beats Aborted (4) beats Incomplete (3).
    let prec_ub = tmp.write_json(
        "pu.json",
        &prog(
            2,
            64,
            PanicStrategy::Abort,
            true,
            vec![ub_u8_body("d::ub", false), ovf_add_assert_body("d::p"), unsup_body("d::u")],
        ),
    );
    let prec_ab = tmp.write_json(
        "pa.json",
        &prog(
            2,
            64,
            PanicStrategy::Abort,
            true,
            vec![ovf_add_assert_body("d::p"), unsup_body("d::u")],
        ),
    );
    chk_out(&["--find-panic", p_str(&prec_ub)], 2, "COUNTEREXAMPLE");
    chk_out(&["probe", p_str(&prec_ab), "--find-panic"], 4, "PANIC_COUNTEREXAMPLE");
}

#[test]
fn eval_exit_codes_query_trace_and_overflow_checks() {
    let tmp = TempDir::new("eval_flags");
    let v1_f = tmp.write_json(
        "v1.json",
        &Program {
            scope: Scope::SelectedUnit {
                roots: BTreeSet::from(["d::ok".into()]),
                instantiations: BTreeSet::new(),
            },
            bodies: vec![
                id_u8_body("d::ok"),
                ub_u8_body("d::ub", false),
                unsup_body("d::u"),
                loop_body("d::s"),
            ],
            entry_def_id: 0,
            pointer_width_bits: 64,
            overflow_checks: false,
            panic: PanicStrategy::Unwind,
            has_local_panic_handler: false,
            mir_profile_version: 1,
        },
    );

    let s_ok =
        chk_out(&["eval", p_str(&v1_f), "--strict-v1", "--arg", "7", "--trace"], 0, "RETURNED 7u8");
    assert!(s_ok.contains("step   0:"), "{s_ok}");
    chk_out(&["eval", p_str(&v1_f), "--body", "1", "--arg", "255"], 2, "[witness_class=");
    chk_out(&["eval", p_str(&v1_f), "--body", "2"], 3, "FAULT");
    chk_out(&["eval", p_str(&v1_f), "--body", "3", "--fuel", "3"], 3, "OUT OF FUEL");
    chk_err(
        &["eval", p_str(&v1_f), "--profile-v2", "--endian", "big", "--arg", "1"],
        3,
        "unsupported program:",
    );

    // `--overflow-checks` flips optional overflow `Assert` from exit 3 to 4.
    let ovf_f = tmp.write_json(
        "ovf.json",
        &prog(2, 64, PanicStrategy::Unwind, false, vec![ovf_add_assert_body("d::inc")]),
    );
    chk_out(
        &["eval", p_str(&ovf_f), "--arg", "255", "--panic", "abort"],
        3,
        "overflow_checks=true",
    );
    chk_out(
        &["eval", p_str(&ovf_f), "--arg", "255", "--panic", "abort", "--overflow-checks"],
        4,
        "ABORTED (panic abort)",
    );

    // `--query <query.json>` propagates `CallerMemory` slices to Profile v2.
    let slice_f = tmp.write_json(
        "sl.json",
        &prog(2, 64, PanicStrategy::Abort, false, vec![slice_len_body("d::sl")]),
    );
    let q = Query {
        args: vec![Val::SlicePtr {
            ptr: PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize },
            len: 5,
        }],
        caller_mem: CallerMemory {
            allocations: vec![Allocation {
                alloc_id: 2,
                align_log2: 0,
                mutability: Mutability::Shared,
                bytes: vec![AllocByte::Init { byte: 9, prov: None }; 5],
                live: true,
            }],
        },
    };
    let q_f = tmp.write_json("q.json", &q);
    chk_out(&["eval", p_str(&slice_f), "--query", p_str(&q_f)], 0, "RETURNED 5usize");
}

#[test]
fn probe_unsafe_skip_include_unsafe_and_cli_validation_errors() {
    let tmp = TempDir::new("unsafe_and_cli");
    let unsafe_f = tmp.write_json(
        "uns.json",
        &prog(1, 64, PanicStrategy::Unwind, false, vec![ub_u8_body("d::raw", true)]),
    );
    chk_out(&["probe", p_str(&unsafe_f)], 0, "skipped_unsafe=true");
    let sj = chk_out(&["probe", p_str(&unsafe_f), "--json"], 0, "");
    let reps: Vec<ProbeReport> = serde_json::from_str(&sj).expect("ProbeReport");
    assert!(reps[0].skipped_unsafe);
    chk_out(
        &["probe", p_str(&unsafe_f), "--include-unsafe", "--cases", "32", "--seed", "7"],
        2,
        "COUNTEREXAMPLE",
    );

    for h in [&[][..], &["-h"], &["--help"], &["help"]] {
        chk_out(h, 0, "Usage:");
    }

    let f = p_str(&unsafe_f);
    for (cmdline, needle) in [
        ("probe F --all --body 0", "cannot combine --all with --body"),
        ("eval F --strict-v1 --profile-v2", "cannot combine --strict-v1 with --profile-v2"),
        ("probe F --strict-v1 --profile-v2", "cannot combine --strict-v1 with --profile-v2"),
        ("eval F --query q.json --arg 1", "cannot combine --query with --arg"),
        ("probe F --cases bad", "invalid --cases"),
        ("probe F --fuel bad", "invalid --fuel"),
        ("probe F --seed bad", "invalid --seed"),
        ("eval F --endian pdp", "expected 'big' or 'little' for --endian"),
        ("eval F --panic trap", "expected 'abort' or 'unwind' for --panic"),
        ("bogus", "unknown subcommand 'bogus'"),
        ("eval", "missing <capture.json> argument"),
        ("eval F --body", "missing value after '--body'"),
        ("eval F extra", "unexpected positional argument 'extra'"),
        ("list F --bad", "unexpected flag '--bad'"),
    ] {
        let args: Vec<&str> =
            cmdline.split_whitespace().map(|s| if s == "F" { f } else { s }).collect();
        chk_err(&args, 1, needle);
    }
}
