// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `anneal-mir-eval` CLI parsing/formatting, Rust
//! panic reproducer rendering, `probe_body` aborted/out-of-fuel/unsupported
//! tracking, and Profile v2 caller-memory validation and allocation-id
//! tracking.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_mir_eval::{
    counterexample::{ProbeConfig, TraceLocation, probe_body},
    eval::{EvalConfig, Query},
    ir::{
        AssertKind, Block, Body, ConstLit, IntTy, IntWidth, Mutability, Operand, PanicStrategy,
        Program, Rvalue, Scope, Statement, Terminator, Ty, UnwindAction,
    },
    memory::{Allocation, CallerMemory, MemoryState, TargetEndian, valid_caller_memory},
    panic_repro::format_rust_panic_reproducer,
    value::{AllocByte, PtrVal, Val},
};

static NONCE: AtomicU64 = AtomicU64::new(0);

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Self {
        let mut b = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            b.mode(0o700);
        }
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = NONCE.fetch_add(1, Ordering::Relaxed);
            let dir = env::temp_dir().join(format!("mir-eval-edge-{tag}-{pid}-{ns}-{seq}"));
            if b.create(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create exclusive temp directory for {tag}");
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-mir-eval")
}

fn run_cli(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(bin_path()).args(args).output().expect("spawn anneal-mir-eval");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

fn mk_body(id: &str, arg_count: usize, local_tys: Vec<Ty>, blocks: Vec<Block>) -> Body {
    Body { arg_count, is_unsafe: false, local_tys, blocks, identity: id.to_owned() }
}

fn id_body(id: &str, ty: Ty) -> Body {
    let stmt = Statement::Assign {
        local: 0,
        projection: Vec::new(),
        value: Rvalue::Use {
            operand: Operand::Copy { local: 1, projection: Vec::new() },
            with_retag: false,
        },
    };
    let blk = Block { statements: vec![stmt], terminator: Terminator::Ret, cleanup: false };
    mk_body(id, 1, vec![ty.clone(), ty], vec![blk])
}

fn unit_sink_body(id: &str, param_ty: Ty) -> Body {
    let blk = Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false };
    mk_body(id, 1, vec![Ty::Unit, param_ty], vec![blk])
}

fn fail_assert_blk(msg: AssertKind, unwind: UnwindAction) -> Block {
    Block {
        statements: Vec::new(),
        terminator: Terminator::Assert {
            cond: Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } },
            expected: true,
            msg,
            target: 0,
            unwind,
        },
        cleanup: false,
    }
}

fn mk_prog(mir_profile_version: u32, bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::SelectedUnit { roots: BTreeSet::new(), instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version,
    }
}

#[test]
fn memory_caller_validation_and_entry_alloc_id_edges() {
    let mk_alloc = |alloc_id: u64, align_log2: u32| Allocation {
        alloc_id,
        align_log2,
        mutability: Mutability::Shared,
        bytes: Vec::new(),
        live: true,
    };
    assert!(valid_caller_memory(&CallerMemory::default()));
    assert!(!valid_caller_memory(&CallerMemory { allocations: vec![mk_alloc(0, 0)] }));
    assert!(!valid_caller_memory(&CallerMemory { allocations: vec![mk_alloc(u64::MAX, 0)] }));
    assert!(!valid_caller_memory(&CallerMemory {
        allocations: vec![mk_alloc(1, 0), mk_alloc(1, 0)],
    }));
    assert!(valid_caller_memory(&CallerMemory { allocations: vec![mk_alloc(1, 29)] }));
    assert!(!valid_caller_memory(&CallerMemory { allocations: vec![mk_alloc(1, 30)] }));

    // `Option::None` raw-pointer arg must not inflate `next_alloc_id`.
    let ptr_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let opt_ptr_u8 = Ty::Option { elem: Box::new(ptr_u8.clone()) };
    let mem = MemoryState::entry_memory_for_args_v2(
        &CallerMemory::default(),
        &[ptr_u8, opt_ptr_u8],
        &[
            Val::Ptr(PtrVal { alloc_id: Some(2), offset_bytes: 0, width: IntWidth::Isize }),
            Val::OptionVal(None),
        ],
    )
    .expect("entry_memory_for_args_v2");
    assert_eq!(mem.next_alloc_id, 3);
}

#[test]
fn probe_body_out_of_fuel_aborted_and_cli_probe_text_edges() {
    let loop_blk =
        Block { statements: Vec::new(), terminator: Terminator::Goto { block: 0 }, cleanup: false };
    let aborted_body = mk_body(
        "demo::aborts",
        0,
        vec![Ty::Unit],
        vec![fail_assert_blk(AssertKind::BoundsCheck, UnwindAction::Continue)],
    );
    let loop_body = mk_body("demo::loops", 0, vec![Ty::Unit], vec![loop_blk]);
    let unsupported_body = mk_body(
        "demo::unsupported",
        0,
        vec![Ty::Unit],
        vec![fail_assert_blk(AssertKind::OverflowNeg, UnwindAction::Continue)],
    );
    let mut prog = mk_prog(2, vec![aborted_body, loop_body, unsupported_body]);
    prog.panic = PanicStrategy::Abort;
    prog.has_local_panic_handler = false;

    let pcfg = ProbeConfig { max_cases: 4, fuel: 2, seed: 1 };
    let ecfg = EvalConfig::profile_v2(TargetEndian::Little);
    let r_abort = probe_body(&prog, 0, &pcfg, &ecfg);
    assert_eq!(r_abort.aborted_count, 1, "{r_abort:?}");
    assert!(r_abort.first_aborted.is_some());
    let r_fuel = probe_body(&prog, 1, &pcfg, &ecfg);
    assert_eq!(r_fuel.out_of_fuel_count, 1, "{r_fuel:?}");
    assert!(r_fuel.first_out_of_fuel.is_some());
    let r_unsup = probe_body(&prog, 2, &pcfg, &ecfg);
    assert_eq!(r_unsup.unsupported_count, 1, "{r_unsup:?}");
    assert!(r_unsup.first_unsupported.is_some());

    let dir = ScopedDir::new("probe-text");
    let prog_path = dir.path().join("prog.json");
    fs::write(&prog_path, serde_json::to_string(&prog).expect("ser prog")).expect("write prog");
    let p = prog_path.to_str().expect("utf8 prog");
    let (code, stdout, stderr) = run_cli(&["probe", "--fuel", "2", p]);
    assert_eq!(code, Some(3), "stderr={stderr}\nstdout={stdout}");
    assert!(stdout.contains("ABORTED args=()"), "stdout={stdout}");
    assert!(stdout.contains("OUT_OF_FUEL args=()"), "stdout={stdout}");
    assert!(
        stdout.contains("UNSUPPORTED args=() @ bb0:term -> optional overflow Assert"),
        "stdout={stdout}"
    );
}

#[test]
fn cli_arg_parsing_ty_display_and_query_ptr_slice_edges() {
    let dir = ScopedDir::new("cli-edges");
    let prog_path = dir.path().join("prog.json");
    let q_ptr_path = dir.path().join("q_ptr.json");
    let q_slice_path = dir.path().join("q_slice.json");

    let ptr_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8_TY) };
    let slice_ptr_u8 = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }),
    };
    let ovf_u8 = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });

    let prog = mk_prog(
        2,
        vec![
            id_body("demo::id_char", Ty::Char),
            id_body("demo::id_ord", Ty::Ordering),
            unit_sink_body("demo::take_ptr", ptr_u8.clone()),
            unit_sink_body("demo::take_never", Ty::Never),
            unit_sink_body("demo::take_ovf", ovf_u8),
            id_body("demo::id_ptr", ptr_u8),
            id_body("demo::id_slice", slice_ptr_u8),
        ],
    );
    fs::write(&prog_path, serde_json::to_string(&prog).expect("ser prog")).expect("write prog");
    let p = prog_path.to_str().expect("utf8 prog");

    let (c, out, err) = run_cli(&["eval", "--body", "demo::id_char", "--arg", "U+0041", p]);
    assert_eq!(c, Some(0), "stderr={err}");
    assert!(out.contains("RETURNED 'A'"), "stdout={out}");

    let (c, _, err) = run_cli(&["eval", "--body", "demo::id_char", "--arg", "0xD800", p]);
    assert_eq!(c, Some(1), "stderr={err}");
    assert!(err.contains("not a Unicode scalar value"), "stderr={err}");

    for arg in ["Greater", "1"] {
        let (c, out, err) = run_cli(&["eval", "--body", "demo::id_ord", "--arg", arg, p]);
        assert_eq!(c, Some(0), "arg={arg} stderr={err}");
        assert!(out.contains("RETURNED Ordering::Greater"), "arg={arg} stdout={out}");
    }

    for (body_name, ty_disp) in [
        ("demo::take_ptr", "*const u8"),
        ("demo::take_never", "!"),
        ("demo::take_ovf", "(u8, bool)"),
    ] {
        let (c, _, err) = run_cli(&["eval", "--body", body_name, "--arg", "0", p]);
        assert_eq!(c, Some(1), "body={body_name} stderr={err}");
        let expected = format!("CLI --arg parsing unsupported for parameter type {ty_disp}");
        assert!(err.contains(&expected), "body={body_name} stderr={err}");
    }

    // Provenance-free `Ptr` and `SlicePtr` formatting via `--query`.
    let run_q = |q_file: &Path, body: &str, arg: Val| -> String {
        let q = Query { args: vec![arg], caller_mem: CallerMemory::default() };
        fs::write(q_file, serde_json::to_string(&q).expect("ser q")).expect("write q");
        let qp = q_file.to_str().expect("utf8 q");
        let (c, out, err) = run_cli(&["eval", "--body", body, "--query", qp, p]);
        assert_eq!(c, Some(0), "body={body} stderr={err}");
        out
    };
    let out_p = run_q(
        &q_ptr_path,
        "demo::id_ptr",
        Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0x10, width: IntWidth::Isize }),
    );
    assert!(out_p.contains("RETURNED ptr(addr=0x10)"), "stdout={out_p}");
    let out_s = run_q(
        &q_slice_path,
        "demo::id_slice",
        Val::SlicePtr {
            ptr: PtrVal { alloc_id: None, offset_bytes: 0x20, width: IntWidth::Isize },
            len: 3,
        },
    );
    assert!(out_s.contains("RETURNED slice(addr=0x20, len=3)"), "stdout={out_s}");
}

#[test]
fn panic_repro_option_mut_ptr_slice_and_bytes_edges() {
    let opt_bool = Ty::Option { elem: Box::new(Ty::Bool) };
    let mut_ptr_u8 = Ty::RawPtr { mutability: Mutability::Mut, pointee: Box::new(U8_TY) };
    let slice_ptr_u32 = Ty::RawPtr {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(U32_TY) }),
    };
    let ref_u32 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U32_TY) };

    let abort_body = mk_body(
        "demo::opt_mut_ptr",
        2,
        vec![Ty::Unit, opt_bool, mut_ptr_u8],
        vec![fail_assert_blk(AssertKind::OverflowNeg, UnwindAction::Terminate)],
    );
    let slice_body = unit_sink_body("demo::slice_arg", slice_ptr_u32);
    let ref_body = unit_sink_body("demo::ref_arg", ref_u32);
    let bytes_body = unit_sink_body("demo::bytes_arg", U8_TY);

    let mut prog = mk_prog(2, vec![abort_body, slice_body, ref_body, bytes_body]);
    prog.overflow_checks = true;
    let loc = TraceLocation {
        step: 0,
        def_id: 0,
        is_sysroot: false,
        body_identity: None,
        block_idx: 0,
        stmt_idx: 0,
        is_terminator: true,
        kind: None,
    };
    let mem = CallerMemory::default();
    let en = TargetEndian::Little;

    let repro_ok = format_rust_panic_reproducer(
        &prog,
        0,
        &[
            Val::OptionVal(Some(Box::new(Val::Bool(true)))),
            Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0x10, width: IntWidth::Isize }),
        ],
        &mem,
        Some(&loc),
        en,
    );
    assert!(
        repro_ok.contains("#[should_panic(expected = \"attempt to negate with overflow\")]"),
        "{repro_ok}"
    );
    assert!(repro_ok.contains("-Coverflow-checks=yes"), "{repro_ok}");
    assert!(repro_ok.contains("Some(true)"), "{repro_ok}");
    assert!(repro_ok.contains("core::ptr::without_provenance_mut(0x10)"), "{repro_ok}");

    let repro_slice = format_rust_panic_reproducer(
        &prog,
        1,
        &[Val::SlicePtr {
            ptr: PtrVal { alloc_id: None, offset_bytes: 0x20, width: IntWidth::Isize },
            len: 3,
        }],
        &mem,
        None,
        en,
    );
    assert!(repro_slice.contains("#[ignore = \"unrenderable argument\"]"), "{repro_slice}");
    assert!(repro_slice.contains("/* unrenderable slice(len=3) */"), "{repro_slice}");

    let repro_ref = format_rust_panic_reproducer(
        &prog,
        2,
        &[Val::Ptr(PtrVal { alloc_id: None, offset_bytes: 0x10, width: IntWidth::Isize })],
        &mem,
        None,
        en,
    );
    assert!(repro_ref.contains("#[ignore = \"unrenderable argument\"]"), "{repro_ref}");
    assert!(repro_ref.contains("/* unrenderable ptr(addr=0x10) */"), "{repro_ref}");

    let repro_bytes = format_rust_panic_reproducer(
        &prog,
        3,
        &[Val::Bytes(vec![AllocByte::Uninit; 2])],
        &mem,
        None,
        en,
    );
    assert!(repro_bytes.contains("#[ignore = \"unrenderable argument\"]"), "{repro_bytes}");
    assert!(repro_bytes.contains("/* unrenderable [2 bytes] */"), "{repro_bytes}");
}
