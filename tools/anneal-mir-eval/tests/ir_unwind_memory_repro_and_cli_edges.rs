// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Edge tests for `UnwindAction` / `CaptureInput` parsing, zero-sized read
//! provenance diagnostics, `panic_repro` abort-site classification, and
//! `anneal-mir-eval` CLI formatting, argument prefixes, and `--find-panic`.

use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_mir_eval::{
    CallerMemory, TraceLocation, UbClass,
    ir::{
        AssertKind, BinOp, Block, Body, CaptureInput, ConstLit, IntTy, IntWidth, Operand,
        PanicStrategy, Program, Rvalue, Scope, Statement, Terminator, Ty, UnwindAction,
    },
    memory::{MemPlace, MemoryState, TargetEndian},
    panic_repro::format_rust_panic_reproducer,
};

static NONCE: AtomicU64 = AtomicU64::new(0);

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const U16_TY: Ty = Ty::Int(IntTy { width: IntWidth::I16, signed: false });
const U32_TY: Ty = Ty::Int(IntTy { width: IntWidth::I32, signed: false });
const U128_TY: Ty = Ty::Int(IntTy { width: IntWidth::I128, signed: false });
const I128_TY: Ty = Ty::Int(IntTy { width: IntWidth::I128, signed: true });
const ISIZE_TY: Ty = Ty::Int(IntTy { width: IntWidth::Isize, signed: true });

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
            let dir = env::temp_dir().join(format!("mir-eval-ir-edge-{tag}-{pid}-{ns}-{seq}"));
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

fn id_body(identity: &str, ty: Ty) -> Body {
    Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![ty.clone(), ty],
        blocks: vec![Block {
            statements: vec![Statement::Assign {
                local: 0,
                projection: Vec::new(),
                value: Rvalue::Use {
                    operand: Operand::Copy { local: 1, projection: Vec::new() },
                    with_retag: false,
                },
            }],
            terminator: Terminator::Ret,
            cleanup: false,
        }],
        identity: identity.to_owned(),
    }
}

fn v2_prog(bodies: Vec<Body>) -> Program {
    Program {
        scope: Scope::SelectedUnit { roots: BTreeSet::new(), instantiations: BTreeSet::new() },
        bodies,
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 2,
    }
}

fn run_cli(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_anneal-mir-eval"))
        .args(args)
        .output()
        .expect("spawn anneal-mir-eval");
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

#[test]
fn ir_unwind_action_capture_input_and_zst_read_bytes_edges() {
    // Reject duplicate `reason` key in tagged `UnwindAction` JSON.
    let ok = serde_json::from_str::<UnwindAction>(r#"{"kind":"terminate","reason":"abi"}"#)
        .expect("valid terminate unwind action");
    assert_eq!(ok, UnwindAction::Terminate);
    let dup_err = serde_json::from_str::<UnwindAction>(
        r#"{"kind":"terminate","reason":"abi","reason":"in_cleanup"}"#,
    )
    .expect_err("duplicate reason key must fail");
    assert!(dup_err.to_string().contains("duplicate field"), "got: {dup_err}");

    // Standalone MIR program JSON must require both `pointer_width_bits` and
    // `mir_profile_version` even though `Program` defines serde defaults.
    let both_ok = CaptureInput::from_json_str(
        r#"{"scope":{"kind":"crate"},"bodies":[],"pointer_width_bits":64,"mir_profile_version":2}"#,
    );
    assert!(both_ok.is_ok(), "unexpected error: {both_ok:?}");

    let no_prof = CaptureInput::from_json_str(
        r#"{"scope":{"kind":"crate"},"bodies":[],"pointer_width_bits":64}"#,
    )
    .expect_err("missing mir_profile_version must fail");
    assert!(no_prof.contains("mir_profile_version"), "got: {no_prof}");

    let no_ptr_bits = CaptureInput::from_json_str(
        r#"{"scope":{"kind":"crate"},"bodies":[],"mir_profile_version":2}"#,
    )
    .expect_err("missing pointer_width_bits must fail");
    assert!(no_ptr_bits.contains("pointer_width_bits"), "got: {no_ptr_bits}");

    // Zero-sized read from an unknown allocation gets dedicated ZST UB class.
    let zst_err = MemoryState::empty()
        .read_bytes(MemPlace { alloc_id: 99, offset: 0 }, 0, 0)
        .expect_err("unknown alloc ZST read must fail");
    assert_eq!(zst_err.ub_class, Some(UbClass::ZstProvenanceDeadOrOob));

    let nonzero_err = MemoryState::empty()
        .read_bytes(MemPlace { alloc_id: 99, offset: 0 }, 4, 0)
        .expect_err("unknown alloc non-zero read must fail");
    assert_eq!(nonzero_err.ub_class, Some(UbClass::DanglingOrUnknownAllocAccess));
}

#[test]
fn panic_reproducer_terminator_gate_and_overflow_expected_messages() {
    let prog_with_msg = |msg: AssertKind| -> Program {
        let cond = Operand::Constant { ty: Ty::Bool, lit: ConstLit::Scalar { bits: 0 } };
        let body = Body {
            arg_count: 1,
            is_unsafe: false,
            local_tys: vec![Ty::Unit, U32_TY],
            blocks: vec![
                Block {
                    statements: Vec::new(),
                    terminator: Terminator::Assert {
                        cond,
                        expected: true,
                        msg,
                        target: 1,
                        unwind: UnwindAction::Continue,
                    },
                    cleanup: false,
                },
                Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false },
            ],
            identity: "rust-path-v1::demo::check".into(),
        };
        v2_prog(vec![body])
    };
    let loc_for = |is_terminator: bool| TraceLocation {
        step: 0,
        def_id: 0,
        is_sysroot: false,
        body_identity: None,
        block_idx: 0,
        stmt_idx: 0,
        is_terminator,
        kind: None,
    };

    let args =
        [anneal_mir_eval::Val::Scalar(anneal_mir_eval::ScalarVal::new(IntWidth::I32, false, 1))];
    let non_term = format_rust_panic_reproducer(
        &prog_with_msg(AssertKind::Overflow { op: BinOp::Div }),
        0,
        &args,
        &CallerMemory::default(),
        Some(&loc_for(false)),
        TargetEndian::Little,
    );
    assert!(non_term.contains("#[should_panic]\n"), "got:\n{non_term}");
    assert!(!non_term.contains("#[should_panic(expected"), "got:\n{non_term}");

    for (op, expected) in [
        (BinOp::Div, "attempt to divide with overflow"),
        (BinOp::Rem, "attempt to calculate the remainder with overflow"),
        (BinOp::Shr, "attempt to shift right with overflow"),
    ] {
        let repro = format_rust_panic_reproducer(
            &prog_with_msg(AssertKind::Overflow { op }),
            0,
            &args,
            &CallerMemory::default(),
            Some(&loc_for(true)),
            TargetEndian::Little,
        );
        let needle = format!("#[should_panic(expected = \"{expected}\")]");
        assert!(repro.contains(&needle), "missing {needle} in:\n{repro}");
    }
}

#[test]
fn cli_list_eval_typed_prefixes_option_val_and_ambiguous_body_edges() {
    let dir = ScopedDir::new("cli");
    let prog_path = dir.path().join("prog.json");
    let prog = v2_prog(vec![
        id_body("demo::unsup_fn", Ty::Unsupported),
        id_body("demo::id_u128", U128_TY),
        id_body("demo::id_u16", U16_TY),
        id_body("demo::id_i128", I128_TY),
        id_body("demo::id_isize", ISIZE_TY),
        Body {
            arg_count: 0,
            is_unsafe: false,
            local_tys: vec![Ty::Option { elem: Box::new(U8_TY) }],
            blocks: vec![Block {
                statements: vec![Statement::Assign {
                    local: 0,
                    projection: Vec::new(),
                    value: Rvalue::AggregateOption {
                        variant_idx: 1,
                        inner_ty: U8_TY,
                        payload: Some(Box::new(Operand::Constant {
                            ty: U8_TY,
                            lit: ConstLit::Scalar { bits: 7 },
                        })),
                    },
                }],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
            identity: "demo::ret_some_u8".into(),
        },
    ]);
    fs::write(&prog_path, serde_json::to_string(&prog).expect("ser prog")).expect("write prog");
    let p = prog_path.to_str().expect("utf8 path");

    // `list` renders `Ty::Unsupported` as `<unsupported>`.
    let (c_list, out_list, err_list) = run_cli(&["list", p]);
    assert_eq!(c_list, Some(0), "stderr={err_list}");
    assert!(out_list.contains("demo::unsup_fn(<unsupported>) -> <unsupported>"), "{out_list}");

    // Duplicate `rust-path-v1::foo` suffix selector must fail as ambiguous.
    let ambig_path = dir.path().join("ambig.json");
    let ambig =
        v2_prog(vec![id_body("rust-path-v1::foo", U16_TY), id_body("rust-path-v1::foo", U16_TY)]);
    fs::write(&ambig_path, serde_json::to_string(&ambig).expect("ser ambig")).expect("write ambig");
    let a = ambig_path.to_str().expect("utf8 ambig path");
    let (c_amb, out_amb, err_amb) = run_cli(&["eval", a, "--body", "foo", "--arg", "u16:1"]);
    assert_eq!(c_amb, Some(1), "stdout={out_amb}");
    assert!(err_amb.contains("ambiguous body selector 'foo'"), "stderr={err_amb}");

    // Typed prefixes (`u128:`, `u16:`, `i128:`, `isize:`) and `Some(inner)`.
    for (body, arg, expected) in [
        (
            "demo::id_u128",
            "u128:340282366920938463463374607431768211455",
            "RETURNED 340282366920938463463374607431768211455u128",
        ),
        ("demo::id_u16", "u16:65535", "RETURNED 65535u16"),
        ("demo::id_i128", "i128:-1", "RETURNED -1i128"),
        ("demo::id_isize", "isize:-42", "RETURNED -42isize"),
    ] {
        let (code, stdout, stderr) = run_cli(&["eval", p, "--body", body, "--arg", arg]);
        assert_eq!(code, Some(0), "{body} stdout={stdout} stderr={stderr}");
        assert!(stdout.contains(expected), "{body} stdout={stdout}");
    }

    let (c_some, out_some, err_some) = run_cli(&["eval", p, "--body", "demo::ret_some_u8"]);
    assert_eq!(c_some, Some(0), "stderr={err_some}");
    assert!(out_some.contains("RETURNED Some(7u8)"), "stdout={out_some}");

    let (c_extra, out_extra, err_extra) = run_cli(&["eval", p, "extra_pos"]);
    assert_eq!(c_extra, Some(1), "stdout={out_extra}");
    assert!(err_extra.contains("unexpected positional argument 'extra_pos'"), "stderr={err_extra}");
}

#[test]
fn cli_probe_invalid_cases_extra_pos_and_find_panic_unsupported_exit_3() {
    let dir = ScopedDir::new("probe");
    let prog_path = dir.path().join("arr_param.json");
    let arr_ty = Ty::Array { elem: Box::new(U8_TY), len: 2 };
    let prog = v2_prog(vec![Body {
        arg_count: 1,
        is_unsafe: false,
        local_tys: vec![Ty::Unit, arr_ty],
        blocks: vec![Block { statements: Vec::new(), terminator: Terminator::Ret, cleanup: false }],
        identity: "rust-path-v1::demo::arr_param".into(),
    }]);
    fs::write(&prog_path, serde_json::to_string(&prog).expect("ser prog")).expect("write prog");
    let p = prog_path.to_str().expect("utf8 path");

    let (c_bad, out_bad, err_bad) = run_cli(&["probe", p, "--cases", "bogus"]);
    assert_eq!(c_bad, Some(1), "stdout={out_bad}");
    assert!(err_bad.contains("invalid --cases 'bogus'"), "stderr={err_bad}");

    let (c_pos, out_pos, err_pos) = run_cli(&["probe", p, "extra_pos"]);
    assert_eq!(c_pos, Some(1), "stdout={out_pos}");
    assert!(err_pos.contains("unexpected positional argument 'extra_pos'"), "stderr={err_pos}");

    // `--find-panic` must exit 3 (incomplete) when `validate_body_entry`
    // rejects an unsupported local/parameter type (`Ty::Array`), reporting
    // `unsupported=1` (with `unsupported_param_shape=false`).
    let (c_fp, out_fp, err_fp) = run_cli(&["--find-panic", p, "--profile-v2", "--cases", "4"]);
    assert_eq!(c_fp, Some(3), "stdout={out_fp} stderr={err_fp}");
    assert!(out_fp.contains("unsupported=1"), "stdout={out_fp}");
    assert!(out_fp.contains("unsupported_param_shape=false"), "stdout={out_fp}");
}
