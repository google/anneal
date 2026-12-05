// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-mir-eval` ZST/alignment UB
//! classifications, Profile v2 storage-dead local UB classes, and CLI
//! `list`, `eval`, `--arg`, and `--help` edges.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_mir_eval::{
    eval::{EvalConfig, Outcome, eval_body_with_caller_mem},
    ir::{
        Block, Body, IntTy, IntWidth, Mutability, Operand, PanicStrategy, Place, Program,
        ProjectionElem, Rvalue, Scope, Statement, Terminator, Ty,
    },
    memory::{
        CallerMemory, LayoutData, MemPlace, MemoryState, TargetEndian, ptr_add_in_mem,
        refs_stay_in_caller_mem,
    },
    value::{FaultKind, PtrVal, UbClass, Val},
};

static NONCE: AtomicU64 = AtomicU64::new(0);

const U8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });
const I8_TY: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: true });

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
            let dir = env::temp_dir().join(format!("mir-eval-zst-{tag}-{pid}-{ns}-{seq}"));
            if b.create(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create scoped temp dir for {tag}");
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

#[test]
fn memory_zst_ub_classes_and_ptr_add_edges() {
    // Non-empty `&[()]` escaping callee stack classifies `ZstStackRefEscape`.
    let zst_slice_ref = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(Ty::Unit) }),
    };
    let zst_slice_val = Val::SlicePtr {
        ptr: PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize },
        len: 1,
    };
    assert_eq!(
        refs_stay_in_caller_mem(&CallerMemory::default(), &zst_slice_ref, &zst_slice_val),
        Err(UbClass::ZstStackRefEscape)
    );

    // ZST read/write above alloc alignment gives `SymbolicAllocAlignment`.
    let mut mem = MemoryState::entry_memory();
    let p = mem.allocate_stack(LayoutData { size: 4, align_log2: 0 });
    let read_err = mem.read_bytes(p, 0, 3).unwrap_err();
    assert_eq!(read_err.kind, FaultKind::Undefined);
    assert_eq!(read_err.ub_class, Some(UbClass::SymbolicAllocAlignment));

    let write_err = mem.write_bytes(p, 3, &[]).unwrap_err();
    assert_eq!(write_err.kind, FaultKind::Undefined);
    assert_eq!(write_err.ub_class, Some(UbClass::SymbolicAllocAlignment));

    // Zero-sized write to unknown alloc classifies `ZstProvenanceDeadOrOob`.
    let unknown = MemPlace { alloc_id: 999, offset: 0 };
    let unknown_zst_err = mem.write_bytes(unknown, 0, &[]).unwrap_err();
    assert_eq!(unknown_zst_err.kind, FaultKind::Undefined);
    assert_eq!(unknown_zst_err.ub_class, Some(UbClass::ZstProvenanceDeadOrOob));

    // Zero-count `ptr_add_in_mem` on unknown alloc is `ZeroOffsetDeadOrOobPtr`.
    let unknown_ptr = PtrVal { alloc_id: Some(999), offset_bytes: 0, width: IntWidth::Isize };
    let ptr_err = ptr_add_in_mem(&mem, 1, unknown_ptr, 0).unwrap_err();
    assert_eq!(ptr_err.kind, FaultKind::Undefined);
    assert_eq!(ptr_err.ub_class, Some(UbClass::ZeroOffsetDeadOrOobPtr));
}

#[test]
fn eval_v2_storage_dead_slice_ref_deref_ub_class() {
    let slice_ref_ty = Ty::Ref {
        mutability: Mutability::Shared,
        pointee: Box::new(Ty::Slice { elem: Box::new(U8_TY) }),
    };
    let v2_cfg = EvalConfig::profile_v2(TargetEndian::Little);

    // Dereferencing a storage-dead slice ref local gives `DeadLocalAccess`.
    let storage_dead_prog = Program {
        scope: Scope::Crate,
        bodies: vec![Body {
            arg_count: 0,
            is_unsafe: false,
            identity: "rust-path-v1::demo::storage_dead_ref_deref".to_owned(),
            local_tys: vec![U8_TY, slice_ref_ty],
            blocks: vec![Block {
                statements: vec![
                    Statement::StorageDead { local: 1 },
                    Statement::Assign {
                        local: 0,
                        projection: Vec::new(),
                        value: Rvalue::Use {
                            operand: Operand::CopyPlace {
                                place: Place {
                                    local: 1,
                                    projection: vec![
                                        ProjectionElem::Deref,
                                        ProjectionElem::ConstantIndex {
                                            offset: 0,
                                            min_length: 1,
                                            from_end: false,
                                        },
                                    ],
                                },
                            },
                            with_retag: false,
                        },
                    },
                ],
                terminator: Terminator::Ret,
                cleanup: false,
            }],
        }],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Abort,
        has_local_panic_handler: false,
        mir_profile_version: 2,
    };
    let trace_dead =
        eval_body_with_caller_mem(&storage_dead_prog, 0, &[], CallerMemory::default(), 64, &v2_cfg);
    match &trace_dead.outcome {
        Outcome::Fault(f) => {
            assert_eq!(f.kind, FaultKind::Undefined, "{f:?}");
            assert_eq!(f.ub_class, Some(UbClass::DeadLocalAccess));
        }
        other => panic!("expected DeadLocalAccess fault, got {other:?}"),
    }
}

#[test]
fn cli_list_header_flags_and_ref_formatting_edges() {
    let dir = ScopedDir::new("list-edges");
    let make_prog = |overflow_checks: bool| Program {
        scope: Scope::Crate,
        bodies: vec![
            Body {
                arg_count: 2,
                is_unsafe: false,
                identity: "rust-path-v1::demo::safe_refs".to_owned(),
                local_tys: vec![
                    Ty::Unit,
                    Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8_TY) },
                    Ty::Ref { mutability: Mutability::Mut, pointee: Box::new(U8_TY) },
                ],
                blocks: vec![Block {
                    statements: Vec::new(),
                    terminator: Terminator::Ret,
                    cleanup: false,
                }],
            },
            Body {
                arg_count: 0,
                is_unsafe: true,
                identity: "rust-path-v1::demo::unsafe_unit".to_owned(),
                local_tys: vec![Ty::Unit],
                blocks: vec![Block {
                    statements: Vec::new(),
                    terminator: Terminator::Ret,
                    cleanup: false,
                }],
            },
        ],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 2,
    };
    let cap_true = dir.path().join("cap_true.json");
    let cap_false = dir.path().join("cap_false.json");
    fs::write(&cap_true, serde_json::to_string(&make_prog(true)).unwrap()).unwrap();
    fs::write(&cap_false, serde_json::to_string(&make_prog(false)).unwrap()).unwrap();

    // Unknown flags in `list` must fail with `unexpected flag`, not file I/O.
    let bad_flag = Command::new(bin_path()).args(["list", "--bogus-flag"]).output().unwrap();
    assert!(!bad_flag.status.success());
    let bad_stderr = String::from_utf8_lossy(&bad_flag.stderr);
    assert!(bad_stderr.contains("unexpected flag '--bogus-flag'"), "{bad_stderr}");

    let out_true =
        Command::new(bin_path()).args(["list", cap_true.to_str().unwrap()]).output().unwrap();
    assert!(out_true.status.success());
    let stdout_true = String::from_utf8_lossy(&out_true.stdout);
    assert!(stdout_true.contains("overflow_checks=true"), "{stdout_true}");
    assert!(
        stdout_true.contains("demo::safe_refs(&u8, &mut u8) -> () [unsafe=false,"),
        "{stdout_true}"
    );
    assert!(stdout_true.contains("demo::unsafe_unit() -> () [unsafe=true,"), "{stdout_true}");

    let out_false =
        Command::new(bin_path()).args(["list", cap_false.to_str().unwrap()]).output().unwrap();
    assert!(out_false.status.success());
    let stdout_false = String::from_utf8_lossy(&out_false.stdout);
    assert!(stdout_false.contains("overflow_checks=false"), "{stdout_false}");
}

#[test]
fn cli_eval_arg_parsing_conflicts_and_help_edges() {
    // No args and `--help` / `-h` / `help` print `Usage:` and exit 0.
    for args in [&[][..], &["-h"], &["--help"], &["help"]] {
        let out = Command::new(bin_path()).args(args).output().unwrap();
        assert!(out.status.success(), "args={args:?}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("Usage:"), "{stdout}");
    }

    let dir = ScopedDir::new("eval-cli");
    let id_body = |name: &str, ty: Ty| Body {
        arg_count: 1,
        is_unsafe: false,
        identity: format!("rust-path-v1::demo::{name}"),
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
    };
    let prog = Program {
        scope: Scope::Crate,
        bodies: vec![
            id_body("id_i8", I8_TY),
            id_body("id_bool", Ty::Bool),
            id_body("id_ord", Ty::Ordering),
        ],
        entry_def_id: 0,
        pointer_width_bits: 64,
        overflow_checks: false,
        panic: PanicStrategy::Unwind,
        has_local_panic_handler: true,
        mir_profile_version: 1,
    };
    let v1_path = dir.path().join("v1.json");
    let v2_path = dir.path().join("v2.json");
    let query_path = dir.path().join("query.json");
    fs::write(&v1_path, serde_json::to_string(&prog).unwrap()).unwrap();
    let v2_prog = Program { mir_profile_version: 2, ..prog };
    fs::write(&v2_path, serde_json::to_string(&v2_prog).unwrap()).unwrap();
    fs::write(&query_path, r#"{"args":[],"caller_mem":{"allocations":[]}}"#).unwrap();

    // `--profile-v2 --endian big` fails unsupported with exit code 3.
    let big_v2 = Command::new(bin_path())
        .args([
            "eval",
            v2_path.to_str().unwrap(),
            "--profile-v2",
            "--endian",
            "big",
            "--arg",
            "i8:1",
        ])
        .output()
        .unwrap();
    assert_eq!(big_v2.status.code(), Some(3));
    let big_stderr = String::from_utf8_lossy(&big_v2.stderr);
    assert!(big_stderr.contains("Profile v2 only supports little-endian"), "{big_stderr}");

    // Combining `--query` and `--arg` fails.
    let q_and_arg = Command::new(bin_path())
        .args([
            "eval",
            v1_path.to_str().unwrap(),
            "--query",
            query_path.to_str().unwrap(),
            "--arg",
            "u8:1",
        ])
        .output()
        .unwrap();
    assert!(!q_and_arg.status.success());
    let q_stderr = String::from_utf8_lossy(&q_and_arg.stderr);
    assert!(q_stderr.contains("cannot combine --query with --arg"), "{q_stderr}");

    // Signed decimal out-of-range `--arg 200` for `i8` fails.
    let bad_i8 = Command::new(bin_path())
        .args(["eval", v1_path.to_str().unwrap(), "--body", "0", "--arg", "200"])
        .output()
        .unwrap();
    assert!(!bad_i8.status.success());
    let i8_stderr = String::from_utf8_lossy(&bad_i8.stderr);
    assert!(i8_stderr.contains("out of range for i8"), "{i8_stderr}");

    // `--arg 1` parses as `bool` `true`.
    let bool_one = Command::new(bin_path())
        .args(["eval", v1_path.to_str().unwrap(), "--body", "1", "--arg", "1"])
        .output()
        .unwrap();
    assert!(bool_one.status.success());
    let bool_stdout = String::from_utf8_lossy(&bool_one.stdout);
    assert!(bool_stdout.contains("RETURNED true"), "{bool_stdout}");

    // Explicit `u8:1` on `bool` parses `u8` and fails type-match,
    // rather than failing bool string parsing.
    let u8_on_bool = Command::new(bin_path())
        .args(["eval", v1_path.to_str().unwrap(), "--body", "1", "--arg", "u8:1"])
        .output()
        .unwrap();
    assert_eq!(u8_on_bool.status.code(), Some(3));
    let u8_stdout = String::from_utf8_lossy(&u8_on_bool.stdout);
    assert!(u8_stdout.contains("entry arguments do not match"), "{u8_stdout}");

    // `--arg Less` and `--arg -1` parse as `Ordering::Less`.
    for raw in ["Less", "-1"] {
        let ord = Command::new(bin_path())
            .args(["eval", v1_path.to_str().unwrap(), "--body", "2", "--arg", raw])
            .output()
            .unwrap();
        assert!(ord.status.success(), "raw={raw}");
        let ord_stdout = String::from_utf8_lossy(&ord.stdout);
        assert!(ord_stdout.contains("RETURNED Ordering::Less"), "{ord_stdout}");
    }
}
