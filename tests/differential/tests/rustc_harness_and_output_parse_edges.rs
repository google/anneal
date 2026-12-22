// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for `rustc_runner::generate_rustc_harness`,
//! `rustc_runner::parse_rustc_single_output`, and `MiriSession` `TMPDIR` and
//! missing-binary rejection edges.

#![forbid(unsafe_code)]

use std::{ffi::OsString, fs, path::Path, process::Command};

use anneal_differential_tests::{
    miri_runner::MiriSession,
    rustc_runner::{FuzzExecCase, generate_rustc_harness, parse_rustc_single_output},
    verdict::{IntKind, MirValue, ObservedOutcome, OrderingKind},
};
use anneal_testkit::Termination;

fn mk_case(id: &str, fn_name: &str, args: Vec<MirValue>, ret_shape: MirValue) -> FuzzExecCase {
    FuzzExecCase {
        case_id: id.to_owned(),
        fn_name: fn_name.to_owned(),
        args,
        ret_shape,
        fuel: 64,
        expected_clean_batch: true,
    }
}

#[cfg(unix)]
fn stage_exec_via_sh(dest: &Path, body: &str) {
    if let Some(parent) = dest.parent() {
        fs::create_dir_all(parent).unwrap();
    }
    let st = Command::new("/bin/sh")
        .args(["-c", "printf '%s' \"$1\" > \"$2\" && chmod 0755 \"$2\"", "sh"])
        .arg(body)
        .arg(dest)
        .status()
        .unwrap();
    assert!(st.success(), "stage stub {}: {st}", dest.display());
}

#[test]
fn generate_rustc_harness_hoists_attrs_renders_all_shapes_and_rejects_bad() {
    let src = "\
#![no_std]
#![allow(
  dead_code,
  unused_imports,
)]
pub enum E { V }
pub fn f_i16(a: i8, b: u16) -> i16 { a as i16 + b as i16 }
pub fn f_bool(flag: bool) -> bool { flag }
pub fn f_char(c: char) -> char { c }
pub fn f_ord(o: core::cmp::Ordering, _: (), _: E) -> core::cmp::Ordering { o }
pub fn f_unit() {}
pub fn f_ovf() -> (u32, bool) { (1, true) }
";
    let cases = vec![
        mk_case(
            "c_int",
            "f_i16",
            vec![
                MirValue::Int { int_kind: IntKind::I8, bits: (i8::MIN as u8) as u128 },
                MirValue::Int { int_kind: IntKind::U16, bits: 9 },
            ],
            MirValue::Int { int_kind: IntKind::I16, bits: 0 },
        ),
        mk_case(
            "c_bool",
            "f_bool",
            vec![MirValue::Bool { value: true }],
            MirValue::Bool { value: false },
        ),
        mk_case(
            "c_char",
            "f_char",
            vec![MirValue::Char { scalar: 'A' as u32 }],
            MirValue::Char { scalar: 0 },
        ),
        mk_case(
            "c_ord",
            "f_ord",
            vec![
                MirValue::Ordering { value: OrderingKind::Less },
                MirValue::Unit,
                MirValue::Enum { enum_type: "E".into(), variant: "V".into(), variant_index: 0 },
            ],
            MirValue::Ordering { value: OrderingKind::Equal },
        ),
        mk_case("c_unit", "f_unit", vec![], MirValue::Unit),
        mk_case(
            "c_ovf",
            "f_ovf",
            vec![],
            MirValue::OverflowPair { int_kind: IntKind::U32, bits: 0, overflow: false },
        ),
    ];

    let harness = generate_rustc_harness(src, &cases).unwrap();
    let mod_pos = harness.find("\n#[allow(dead_code)]\nmod corpus {\n").unwrap();
    let attr_pos = harness.find("#![allow(\n  dead_code,\n  unused_imports,\n)]").unwrap();
    assert!(attr_pos < mod_pos, "crate attrs must precede mod corpus:\n{harness}");
    assert!(!harness.contains("#![no_std]"), "#![no_std] must be stripped");
    assert!(harness.contains("    pub enum E { V }\n"));

    let expected_snippets = [
        "corpus::f_i16(i8::MIN, 9u16)",
        "let ret: i16 = std::hint::black_box(unsafe {",
        "format!(\"INT:i16:{}\", ret)",
        "corpus::f_bool(true)",
        "let ret: bool = std::hint::black_box(unsafe {",
        "format!(\"BOOL:{}\", ret)",
        "corpus::f_char(char::from_u32(65u32).unwrap())",
        "let ret: char = std::hint::black_box(unsafe {",
        "format!(\"CHAR:{}\", ret as u32)",
        "corpus::f_ord(core::cmp::Ordering::Less, (), corpus::E::V)",
        "let ret: core::cmp::Ordering = std::hint::black_box(unsafe {",
        "core::cmp::Ordering::Less => \"less\"",
        "core::cmp::Ordering::Equal => \"equal\"",
        "core::cmp::Ordering::Greater => \"greater\"",
        "let ret: () = std::hint::black_box(unsafe { corpus::f_unit() });",
        "{ let () = ret; \"UNIT\".to_owned() }",
        "let ret: (u32, bool) = std::hint::black_box(unsafe { corpus::f_ovf() });",
        "format!(\"OVF:u32:{}:{}\", ret.0, ret.1)",
        "unknown rustc differential case selector: {other}",
        "if args.first().map(String::as_str) == Some(\"__BATCH__\")",
        "for sel in &args[1..] {",
        "else if let Some(sel) = args.first() {",
        "panic!(\"missing differential case selector\")",
    ];
    for snippet in expected_snippets {
        assert!(harness.contains(snippet), "missing {snippet:?} in:\n{harness}");
    }
    assert_eq!(harness.matches("let _ = std::io::stdout().flush();").count(), 2 * cases.len());

    let bad_ret = mk_case(
        "bad_ret",
        "f_unit",
        vec![],
        MirValue::Enum { enum_type: "E".into(), variant: "V".into(), variant_index: 0 },
    );
    let err_ret = generate_rustc_harness(src, &[bad_ret]).unwrap_err();
    assert!(err_ret.contains("Enum expected_return is not supported"), "{err_ret}");

    let bad_ovf_arg = mk_case(
        "bad_arg",
        "f_unit",
        vec![MirValue::OverflowPair { int_kind: IntKind::U8, bits: 1, overflow: false }],
        MirValue::Unit,
    );
    let err_ovf = generate_rustc_harness(src, &[bad_ovf_arg]).unwrap_err();
    assert!(
        err_ovf.contains("OverflowPair is not a supported Miri harness input type"),
        "{err_ovf}"
    );

    let bad_char_arg =
        mk_case("bad_chr", "f_char", vec![MirValue::Char { scalar: 0xD800 }], MirValue::Unit);
    let err_chr = generate_rustc_harness(src, &[bad_char_arg]).unwrap_err();
    assert!(err_chr.contains("invalid Unicode scalar"), "{err_chr}");

    let bad_enum_arg = mk_case(
        "bad_en",
        "f_unit",
        vec![MirValue::Enum { enum_type: "1Bad".into(), variant: "V".into(), variant_index: 0 }],
        MirValue::Unit,
    );
    let err_en = generate_rustc_harness(src, &[bad_enum_arg]).unwrap_err();
    assert!(err_en.contains("invalid enum name"), "{err_en}");
}

#[test]
#[cfg(unix)]
fn parse_rustc_single_output_covers_all_terminations_and_payloads() {
    use std::os::unix::process::ExitStatusExt;

    let st_ok = std::process::ExitStatus::from_raw(0);
    let st_exit_2 = std::process::ExitStatus::from_raw(2 << 8);
    let st_exit_101 = std::process::ExitStatus::from_raw(101 << 8);
    let st_sig_9 = std::process::ExitStatus::from_raw(9);
    let st_sig_6 = std::process::ExitStatus::from_raw(6);

    let timed_out = parse_rustc_single_output(&Termination::TimedOut(st_sig_9), "c_to", "", "");
    assert!(matches!(
        timed_out,
        ObservedOutcome::ToolError { ref detail } if detail.contains("timed out for c_to")
    ));

    let launch_err = parse_rustc_single_output(
        &Termination::LaunchFailed("ENOENT missing".into()),
        "c_lf",
        "",
        "",
    );
    assert!(matches!(
        launch_err,
        ObservedOutcome::ToolError { ref detail }
            if detail.contains("launch compiled rustc binary for c_lf: ENOENT missing")
    ));

    let term_ok = Termination::Exited(st_ok);
    let no_line =
        parse_rustc_single_output(&term_ok, "c_miss", "ANNEAL_RUSTC_CASE:other:UNIT\n", "");
    assert!(matches!(
        no_line,
        ObservedOutcome::ToolError { ref detail }
            if detail.contains("exited 0 without `ANNEAL_RUSTC_CASE:c_miss:` line")
    ));

    for bad_stdout in
        ["ANNEAL_RUSTC_CASE:c_bad:INT:u32:not_num\n", "ANNEAL_RUSTC_CASE:c_bad:UNKNOWN_TAG\n"]
    {
        let bad = parse_rustc_single_output(&term_ok, "c_bad", bad_stdout, "");
        assert!(matches!(
            bad,
            ObservedOutcome::ToolError { ref detail }
                if detail.contains("parse rustc return payload")
        ));
    }

    let valid_cases = [
        (
            "ANNEAL_RUSTC_CASE:other:UNIT\nANNEAL_RUSTC_CASE:c0:INT:i16:-7\n",
            MirValue::Int { int_kind: IntKind::I16, bits: (-7i16 as u16) as u128 },
        ),
        ("ANNEAL_RUSTC_CASE:c0:BOOL:true\n", MirValue::Bool { value: true }),
        ("ANNEAL_RUSTC_CASE:c0:CHAR:65\n", MirValue::Char { scalar: 65 }),
        ("ANNEAL_RUSTC_CASE:c0:ORDERING:less\n", MirValue::Ordering { value: OrderingKind::Less }),
        ("ANNEAL_RUSTC_CASE:c0:UNIT\n", MirValue::Unit),
        (
            "ANNEAL_RUSTC_CASE:c0:OVF:u8:9:true\n",
            MirValue::OverflowPair { int_kind: IntKind::U8, bits: 9, overflow: true },
        ),
    ];
    for (stdout, expected) in valid_cases {
        assert_eq!(
            parse_rustc_single_output(&term_ok, "c0", stdout, ""),
            ObservedOutcome::Returned { value: expected }
        );
    }

    let panic_101 = parse_rustc_single_output(
        &Termination::Exited(st_exit_101),
        "c_p1",
        "",
        "note\n  thread 'main' panicked at src/lib.rs:4:5:\nboom\n",
    );
    assert_eq!(
        panic_101,
        ObservedOutcome::Panic { detail: "thread 'main' panicked at src/lib.rs:4:5:".into() }
    );

    let panic_by_stderr = parse_rustc_single_output(
        &Termination::Exited(st_exit_2),
        "c_p2",
        "",
        "thread 'main' panicked at x.rs:1:1:\nerr",
    );
    assert_eq!(
        panic_by_stderr,
        ObservedOutcome::Panic { detail: "thread 'main' panicked at x.rs:1:1:".into() }
    );

    let panic_no_msg =
        parse_rustc_single_output(&Termination::Exited(st_exit_101), "c_p3", "", "quiet");
    assert_eq!(panic_no_msg, ObservedOutcome::Panic { detail: "panicked".into() });

    let abort_code = parse_rustc_single_output(&Termination::Exited(st_exit_2), "c_a1", "", "oops");
    assert!(matches!(
        abort_code,
        ObservedOutcome::AbnormalAbort { ref detail } if detail.contains("exited with")
    ));

    // Signal termination wins even if stderr also mentions `"panicked at "`.
    let abort_sig = parse_rustc_single_output(
        &Termination::Exited(st_sig_6),
        "c_a2",
        "",
        "thread 'main' panicked at x.rs:1:1:\n",
    );
    assert_eq!(
        abort_sig,
        ObservedOutcome::AbnormalAbort { detail: "terminated by signal 6".into() }
    );
}

#[test]
#[cfg(unix)]
fn miri_session_prepare_with_env_rejects_bad_tmpdir_and_missing_binaries() {
    let dir = tempfile::tempdir().unwrap();
    let root = fs::canonicalize(dir.path()).unwrap();
    let sys = root.join("sysroot");
    let cache = root.join("cache");
    fs::create_dir_all(&sys).unwrap();

    let real_tmp = root.join("real_tmp");
    let file_tmp = root.join("file_tmp");
    let sym_tmp = root.join("sym_tmp");
    fs::create_dir_all(real_tmp.join("sub")).unwrap();
    fs::write(&file_tmp, b"not-a-dir").unwrap();
    std::os::unix::fs::symlink(&real_tmp, &sym_tmp).unwrap();

    let tmp_cases = [
        (root.join("no_such_tmp"), "stat workspace dir"),
        (Path::new("rel_missing_tmp").to_path_buf(), "stat workspace dir"),
        (Path::new("../escape_tmp").to_path_buf(), "parent-directory traversal"),
        (file_tmp, "is not a real directory:"),
        (sym_tmp.clone(), "must not traverse a symlink:"),
        (sym_tmp.join("sub"), "must not traverse a symlink:"),
    ];
    for (bad_tmp, needle) in tmp_cases {
        let err = MiriSession::prepare_with_env(&sys, &cache, |k| {
            (k == "TMPDIR").then(|| bad_tmp.as_os_str().to_os_string())
        })
        .unwrap_err();
        assert!(err.contains("TMPDIR invalid:"), "missing prefix for {}: {err}", bad_tmp.display());
        assert!(err.contains(needle), "missing {needle:?} for {}: {err}", bad_tmp.display());
    }

    // Empty TMPDIR is treated as unset, advancing to the missing-miri check.
    let err_no_miri = MiriSession::prepare_with_env(&sys, &cache, |k| {
        (k == "TMPDIR").then(|| OsString::from(""))
    })
    .unwrap_err();
    assert!(!err_no_miri.contains("TMPDIR"), "{err_no_miri}");
    assert!(err_no_miri.contains("pinned sysroot lacks `bin/miri`:"), "{err_no_miri}");

    let err_parent =
        MiriSession::prepare_with_env(&sys.join("../sysroot"), &cache, |_| None).unwrap_err();
    assert!(err_parent.contains("must not contain `..` path traversal segments:"), "{err_parent}");

    stage_exec_via_sh(&sys.join("bin/miri"), "#!/bin/sh\nexit 0\n");
    let err_no_rustc = MiriSession::prepare_with_env(&sys, &cache, |_| None).unwrap_err();
    assert!(
        err_no_rustc.contains("rustc -vV") && err_no_rustc.contains("failed"),
        "{err_no_rustc}"
    );

    stage_exec_via_sh(
        &sys.join("bin/rustc"),
        "#!/bin/sh\nprintf 'commit-hash: abcdef1234567890\\nhost: x86_64-unknown-linux-gnu\\n'\n",
    );
    let err_no_cargo = MiriSession::prepare_with_env(&sys, &cache, |_| None).unwrap_err();
    assert!(err_no_cargo.contains("bin/cargo"), "{err_no_cargo}");

    stage_exec_via_sh(&sys.join("bin/cargo"), "#!/bin/sh\nexit 0\n");
    stage_exec_via_sh(&sys.join("bin/cargo-miri"), "#!/bin/sh\nexit 0\n");
    let err_no_vendor = MiriSession::prepare_with_env(&sys, &cache, |_| None).unwrap_err();
    assert!(err_no_vendor.contains("vendored `rust-src` crates"), "{err_no_vendor}");
}
