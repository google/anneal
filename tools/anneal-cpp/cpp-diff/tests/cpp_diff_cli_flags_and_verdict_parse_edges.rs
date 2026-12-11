// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![forbid(unsafe_code)]

//! Pure-Rust integration tests for `anneal-cpp-diff` CLI flags, tool lookup
//! failures, `verdict` type/scalar parsing and rendering, and `CorpusCase`
//! validation boundaries.

use std::{
    collections::BTreeSet,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_cpp_diff::{
    corpus::{default_corpus, Category, CorpusCase, Language, ReturnType},
    verdict::{
        CaseExpectation, CppBufferArg, CppIntWidth, CppScalarValue, CppSign, MAX_BUFFER_ALIGN,
    },
};

static COUNTER: AtomicU64 = AtomicU64::new(0);

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Self {
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
            let dir = env::temp_dir().join(format!("cpp-diff-{tag}-{pid}-{seq}"));
            if fs::create_dir(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create scoped tempdir");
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

fn cpp_diff_bin() -> &'static str {
    env!("CARGO_BIN_EXE_anneal-cpp-diff")
}

fn cli_cmd() -> Command {
    let mut cmd = Command::new(cpp_diff_bin());
    cmd.env("PATH", "").env("HOME", "/nonexistent").env_remove("ANNEAL_CLANG_DUMP");
    cmd
}

#[test]
fn cli_help_list_filter_and_argument_errors() {
    for flag in ["-h", "--help"] {
        let out = cli_cmd().arg(flag).output().unwrap();
        assert_eq!(out.status.code(), Some(0), "flag={flag}");
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(stdout.contains("usage: anneal-cpp-diff [OPTIONS]"), "flag={flag}");
    }

    let list_all = cli_cmd().arg("--list").output().unwrap();
    assert_eq!(list_all.status.code(), Some(0));
    let all_stdout = String::from_utf8_lossy(&list_all.stdout);
    let expected_total = default_corpus().len();
    assert!(
        all_stdout.contains(&format!("total: {expected_total} cases")),
        "missing total count in:\n{all_stdout}",
    );

    let filter = "c11_add_";
    let expected_filtered = default_corpus().iter().filter(|c| c.id.contains(filter)).count();
    assert!(expected_filtered > 0);
    let list_filtered = cli_cmd().args(["--list", "--filter", filter]).output().unwrap();
    assert_eq!(list_filtered.status.code(), Some(0));
    let filt_stdout = String::from_utf8_lossy(&list_filtered.stdout);
    assert!(
        filt_stdout.contains(&format!("total: {expected_filtered} cases")),
        "filtered stdout:\n{filt_stdout}",
    );

    // `--list` with an unmatched filter exits 0 with 0 cases, whereas running
    // without `--list` fails closed with exit 2.
    let list_empty = cli_cmd().args(["--list", "--filter", "__nonexistent__"]).output().unwrap();
    assert_eq!(list_empty.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&list_empty.stdout).contains("total: 0 cases"));

    let run_empty = cli_cmd().args(["--filter", "__nonexistent__"]).output().unwrap();
    assert_eq!(run_empty.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&run_empty.stderr).contains("no corpus cases matched filter"));

    let bad_args: &[(&[&str], &str)] = &[
        (&["--unknown-flag"], "unexpected argument"),
        (&["--fuel", "not_a_num"], "invalid --fuel"),
        (&["--batch-size", "xyz"], "invalid --batch-size"),
    ];
    for (args, needle) in bad_args {
        let out = cli_cmd().args(*args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "args={args:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains(needle), "args={args:?}");
    }

    for flag in [
        "--filter",
        "--repo-root",
        "--clang-dump",
        "--lean",
        "--lean-cache-dir",
        "--cc",
        "--cxx",
        "--gcc",
        "--gxx",
        "--fuel",
        "--batch-size",
        "--json-out",
    ] {
        let out = cli_cmd().arg(flag).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "flag={flag}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(&format!("missing value for {flag}")),
            "missing value diag for {flag}",
        );
    }
}

#[test]
fn cli_missing_tools_under_stripped_path_fail_closed_with_exit_2() {
    let tmp = ScopedDir::new("missing-tools");
    let root = tmp.path().join("repo");
    fs::create_dir_all(root.join("trusted/lean/Trusted")).unwrap();
    fs::write(root.join("trusted/lean/Trusted/CppSemantics.lean"), "").unwrap();

    let dummy_bin = tmp.path().join("dummy_tool");
    fs::write(&dummy_bin, "").unwrap();
    let root_s = root.to_str().unwrap();
    let bin_s = dummy_bin.to_str().unwrap();

    // If no repo tree sits above CWD, `--repo-root` autodetection fails.
    let no_repo = cli_cmd().current_dir(tmp.path()).output().unwrap();
    assert_eq!(no_repo.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&no_repo.stderr).contains("could not locate repo root"));

    let checks: &[(&[&str], &str)] = &[
        (&["--repo-root", root_s], "could not locate anneal-clang-dump"),
        (&["--repo-root", root_s, "--clang-dump", bin_s], "could not locate lean binary"),
        (
            &["--repo-root", root_s, "--clang-dump", bin_s, "--lean", bin_s],
            "could not locate a C compiler",
        ),
        (
            &["--repo-root", root_s, "--clang-dump", bin_s, "--lean", bin_s, "--cc", bin_s],
            "could not locate a C++ compiler",
        ),
    ];
    for (args, needle) in checks {
        let out = cli_cmd().args(*args).output().unwrap();
        assert_eq!(out.status.code(), Some(2), "args={args:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(needle), "expected {needle:?} in {stderr}");
    }
}

#[test]
fn verdict_lean_name_scalar_render_and_parse_tagged_edges() {
    let (width_16, sign_16) = ReturnType::U16.int_spec().unwrap();
    let (width_32, sign_32) = ReturnType::I32.int_spec().unwrap();
    let (width_64, sign_64) = ReturnType::U64.int_spec().unwrap();
    assert_eq!((width_16.bits(), sign_16), (16, CppSign::Unsigned));
    assert_eq!((width_32.bits(), sign_32), (32, CppSign::Signed));
    assert_eq!((width_64.bits(), sign_64), (64, CppSign::Unsigned));

    assert_eq!(CppIntWidth::parse_lean_name("w8").unwrap(), CppIntWidth::W8);
    assert_eq!(
        CppIntWidth::parse_lean_name(&format!("Trusted.CppAst.CppIntWidth.{}16", 'w')).unwrap(),
        width_16,
    );
    assert_eq!(CppIntWidth::parse_lean_name(&format!(".{}32", 'w')).unwrap(), width_32);
    assert_eq!(CppIntWidth::parse_lean_name(&format!(" {}64 ", 'w')).unwrap(), width_64);
    assert_eq!(CppIntWidth::parse_lean_name(".w128").unwrap(), CppIntWidth::W128);
    for bad in ["", "w7", "w256", "32"] {
        assert!(CppIntWidth::parse_lean_name(bad).is_err(), "width={bad:?}");
    }

    assert_eq!(CppSign::parse_lean_name("signed").unwrap(), CppSign::Signed);
    assert_eq!(
        CppSign::parse_lean_name("Trusted.CppAst.Signedness.unsigned").unwrap(),
        CppSign::Unsigned,
    );
    assert_eq!(CppSign::parse_lean_name(".signed").unwrap(), CppSign::Signed);
    for bad in ["", "sign", "both"] {
        assert!(CppSign::parse_lean_name(bad).is_err(), "sign={bad:?}");
    }

    // Scalar Lean/C expressions, bit masking, signed mins, and 128-bit errors.
    assert_eq!(CppScalarValue::Void.try_to_lean_val().unwrap(), ".void");
    assert!(CppScalarValue::Void.to_c_expr().is_err());
    assert!(CppScalarValue::Void.validate_arg().is_err());

    assert_eq!(CppScalarValue::bool_val(true).try_to_lean_val().unwrap(), ".bool true");
    assert_eq!(CppScalarValue::bool_val(true).to_c_expr().unwrap(), "1");
    assert_eq!(CppScalarValue::bool_val(false).to_c_expr().unwrap(), "0");

    assert_eq!(CppScalarValue::i8(i8::MIN).try_to_lean_val().unwrap(), ".int .w8 .signed 128");
    assert_eq!(CppScalarValue::i8(i8::MIN).to_c_expr().unwrap(), "((int8_t)(-128))");
    assert_eq!(CppScalarValue::u16(u16::MAX).to_c_expr().unwrap(), "((uint16_t)(65535u))");
    let i16_min =
        CppScalarValue::Int { width: width_16, sign: CppSign::Signed, unsigned_bits: 0x8000 };
    assert_eq!(i16_min.to_c_expr().unwrap(), "((int16_t)(-32768))");
    assert_eq!(CppScalarValue::i32(i32::MIN).to_c_expr().unwrap(), "(-2147483647 - 1)");
    assert_eq!(
        CppScalarValue::i64(i64::MIN).to_c_expr().unwrap(),
        "(-9223372036854775807LL - 1LL)",
    );
    assert_eq!(
        CppScalarValue::u64(u64::MAX).to_c_expr().unwrap(),
        "((uint64_t)(18446744073709551615ULL))",
    );

    let masked_u8 = CppScalarValue::Int {
        width: CppIntWidth::W8,
        sign: CppSign::Unsigned,
        unsigned_bits: 0x1AB,
    };
    assert_eq!(masked_u8.try_to_lean_val().unwrap(), ".int .w8 .unsigned 171");
    assert_eq!(masked_u8.to_c_expr().unwrap(), "((uint8_t)(171u))");

    let i128_val = CppScalarValue::Int {
        width: CppIntWidth::W128,
        sign: CppSign::Signed,
        unsigned_bits: u128::MAX,
    };
    assert_eq!(i128_val.try_to_lean_val().unwrap(), format!(".int .w128 .signed {}", u128::MAX),);
    assert_eq!(CppScalarValue::signed_i128(CppIntWidth::W128, u128::MAX), -1);
    assert!(i128_val.validate_arg().unwrap_err().contains("128-bit"));
    assert!(i128_val.to_c_expr().unwrap_err().contains("128-bit"));

    let buf = CppScalarValue::buffer("const uint8_t *", vec![1, 2]);
    assert!(buf.try_to_lean_val().is_err());
    assert!(buf.to_c_expr().is_err());
    assert_eq!(
        CppScalarValue::null_ptr("const int32_t *").to_c_expr().unwrap(),
        "((const int32_t *)0)",
    );

    // `parse_tagged` valid variants and error rejections.
    assert_eq!(CppScalarValue::parse_tagged(" void ").unwrap(), CppScalarValue::Void);
    assert_eq!(CppScalarValue::parse_tagged("bool:1").unwrap(), CppScalarValue::bool_val(true));
    assert_eq!(CppScalarValue::parse_tagged("bool:0").unwrap(), CppScalarValue::bool_val(false));
    assert_eq!(
        CppScalarValue::parse_tagged("int:.w8:.signed:255").unwrap(),
        CppScalarValue::i8(-1),
    );
    assert_eq!(
        CppScalarValue::parse_tagged(&format!("int:w128:unsigned:{}", u128::MAX)).unwrap(),
        CppScalarValue::Int {
            width: CppIntWidth::W128,
            sign: CppSign::Unsigned,
            unsigned_bits: u128::MAX,
        },
    );
    let bad_32_missing = format!("int:{}32:signed", 'w');
    let bad_32_extra = format!("int:{}32:signed:1:extra", 'w');
    let bad_16_overflow = format!("int:{}16:unsigned:65536", 'w');
    for bad in [
        "bool:yes",
        bad_32_missing.as_str(),
        bad_32_extra.as_str(),
        "int:w8:unsigned:256",
        bad_16_overflow.as_str(),
        "int:w8:signed:-1",
        "int:w9:signed:0",
        "int:w8:other:0",
        "ptr:0",
    ] {
        assert!(CppScalarValue::parse_tagged(bad).is_err(), "tagged={bad:?}");
    }
}

fn valid_sample_case() -> CorpusCase {
    CorpusCase {
        id: "sample_case_ok".to_owned(),
        category: Category::IntPromotionsAndWrap,
        language: Language::C11,
        entry: "entry_fn".to_owned(),
        return_type: ReturnType::I32,
        args: vec![CppScalarValue::i32(1)],
        extra_flags: vec!["-O0".to_owned()],
        expectation: CaseExpectation::Defined,
        expected_return: Some(CppScalarValue::i32(1)),
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "valid sample".to_owned(),
        source: "int entry_fn(int x) { return x; }\n".to_owned(),
    }
}

#[test]
fn default_corpus_is_unique_and_corpus_case_validate_fails_closed() {
    let cases = default_corpus();
    assert!(!cases.is_empty());
    let mut ids = BTreeSet::new();
    for case in &cases {
        case.validate().unwrap_or_else(|e| panic!("default case {} invalid: {e}", case.id));
        assert!(ids.insert(case.id.clone()), "duplicate default case id {}", case.id);
        let all_flags = case.all_flags();
        let prefix = case.language.default_flags();
        assert_eq!(&all_flags[..prefix.len()], prefix);
        assert_eq!(&all_flags[prefix.len()..], case.extra_flags.as_slice());
    }

    assert_eq!(ReturnType::Void.int_spec(), None);
    assert_eq!(ReturnType::Bool.int_spec(), None);
    assert_eq!(ReturnType::I8.int_spec(), Some((CppIntWidth::W8, CppSign::Signed)));
    assert_eq!(ReturnType::I64.int_spec().unwrap().0.bits(), 64);

    let base = valid_sample_case();
    base.validate().unwrap();

    let mutate_err = |f: fn(&mut CorpusCase)| {
        let mut c = base.clone();
        f(&mut c);
        assert!(c.validate().is_err());
    };
    mutate_err(|c| c.id.clear());
    mutate_err(|c| c.id = "bad-id".to_owned());
    mutate_err(|c| c.id = "1digit_first".to_owned());
    mutate_err(|c| c.entry.clear());
    mutate_err(|c| c.entry = "bad-entry".to_owned());
    mutate_err(|c| c.source = "   \n\t ".to_owned());
    mutate_err(|c| c.args = vec![CppScalarValue::null_ptr("int")]);
    mutate_err(|c| c.args = vec![CppScalarValue::buffer("const uint8_t *", vec![])]);
    mutate_err(|c| {
        c.args =
            vec![CppScalarValue::buffer_arg(CppBufferArg::new("uint8_t *", vec![1]).with_align(3))];
    });
    mutate_err(|c| {
        c.args = vec![CppScalarValue::buffer_arg(
            CppBufferArg::new("uint8_t *", vec![1]).with_align(MAX_BUFFER_ALIGN * 2),
        )];
    });
    mutate_err(|c| {
        c.args = vec![CppScalarValue::buffer_arg(
            CppBufferArg::new("uint8_t *", vec![1]).with_offset(2),
        )];
    });
    mutate_err(|c| {
        c.args = vec![CppScalarValue::buffer_arg(
            CppBufferArg::new("uint8_t *", vec![1; 40]).with_align(32),
        )];
    });
    mutate_err(|c| c.expectation = CaseExpectation::StrictUb);
    mutate_err(|c| c.expectation = CaseExpectation::ExpectedUnsupported);
    mutate_err(|c| c.expected_return = Some(CppScalarValue::Void));
    mutate_err(|c| c.expected_return = Some(CppScalarValue::bool_val(true)));
    mutate_err(|c| c.expected_return = Some(CppScalarValue::u32(1)));
    mutate_err(|c| c.expected_return = Some(CppScalarValue::i64(1)));
    mutate_err(|c| {
        c.return_type = ReturnType::Void;
        c.expected_return = Some(CppScalarValue::bool_val(false));
    });
}
