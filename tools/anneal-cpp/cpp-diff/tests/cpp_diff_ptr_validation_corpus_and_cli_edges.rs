// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal-cpp-diff` C/C++ pointer-type validation, default
//! buffer deserialization, harness alignment boundaries, default corpus
//! expectations, and CLI exit/compiler-pairing behavior.

#![forbid(unsafe_code)]

use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_cpp_diff::{
    compiler_leg::render_harness,
    corpus::{default_corpus, Category, CorpusCase, Language, ReturnType},
    lean_driver::TRUSTED_CPP_MODULES,
    verdict::{
        validate_c_ptr_type, CaseExpectation, CppBufferArg, CppScalarValue, UnsupportedStage,
    },
};
use serde_json::{json, Value};

static NONCE: AtomicU64 = AtomicU64::new(0);

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Self {
        let mut b = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            b.mode(0o700);
        }
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = NONCE.fetch_add(1, Ordering::Relaxed);
            let dir = env::temp_dir().join(format!("cpp-diff-edge-{tag}-{pid}-{seq}"));
            if b.create(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create scoped temp dir");
    }
}

impl Drop for ScopedDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[cfg(unix)]
fn write_exec_stub(path: &Path, script: &str) {
    use std::{io::Write as _, process::Stdio};
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("create stub parent");
    }
    let mut child = Command::new("/bin/sh")
        .args(["-ceu", "cat > \"$1\" && chmod 0755 \"$1\"", "sh", path.to_str().unwrap()])
        .stdin(Stdio::piped())
        .spawn()
        .expect("spawn sh stub writer");
    child.stdin.take().unwrap().write_all(script.as_bytes()).unwrap();
    assert!(child.wait().unwrap().success());
}

#[test]
fn ptr_type_validation_serde_default_align_and_harness_edges() {
    // Tabs are valid C/C++ whitespace inside pointer declarations.
    assert!(validate_c_ptr_type("const\tuint8_t\t*").is_ok());
    assert!(validate_c_ptr_type("const@uint8_t *").unwrap_err().contains("disallowed character"));

    // Trailing single `:` and `:` before space fail cleanly without panicking.
    for (bad, needle) in [
        ("a:", "disallowed character ':'"),
        ("foo:", "disallowed character ':'"),
        ("a: *", "disallowed character ':'"),
        ("a::1 *", "malformed '::' qualifier"),
        ("std::foo", "must contain at least one '*'"),
    ] {
        let err = validate_c_ptr_type(bad).unwrap_err();
        assert!(err.contains(needle), "input={bad:?} err={err:?}");
        if bad == "a: *" {
            assert!(!err.contains("malformed '::'"), "err={err:?}");
        }
    }

    // Multi-character identifiers after `::` (with `_` and digits) validate.
    assert!(validate_c_ptr_type("std::uint8_t *").is_ok());
    assert!(validate_c_ptr_type("ns::ab *").is_ok());
    assert!(validate_c_ptr_type("ns::a0 *").is_ok());
    assert!(validate_c_ptr_type("ns::a_1 *").is_ok());

    // Omitting `align` in JSON defaults `CppBufferArg::align` to 1.
    let buf: CppBufferArg =
        serde_json::from_str(r#"{"c_type":"const uint8_t *","bytes":[1,2]}"#).unwrap();
    assert_eq!(buf.align, 1);
    assert!(buf.validate().is_ok());

    // `NullPtr` validates `c_type` on both `try_to_lean_val` and `to_c_expr`.
    let bad_null = CppScalarValue::null_ptr("int *); x(\"");
    assert!(bad_null.try_to_lean_val().unwrap_err().contains("disallowed character"));
    assert!(bad_null.to_c_expr().unwrap_err().contains("disallowed character"));
    let ok_null = CppScalarValue::null_ptr("const int32_t *");
    assert_eq!(ok_null.try_to_lean_val().unwrap(), ".ptr none 0 none");
    assert_eq!(ok_null.to_c_expr().unwrap(), "((const int32_t *)0)");

    // Mutable buffer `align == 16` uses `malloc`, whereas `> 16` uses
    // `aligned_alloc`.
    let mk_case = |buf: CppBufferArg| CorpusCase {
        id: "buf_align".into(),
        category: Category::PointersAndBounds,
        language: Language::C11,
        entry: "use_buf".into(),
        return_type: ReturnType::I32,
        args: vec![CppScalarValue::buffer_arg(buf)],
        extra_flags: vec![],
        expectation: CaseExpectation::Defined,
        expected_return: Some(CppScalarValue::i32(0)),
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "buf align".into(),
        source: "int use_buf(uint8_t *p) { return (int)p[0]; }\n".into(),
    };
    let h16 =
        render_harness(&mk_case(CppBufferArg::new("uint8_t *", vec![1, 2, 3]).with_align(16)))
            .unwrap();
    assert!(h16.contains("malloc((size_t)3u)") && !h16.contains("aligned_alloc"), "{h16}");
    let h32 = render_harness(&mk_case(CppBufferArg::new("uint8_t *", vec![0; 32]).with_align(32)))
        .unwrap();
    assert!(h32.contains("aligned_alloc((size_t)32u, (size_t)32u)"), "{h32}");
}

#[test]
fn default_corpus_ubsan_flag_return_values_and_stage_edges() {
    let corpus = default_corpus();
    let by_id: BTreeMap<&str, &CorpusCase> = corpus.iter().map(|c| (c.id.as_str(), c)).collect();

    // `CaseBuilder::c11` sets `ubsan_detectable` iff `StrictUb` (unless
    // overridden via `.beyond_ubsan()`).
    assert!(by_id["c11_i32_overflow_isoub"].ubsan_detectable);
    assert!(!by_id["c11_add_i32_defined"].ubsan_detectable);
    assert!(!by_id["c11_uninit_i32_local_read_ub"].ubsan_detectable);
    assert!(!by_id["c11_union_unsupported"].ubsan_detectable);

    assert_eq!(by_id["c11_shr_i32_negative_arith"].expected_return, Some(CppScalarValue::i32(-4)));
    assert_eq!(by_id["c11_div_rem_neg_defined"].expected_return, Some(CppScalarValue::i32(-31)));
    assert_eq!(
        by_id["c11_bitfield_neighbor_preserve"].expected_return,
        Some(CppScalarValue::u32((5 << 9) | (3 << 5) | 27))
    );
    assert_eq!(
        by_id["c11_struct_padded_member_access"].expected_return,
        Some(CppScalarValue::u32(1007))
    );
    assert_eq!(by_id["c11_ptr_cast_uchar_inspect"].expected_return, Some(CppScalarValue::u8(0x78)));
    assert_eq!(by_id["cpp20_raii_dtor_lifo_order"].expected_return, Some(CppScalarValue::i32(21)));
    assert_eq!(by_id["cpp20_bit_cast_u32_to_i32"].expected_return, Some(CppScalarValue::i32(-1)));

    let sa = by_id["c11_strict_aliasing_policy_unsupported"];
    assert_eq!(sa.expectation, CaseExpectation::ExpectedUnsupported);
    assert_eq!(sa.expected_unsupported_stage, Some(UnsupportedStage::Init));
    assert!(sa.extra_flags.iter().any(|f| f == "-fstrict-aliasing"));
}

#[cfg(unix)]
#[test]
fn cli_secondary_gcc_pairing_and_fatal_exit_code_edges() {
    let dir = ScopedDir::new("cli-edges");
    let root = dir.0.join("repo");
    let lean_root = root.join("trusted/lean");
    fs::create_dir_all(&lean_root).unwrap();
    fs::write(lean_root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").unwrap();
    for module in TRUSTED_CPP_MODULES {
        let p = lean_root.join(format!("{}.lean", module.replace('.', "/")));
        fs::create_dir_all(p.parent().unwrap()).unwrap();
        fs::write(&p, format!("-- {module}\n")).unwrap();
    }

    let i32_j = json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false});
    let di_j = json!({"kind": "direct_int", "bits": 32});
    let bundle = json!({
        "schema_version": 1,
        "target_triple": "x86_64-unknown-linux-gnu",
        "tu_main_file": "c.c",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": false,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": false, "lang_standard": "c11"
        },
        "records": [],
        "functions": [{
            "symbol": "add_i32", "unmangled_name": "add_i32", "is_extern_c": true,
            "is_definition": true, "is_variadic": false, "return_ty": i32_j,
            "params": [
                {"name": "a", "ty": i32_j, "is_const": false},
                {"name": "b", "ty": i32_j, "is_const": false}
            ],
            "abi_witness": {
                "cc": "c", "param_passing": [di_j.clone(), di_j.clone()], "return_passing": di_j
            },
            "body_stmt": {"kind": "compound", "stmts": []}
        }]
    });
    let dump_sh = dir.0.join("fake-clang-dump");
    write_exec_stub(
        &dump_sh,
        &format!(
            "#!/bin/sh\nset -eu\nout=\n\
             for a in \"$@\"; do\n\
               case \"$a\" in --output=*) out=\"${{a#--output=}}\" ;; esac\n\
             done\n\
             printf '%s\\n' '{}' > \"$out\"\nexit 0\n",
            serde_json::to_string(&bundle).unwrap().replace('\'', "'\"'\"'")
        ),
    );

    let prefix = dir.0.join("lean-prefix");
    fs::create_dir_all(prefix.join("lib/lean")).unwrap();
    let lean_sh = dir.0.join("fake-lean");
    write_exec_stub(
        &lean_sh,
        &format!(
            "#!/bin/sh\nset -eu\nout=\nprev=\n\
             for a in \"$@\"; do\n\
               case \"$a\" in\n\
                 --print-prefix) printf '%s\\n' '{}'; exit 0 ;;\n\
                 --version) printf 'Lean (version 4.35.0)\\n'; exit 0 ;;\n\
               esac\n\
               if [ \"$prev\" = \"-o\" ]; then out=\"$a\"; fi\n\
               prev=\"$a\"\n\
             done\n\
             if [ -n \"$out\" ]; then\n\
               : > \"$out\"\n\
               exit 0\n\
             fi\n\
             printf 'ANNEAL_CPP_DIFF_CASE:c11_add_i32_defined:DONE:int:w32:signed:42:steps=1\\n'\n\
             exit 0\n",
            prefix.display()
        ),
    );

    let chmod_bin = env::split_paths(&env::var_os("PATH").unwrap_or_default())
        .map(|d| d.join("chmod"))
        .find(|p| p.is_file())
        .expect("chmod in PATH");
    let cc_ok = dir.0.join("fake-cc-ok");
    let cc_mismatch = dir.0.join("fake-cc-mismatch");
    let cc_template = |ret: i32| {
        format!(
            "#!/bin/sh\nset -eu\nout=\nprev=\n\
             for a in \"$@\"; do\n\
               if [ \"$prev\" = \"-o\" ]; then out=\"$a\"; fi\n\
               prev=\"$a\"\n\
             done\n\
             printf '#!/bin/sh\\nprintf \"ANNEAL_CPP_DIFF_RET:int:w32:signed:{ret}\\\\n\"\\n'\
               > \"$out\"\n\
             '{}' 755 \"$out\"\nexit 0\n",
            chmod_bin.display()
        )
    };
    write_exec_stub(&cc_ok, &cc_template(42));
    write_exec_stub(&cc_mismatch, &cc_template(99));

    let bad_lean = dir.0.join("bad-lean");
    write_exec_stub(&bad_lean, "#!/bin/sh\nexit 1\n");

    let bin = env!("CARGO_BIN_EXE_anneal-cpp-diff");
    let run_cli = |lean: &Path, cc: &Path, extra: &[&str]| {
        Command::new(bin)
            .env("PATH", "")
            .args(["--filter", "c11_add_i32_defined", "--json"])
            .arg("--repo-root")
            .arg(&root)
            .arg("--clang-dump")
            .arg(&dump_sh)
            .arg("--lean")
            .arg(lean)
            .arg("--cc")
            .arg(cc)
            .arg("--cxx")
            .arg(cc)
            .args(extra)
            .output()
            .unwrap()
    };

    // `--gcc` without `--gxx` (and empty `PATH`) omits `secondary_compiler`.
    let no_gxx = run_cli(&lean_sh, &cc_ok, &["--gcc", cc_ok.to_str().unwrap()]);
    assert!(no_gxx.status.success(), "stderr={}", String::from_utf8_lossy(&no_gxx.stderr));
    let v_no_gxx: Value = serde_json::from_slice(&no_gxx.stdout).unwrap();
    assert!(v_no_gxx.get("secondary_compiler").is_none(), "{v_no_gxx}");

    // Positive control: supplying both `--gcc` and `--gxx` enables `gcc-gxx`.
    let with_gxx = run_cli(
        &lean_sh,
        &cc_ok,
        &["--gcc", cc_ok.to_str().unwrap(), "--gxx", cc_ok.to_str().unwrap()],
    );
    assert!(with_gxx.status.success(), "stderr={}", String::from_utf8_lossy(&with_gxx.stderr));
    let v_gxx: Value = serde_json::from_slice(&with_gxx.stdout).unwrap();
    assert_eq!(v_gxx["secondary_compiler"], "gcc-gxx");

    // Fatal `run_suite` error returns exit 2, whereas oracle failure returns 1.
    let fatal = run_cli(&bad_lean, &cc_ok, &["--no-gcc"]);
    assert_eq!(fatal.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&fatal.stderr).contains("fatal error:"));

    let mis = run_cli(&lean_sh, &cc_mismatch, &["--no-gcc"]);
    assert_eq!(mis.status.code(), Some(1));
}
