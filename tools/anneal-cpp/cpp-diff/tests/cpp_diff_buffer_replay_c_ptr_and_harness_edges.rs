// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration tests for `anneal-cpp-diff` C pointer validation,
//! buffer alignment and verdict predicates, C11/C++20 buffer replay harness
//! generation, and CLI `--no-asan` sanitizer flag control.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_cpp_diff::{
    compiler_leg::render_harness,
    corpus::{Category, CorpusCase, Language, ReturnType},
    lean_driver::{compute_trusted_cache_key, TRUSTED_CACHE_STAMP_FILE, TRUSTED_CPP_MODULES},
    verdict::{
        validate_c_ptr_type, CaseExpectation, CppBufferArg, CppIntWidth, CppScalarValue, CppSign,
        Verdict, MAX_BUFFER_ALIGN,
    },
};

static NONCE: AtomicU64 = AtomicU64::new(0);

struct ScopedDir(PathBuf);

impl ScopedDir {
    fn new(tag: &str) -> Self {
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt as _;
            builder.mode(0o700);
        }
        let ns = SystemTime::now().duration_since(UNIX_EPOCH).map(|d| d.as_nanos()).unwrap_or(0);
        let pid = std::process::id();
        for _ in 0..16 {
            let seq = NONCE.fetch_add(1, Ordering::Relaxed);
            let dir = env::temp_dir().join(format!("cpp-diff-buf-{tag}-{pid}-{ns}-{seq}"));
            if builder.create(&dir).is_ok() {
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

#[cfg(unix)]
fn write_exec_script(dir: &Path, name: &str, body: &str) -> PathBuf {
    use std::os::unix::fs::PermissionsExt as _;
    let dest = dir.join(name);
    let seq = NONCE.fetch_add(1, Ordering::Relaxed);
    let stage = dir.join(format!(".{name}.tmp.{}.{seq}", std::process::id()));
    let content = format!("#!/bin/sh\nset -eu\n{body}\n");
    fs::write(&stage, content).expect("write staged script");
    fs::set_permissions(&stage, fs::Permissions::from_mode(0o755)).expect("chmod 0755");
    fs::rename(&stage, &dest).expect("atomic rename script");
    dest
}

fn buffer_case(language: Language, return_type: ReturnType, buf: CppBufferArg) -> CorpusCase {
    CorpusCase {
        id: "buf_replay_case".to_owned(),
        category: Category::PointersAndBounds,
        language,
        entry: "entry_buf".to_owned(),
        return_type,
        args: vec![CppScalarValue::buffer_arg(buf)],
        extra_flags: Vec::new(),
        expectation: CaseExpectation::Defined,
        expected_return: match return_type {
            ReturnType::Void => Some(CppScalarValue::Void),
            ReturnType::Bool => Some(CppScalarValue::bool_val(true)),
            ReturnType::U8 => Some(CppScalarValue::u8(1)),
            _ => None,
        },
        ubsan_detectable: false,
        expected_unsupported_stage: None,
        description: "buffer replay harness edge case".to_owned(),
        source: "void entry_buf(const uint8_t *p) { (void)p; }\n".to_owned(),
    }
}

#[test]
fn c_ptr_type_and_scalar_arg_validation_edges() {
    // Multi-segment C++ namespace paths require iterating past each `::`.
    validate_c_ptr_type("a::b::c *").expect("multi-segment namespace pointer type");
    validate_c_ptr_type("std::detail::node const *").expect("cv-qualified nested path");
    CppScalarValue::null_ptr("outer::inner::item *")
        .validate_arg()
        .expect("NullPtr validates multi-segment C++ type");

    // A digit-leading identifier immediately after `::` is malformed.
    let bad_ns = validate_c_ptr_type("ns::1bad *").unwrap_err();
    assert!(bad_ns.contains("malformed '::'"), "got {bad_ns}");
    assert!(CppScalarValue::null_ptr("ns::1bad *").validate_arg().is_err());

    // `Void`, `W128`, and malformed `NullPtr` are rejected as entry arguments.
    let void_err = CppScalarValue::Void.validate_arg().unwrap_err();
    assert!(void_err.contains("void"), "got {void_err}");

    let w128 =
        CppScalarValue::Int { width: CppIntWidth::W128, sign: CppSign::Unsigned, unsigned_bits: 1 };
    let w128_err = w128.validate_arg().unwrap_err();
    assert!(w128_err.contains("128-bit"), "got {w128_err}");

    let bad_null = CppScalarValue::null_ptr("int*; exit(1); *");
    assert!(bad_null.validate_arg().is_err());

    // `to_c_expr` trims whitespace around `NullPtr::c_type`.
    assert_eq!(
        CppScalarValue::null_ptr("  const int *  ").to_c_expr().expect("to_c_expr"),
        "((const int *)0)"
    );

    // `CorpusCase::validate` validates `NullPtr` arguments.
    let mut bad_case =
        buffer_case(Language::C11, ReturnType::Void, CppBufferArg::new("uint8_t *", vec![1u8]));
    bad_case.args = vec![CppScalarValue::null_ptr("not_a_ptr")];
    let case_err = bad_case.validate().unwrap_err();
    assert!(case_err.contains("arg 0"), "got {case_err}");
}

#[test]
fn buffer_arg_alignment_and_verdict_classification_edges() {
    // Mutable alignments below 16 clamp to 16, whereas 32 and 64 stay exact.
    assert_eq!(CppBufferArg::new("uint8_t *", vec![0u8; 16]).with_align(8).effective_align(), 16);
    assert_eq!(CppBufferArg::new("uint8_t *", vec![0u8; 32]).with_align(32).effective_align(), 32);
    assert_eq!(CppBufferArg::new("uint8_t *", vec![0u8; 64]).with_align(64).effective_align(), 64);
    let const_aligned = CppBufferArg::new("uint8_t *", vec![0u8; 8]).with_align(8).with_const(true);
    assert_eq!(const_aligned.effective_align(), 8);

    // `MAX_BUFFER_ALIGN` (4096) is inclusive and valid when length divides it.
    CppBufferArg::new("uint8_t *", vec![0u8; MAX_BUFFER_ALIGN])
        .with_align(MAX_BUFFER_ALIGN)
        .validate()
        .expect("MAX_BUFFER_ALIGN boundary");

    // `align == 16` uses `malloc`, so non-multiple lengths remain valid.
    CppBufferArg::new("uint8_t *", vec![1u8, 2, 3])
        .with_align(16)
        .validate()
        .expect("align 16 non-multiple len");
    assert!(CppBufferArg::new("uint8_t *", vec![1u8, 2, 3]).with_align(32).validate().is_err());

    // Only `StrictUbConfirmed` reports sanitizer-confirmed UB.
    assert!(!Verdict::DefinedMatch { value: CppScalarValue::i32(7) }.is_sanitizer_confirmed_ub());
    assert!(!Verdict::StrictUbModelOnly { detail: "ub".into() }.is_sanitizer_confirmed_ub());
    assert!(Verdict::StrictUbConfirmed { detail: "ub".into() }.is_sanitizer_confirmed_ub());
}

#[test]
fn c11_and_cpp20_buffer_replay_harness_edges() {
    // C11 over-aligned mutable buffer + `ReturnType::Void`.
    let c11_void = render_harness(&buffer_case(
        Language::C11,
        ReturnType::Void,
        CppBufferArg::new("const uint8_t *", vec![1u8; 32]).with_align(32),
    ))
    .expect("c11 void harness");
    assert!(c11_void.contains("aligned_alloc((size_t)32u, (size_t)32u)"), "{c11_void}");
    assert!(!c11_void.contains("std::aligned_alloc"), "{c11_void}");
    assert!(c11_void.contains("if (anneal_buf_0 == NULL) { return 2; }"), "{c11_void}");
    assert!(!c11_void.contains("nullptr"), "{c11_void}");
    assert!(c11_void.contains("memcpy(anneal_buf_0, anneal_buf_0_init,"), "{c11_void}");
    assert!(!c11_void.contains("std::memcpy"), "{c11_void}");
    let free_void_pos = c11_void.find("free(anneal_buf_0);").expect("void teardown free");
    let print_void_pos = c11_void.find("ANNEAL_CPP_DIFF_RET:void").expect("void printf");
    assert!(free_void_pos < print_void_pos, "{c11_void}");

    // C11 mutable buffer + `ReturnType::U8` emits `free` teardown before print.
    let c11_u8 = render_harness(&buffer_case(
        Language::C11,
        ReturnType::U8,
        CppBufferArg::new("const uint8_t *", vec![9u8]),
    ))
    .expect("c11 u8 harness");
    let free_u8_pos = c11_u8.find("free(anneal_buf_0);").expect("u8 teardown free");
    let print_u8_pos = c11_u8.find("ANNEAL_CPP_DIFF_RET:int:w8:unsigned").expect("u8 printf");
    assert!(free_u8_pos < print_u8_pos, "{c11_u8}");

    // C11 mutable buffer + `ReturnType::Bool` emits `free` teardown.
    let c11_bool = render_harness(&buffer_case(
        Language::C11,
        ReturnType::Bool,
        CppBufferArg::new("const uint8_t *", vec![1u8]),
    ))
    .expect("c11 bool harness");
    let free_bool_pos = c11_bool.find("free(anneal_buf_0);").expect("bool teardown free");
    let print_bool_pos = c11_bool.find("ANNEAL_CPP_DIFF_RET:bool").expect("bool printf");
    assert!(free_bool_pos < print_bool_pos, "{c11_bool}");

    // C++20 uses `std::malloc`, `nullptr`, `std::memcpy`, and `std::free`.
    let cpp20_void = render_harness(&buffer_case(
        Language::Cpp20,
        ReturnType::Void,
        CppBufferArg::new("const uint8_t *", vec![3u8]),
    ))
    .expect("cpp20 void harness");
    assert!(cpp20_void.contains("std::malloc((std::size_t)1u)"), "{cpp20_void}");
    assert!(cpp20_void.contains("if (anneal_buf_0 == nullptr) { return 2; }"), "{cpp20_void}");
    assert!(cpp20_void.contains("std::memcpy(anneal_buf_0, anneal_buf_0_init,"), "{cpp20_void}");
    assert!(cpp20_void.contains("std::free(anneal_buf_0);"), "{cpp20_void}");
}

#[cfg(unix)]
#[test]
fn cli_no_asan_omits_sanitizer_flags() {
    let root = ScopedDir::new("cli-no-asan");
    let repo = root.path().join("repo");
    let cache = root.path().join("lean_cache");
    let tools = root.path().join("tools");
    let tmpdir = root.path().join("tmp");
    let log_no_asan = root.path().join("cc_no_asan.log");
    let log_with_asan = root.path().join("cc_with_asan.log");
    fs::create_dir_all(&tools).expect("mkdir tools");
    fs::create_dir_all(&tmpdir).expect("mkdir tmp");

    let lean_root = repo.join("trusted/lean");
    fs::create_dir_all(&lean_root).expect("mkdir lean_root");
    fs::write(lean_root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").expect("toolchain");
    for module in TRUSTED_CPP_MODULES {
        let rel = module.replace('.', "/");
        let src = lean_root.join(format!("{rel}.lean"));
        let olean = cache.join(format!("{rel}.olean"));
        fs::create_dir_all(src.parent().expect("src parent")).expect("mkdir src");
        fs::create_dir_all(olean.parent().expect("olean parent")).expect("mkdir olean");
        fs::write(&src, format!("-- {module}\n")).expect("write module");
        fs::write(&olean, b"fake-olean").expect("write olean");
    }
    let key = compute_trusted_cache_key(&repo, "Lean (version 4.35.0)").expect("cache key");
    fs::write(cache.join(TRUSTED_CACHE_STAMP_FILE), format!("{key}\n")).expect("write stamp");

    let dump_json = sample_bundle_json();
    let dump_bin = write_exec_script(
        &tools,
        "clang-dump",
        &format!(
            "out=''\n\
             for a in \"$@\"; do\n\
               case \"$a\" in --output=*) out=\"${{a#--output=}}\" ;; esac\n\
             done\n\
             printf '%s' '{dump_json}' > \"$out\""
        ),
    );
    let prefix = root.path().join("lean_prefix");
    fs::create_dir_all(prefix.join("lib/lean")).expect("mkdir prefix");
    let lean_out = "ANNEAL_CPP_DIFF_CASE:c11_add_i32_defined:DONE:int:w32:signed:42:steps=1";
    let lean_bin = write_exec_script(
        &tools,
        "lean",
        &format!(
            "case \"$1\" in\n\
               --print-prefix) echo '{}' ;;\n\
               --version) echo 'Lean (version 4.35.0)' ;;\n\
               *) echo '{lean_out}' ;;\n\
             esac",
            prefix.display()
        ),
    );
    let cc_bin = write_exec_script(
        &tools,
        "cc",
        "printf '%s\\n' \"$@\" >> \"$CC_ARGS_LOG\"\n\
         out=''; prev=''\n\
         for a in \"$@\"; do [ \"$prev\" = '-o' ] && out=\"$a\"; prev=\"$a\"; done\n\
         printf '#!/bin/sh\\necho \"ANNEAL_CPP_DIFF_RET:int:w32:signed:42\"\\n' > \"$out\"\n\
         chmod +x \"$out\"",
    );

    let bin = env!("CARGO_BIN_EXE_anneal-cpp-diff");
    let invoke = |log: &Path, no_asan: bool| {
        let mut cmd = Command::new(bin);
        cmd.env("TMPDIR", &tmpdir).env("CC_ARGS_LOG", log).args([
            "--repo-root",
            repo.to_str().expect("utf8"),
            "--clang-dump",
            dump_bin.to_str().expect("utf8"),
            "--lean",
            lean_bin.to_str().expect("utf8"),
            "--lean-cache-dir",
            cache.to_str().expect("utf8"),
            "--cc",
            cc_bin.to_str().expect("utf8"),
            "--cxx",
            cc_bin.to_str().expect("utf8"),
            "--no-gcc",
            "--filter",
            "c11_add_i32_defined",
            "--json",
        ]);
        if no_asan {
            cmd.arg("--no-asan");
        }
        let out = cmd.output().expect("run anneal-cpp-diff");
        assert!(
            out.status.success(),
            "status={:?}\nstdout={}\nstderr={}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
    };

    invoke(&log_no_asan, true);
    let no_asan_args = fs::read_to_string(&log_no_asan).expect("read log_no_asan");
    assert!(
        no_asan_args.contains("-fsanitize=undefined\n") && !no_asan_args.contains("address"),
        "expected --no-asan to omit ASan flag while keeping UBSan, got:\n{no_asan_args}"
    );

    invoke(&log_with_asan, false);
    let with_asan_args = fs::read_to_string(&log_with_asan).expect("read log_with_asan");
    assert!(
        with_asan_args.contains("-fsanitize=undefined,address"),
        "expected default invocation to pass UBSan+ASan flags, got:\n{with_asan_args}"
    );
}

#[cfg(unix)]
fn sample_bundle_json() -> String {
    let i32_t =
        serde_json::json!({"kind": "int", "bits": 32, "signed": true, "is_char_like": false});
    let dp = serde_json::json!({"kind": "direct_int", "bits": 32});
    let ret = serde_json::json!({
        "kind": "return",
        "expr": {
            "kind": "int_lit", "value_str": "42", "bits": 32,
            "signed": true, "ty": i32_t, "value_category": "prvalue"
        }
    });
    serde_json::json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu", "tu_main_file": "c.c",
        "lang_policy": {
            "pointer_width_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "iso_ub", "fast_math": false, "exceptions_enabled": false,
            "little_endian": true, "is_cplusplus": false, "lang_standard": "c11"
        },
        "records": [],
        "functions": [{
            "symbol": "add_i32", "unmangled_name": "add_i32", "is_extern_c": true,
            "is_definition": true, "is_variadic": false, "return_ty": i32_t,
            "params": [
                {"name": "a", "ty": i32_t, "is_const": false},
                {"name": "b", "ty": i32_t, "is_const": false}
            ],
            "abi_witness": {"cc": "c", "param_passing": [dp, dp], "return_passing": dp},
            "body_stmt": {"kind": "compound", "stmts": [ret]}
        }]
    })
    .to_string()
}
