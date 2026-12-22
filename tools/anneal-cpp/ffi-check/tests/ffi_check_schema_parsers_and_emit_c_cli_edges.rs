// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI routing (`--emit-c-asserts`, `--map`, exit codes) and strict schema
//! parser edge tests for `anneal-ffi-check`.

#![forbid(unsafe_code)]

use std::{
    fs::{self, DirBuilder},
    io::ErrorKind,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

use anneal_ffi_check::{
    cpp_bundle::{parse_cpp_bundle, CppType},
    report::ParseError,
    rust_desc::{parse_rust_descriptor_json, RustType},
};
use serde_json::{json, Value};

static NONCE: AtomicU64 = AtomicU64::new(0);

struct ExclusiveTmpDir(PathBuf);

impl ExclusiveTmpDir {
    fn new() -> Self {
        let (base, pid) = (std::env::temp_dir(), std::process::id());
        for _ in 0..32 {
            let ns = SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |d| d.as_nanos());
            let seq = NONCE.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("ffi_chk_edges_{pid}_{ns}_{seq}"));
            let mut db = DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                db.mode(0o700);
            }
            match db.create(&path) {
                Ok(()) => return Self(path),
                Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
                Err(e) => panic!("mkdir {}: {e}", path.display()),
            }
        }
        panic!("exhausted temp dir retries");
    }

    fn write(&self, name: &str, body: &str) -> PathBuf {
        let p = self.0.join(name);
        fs::write(&p, body).unwrap_or_else(|e| panic!("write {}: {e}", p.display()));
        p
    }
}

impl Drop for ExclusiveTmpDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_bin(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-ffi-check")).args(args).output().expect("spawn")
}

fn assert_cli_err(args: &[&str], code: i32, stderr_sub: &str) {
    let out = run_bin(args);
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(code), "args={args:?} stderr={err}");
    assert!(err.contains(stderr_sub), "missing `{stderr_sub}` in stderr: {err}");
}

type Mutator = fn(&mut Value);

fn check_schema_cases(base: &Value, cases: &[(Mutator, &str)], is_rust: bool) {
    for &(mutate, sub) in cases {
        let mut bad = base.clone();
        mutate(&mut bad);
        let res = if is_rust {
            parse_rust_descriptor_json(&bad.to_string()).map(|_| ())
        } else {
            parse_cpp_bundle(&bad.to_string()).map(|_| ())
        };
        match res {
            Err(ParseError::Schema(m)) => assert!(m.contains(sub), "want `{sub}`, got `{m}`"),
            other => panic!("expected Schema({sub}), got {other:?}"),
        }
    }
}

fn cpp_point_bundle() -> Value {
    let i32_t = json!({ "kind": "int", "bits": 32, "signed": true, "is_char_like": false });
    json!({
        "schema_version": 1, "tu_main_file": "pt.c",
        "target_triple": "x86_64-unknown-linux-gnu",
        "lang_policy": {
            "is_cplusplus": false, "lang_standard": "c11", "pointer_width_bits": 64,
            "c_long_bits": 64, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "ub", "exceptions_enabled": false, "fast_math": false,
            "little_endian": true
        },
        "records": [{
            "id": "struct.Point", "name": "Point", "is_union": false,
            "size_bytes": 8, "align_bytes": 4,
            "fields": [
                { "name": "x", "offset_bits": 0, "is_const": false, "ty": i32_t },
                { "name": "y", "offset_bits": 32, "is_const": false, "ty": i32_t }
            ]
        }],
        "functions": []
    })
}

fn rust_point_desc(repr: &str, cpp_record: &str) -> Value {
    let i32_t = json!({ "kind": "int", "bits": 32, "signed": true });
    json!({
        "schema_version": 1, "target_triple": "x86_64-unknown-linux-gnu",
        "pointer_width_bits": 64, "c_char_is_signed": true, "c_long_bits": 64,
        "records": [{
            "rust_name": "RustPt", "cpp_record": cpp_record, "repr": repr,
            "size_bytes": 8, "align_bytes": 4,
            "fields": [
                { "name": "x", "offset_bytes": 0, "ty": i32_t },
                { "name": "y", "offset_bytes": 4, "ty": i32_t }
            ]
        }],
        "enums": [], "functions": []
    })
}

#[test]
fn cli_flag_validation_map_errors_and_help() {
    for flag in ["-h", "--help"] {
        let out = run_bin(&[flag]);
        assert_eq!(out.status.code(), Some(0));
        assert!(String::from_utf8_lossy(&out.stdout).contains("usage: anneal-ffi-check"));
    }

    let flags = ["--cpp-bundle", "--rust-ffi", "--rust-type-sizes", "--map", "--format"];
    let flags2 = ["--emit-lean", "--lean-namespace", "--emit-c-asserts"];
    for flag in flags.into_iter().chain(flags2) {
        assert_cli_err(&[flag], 1, &format!("missing value for {flag}"));
    }

    for (args, needle) in [
        (&["--map", "no_equals"][..], "expected RUST_NAME=CPP_RECORD"),
        (&["--map", "Key="][..], "empty name in mapping"),
        (&["--map", "=Val"][..], "empty name in mapping"),
        (&["--map", "A=B", "--map", "A=C"][..], "duplicate --map entry for `A`"),
        (&["--format", "yaml"][..], "unknown --format `yaml`"),
        (&["--bogus"][..], "unexpected argument `--bogus`"),
        (&["--rust-ffi", "x.json"][..], "missing --cpp-bundle"),
    ] {
        assert_cli_err(args, 1, needle);
    }

    let tmp = ExclusiveTmpDir::new();
    let cpp = tmp.write("cpp.json", &cpp_point_bundle().to_string());
    let cs = cpp.to_str().unwrap();
    let missing = tmp.0.join("does_not_exist.json");
    let ms = missing.to_str().unwrap();
    assert_cli_err(&["--cpp-bundle", cs], 1, "provide --rust-ffi and/or --rust-type-sizes");
    assert_cli_err(&["--cpp-bundle", ms, "--rust-ffi", ms], 1, "cannot read");
    assert_cli_err(&["--cpp-bundle", cs, "--rust-ffi", ms], 1, "cannot read");
    assert_cli_err(&["--cpp-bundle", cs, "--rust-type-sizes", ms], 1, "cannot read");
    let ok_r = tmp.write("ok.json", &rust_point_desc("C", "struct.Point").to_string());
    let bad_c = tmp.write("bad.json", "{");
    assert_cli_err(
        &["--cpp-bundle", bad_c.to_str().unwrap(), "--rust-ffi", ok_r.to_str().unwrap()],
        1,
        "JSON parse error",
    );
    let bad_r = tmp.write("r_bad.json", "{");
    assert_cli_err(
        &["--cpp-bundle", cs, "--rust-ffi", bad_r.to_str().unwrap()],
        1,
        "JSON parse error",
    );
}

#[test]
fn cli_emit_c_asserts_stdout_routing_and_exit_precedence() {
    let tmp = ExclusiveTmpDir::new();
    let cpp = tmp.write("cpp.json", &cpp_point_bundle().to_string());
    let ok_r = tmp.write("ok.json", &rust_point_desc("C", "struct.Point").to_string());
    let bad_r = tmp.write("bad.json", &rust_point_desc("Rust", "struct.Point").to_string());
    let pts = [
        "print-type-size type: `RustPt`: 8 bytes, alignment: 4 bytes",
        "print-type-size     field `.x`: 4 bytes, offset: 0 bytes",
        "print-type-size     field `.y`: 4 bytes, offset: 4 bytes",
    ]
    .join("\n");
    let sizes = tmp.write("sizes.txt", &pts);
    let (cs, os) = (cpp.to_str().unwrap(), ok_r.to_str().unwrap());
    let (bs, ss) = (bad_r.to_str().unwrap(), sizes.to_str().unwrap());

    // `--emit-c-asserts -` writes C to stdout and human report to stderr.
    let ah = ["--cpp-bundle", cs, "--rust-ffi", os, "--format", "human", "--emit-c-asserts", "-"];
    let oh = run_bin(&ah);
    assert_eq!(oh.status.code(), Some(0));
    let (ho, he) = (String::from_utf8_lossy(&oh.stdout), String::from_utf8_lossy(&oh.stderr));
    assert!(ho.contains("sizeof(struct Point) == 8") && !ho.contains("PASS"), "out={ho}");
    assert!(he.contains("PASS") && !he.contains("sizeof("), "err={he}");

    // JSON + `--emit-c-asserts -` puts JSON on stderr and header on stdout.
    let aj = ["--cpp-bundle", cs, "--rust-ffi", os, "--format", "json", "--emit-c-asserts", "-"];
    let oj = run_bin(&aj);
    assert_eq!(oj.status.code(), Some(0));
    let (jo, je) = (String::from_utf8_lossy(&oj.stdout), String::from_utf8_lossy(&oj.stderr));
    assert!(jo.contains("ANNEAL_ALIGNOF(struct Point) == 4"), "out={jo}");
    assert_eq!(serde_json::from_str::<Value>(&je).expect("json stderr")["ok"], json!(true));

    // Normal `--format json` puts JSON on stdout with empty stderr.
    let ostd = run_bin(&["--cpp-bundle", cs, "--rust-ffi", os, "--format", "json"]);
    assert_eq!(ostd.status.code(), Some(0));
    assert!(ostd.stderr.is_empty());
    assert_eq!(serde_json::from_slice::<Value>(&ostd.stdout).expect("stdout")["ok"], json!(true));

    // `--lean-namespace` + `--emit-lean -` writes Lean to stdout.
    let a1 = ["--cpp-bundle", cs, "--rust-ffi", os, "--lean-namespace", "Custom.Ffi"];
    let ole = run_bin(&[a1[0], a1[1], a1[2], a1[3], a1[4], a1[5], "--emit-lean", "-"]);
    assert_eq!(ole.status.code(), Some(0), "err={}", String::from_utf8_lossy(&ole.stderr));
    assert!(String::from_utf8_lossy(&ole.stdout).contains("namespace Custom.Ffi"));
    assert!(String::from_utf8_lossy(&ole.stderr).contains("PASS"));

    // `--map` rejects `--rust-ffi` pairing and binds records in size-only mode.
    assert_cli_err(
        &["--cpp-bundle", cs, "--rust-ffi", os, "--map", "A=B"],
        1,
        "cannot be combined",
    );
    let ots =
        run_bin(&["--cpp-bundle", cs, "--rust-type-sizes", ss, "--map", "RustPt=struct.Point"]);
    assert_eq!(ots.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&ots.stdout).contains("record:RustPt<->struct.Point"));

    // Exit 2 happens BEFORE creating outputs; directory targets fail 1.
    let (nc, nl) = (tmp.0.join("never.h"), tmp.0.join("never.lean"));
    let (ncs, nls) = (nc.to_str().unwrap(), nl.to_str().unwrap());
    let ofail = run_bin(&[
        "--cpp-bundle",
        cs,
        "--rust-ffi",
        bs,
        "--emit-c-asserts",
        ncs,
        "--emit-lean",
        nls,
    ]);
    assert_eq!(ofail.status.code(), Some(2));
    assert!(!nc.exists() && !nl.exists(), "must not emit on FFI failure");

    let ds = tmp.0.to_str().unwrap();
    assert_cli_err(
        &["--cpp-bundle", cs, "--rust-ffi", os, "--emit-c-asserts", ds],
        1,
        "cannot write",
    );
    assert_cli_err(&["--cpp-bundle", cs, "--rust-ffi", os, "--emit-lean", ds], 1, "cannot write");
}

#[test]
fn rust_descriptor_offset_padding_variadic_and_type_edges() {
    let mut good = rust_point_desc("C", "struct.Point");
    let pad_t = json!({ "kind": "maybe_uninit_bytes", "len": 4 });
    let ptr_j = json!({
        "kind": "ptr", "pointee": { "kind": "unit" }, "is_const": true, "non_null": true
    });
    good["records"][0]["fields"] = json!([
        { "name": "f0", "offset_bytes": 2, "offset_bits": 16, "ty": { "kind": "c_long" } },
        { "name": "pad", "offset_bytes": 4, "size_bytes": 4, "ty": pad_t }
    ]);
    good["functions"] = json!([{
        "rust_name": "fn_v", "is_variadic": true, "abi": "C", "return_ty": { "kind": "unit" },
        "params": [{ "name": "p", "ty": ptr_j }]
    }]);
    let d = parse_rust_descriptor_json(&good.to_string()).expect("valid rust desc");
    assert_eq!(d.records[0].fields[0].offset_bits, 16);
    assert_eq!(d.records[0].fields[0].ty, Some(RustType::CLong));
    assert!(d.records[0].fields[1].is_padding);
    assert_eq!((d.functions[0].cpp_symbol.as_str(), d.functions[0].is_variadic), ("fn_v", true));
    let ptr_t = RustType::Ptr { pointee: Box::new(RustType::Void), is_const: true, non_null: true };
    assert_eq!(d.functions[0].params[0].ty, ptr_t);

    let cases: &[(Mutator, &str)] = &[
        (|v| v["records"][0]["fields"][0]["offset_bits"] = json!(8), "conflicting offset_bytes"),
        (
            |v| {
                let f = v["records"][0]["fields"][0].as_object_mut().unwrap();
                f.insert("offset_bytes".into(), json!(u64::MAX));
                f.remove("offset_bits");
            },
            "offset_bytes overflow",
        ),
        (
            |v| v["records"][0]["fields"][0]["offset_bytes"] = json!(u64::MAX),
            "offset_bytes overflow",
        ),
        (
            |v| {
                let f = v["records"][0]["fields"][1].as_object_mut().unwrap();
                f.insert("offset_bits".into(), json!(4));
                f.remove("offset_bytes");
            },
            "must be byte-aligned",
        ),
        (|v| v["records"][0]["fields"][1]["size_bytes"] = json!(2), "disagrees with size_bytes"),
        (|v| v["functions"][0]["abi_witness"] = json!(123), "abi_witness: expected JSON object"),
        (
            |v| v["functions"][0]["abi_witness"] = json!({ "param_passing": [] }),
            "missing required `return_passing`",
        ),
        (
            |v| {
                v["functions"][0]["abi_witness"] = json!({ "return_passing": { "kind": "ignore" } })
            },
            "missing required `param_passing`",
        ),
        (
            |v| {
                let aw = json!({ "return_passing": { "kind": "ignore" }, "param_passing": {} });
                v["functions"][0]["abi_witness"] = aw;
            },
            "abi_witness: field `param_passing` must be an array",
        ),
    ];
    check_schema_cases(&good, cases, true);
}

#[test]
fn cpp_bundle_cxx_record_bases_ptr_flags_and_null_opt_fields() {
    let mut b = cpp_point_bundle();
    let rec = b["records"][0].as_object_mut().unwrap();
    rec.insert("is_cxx_record".into(), json!(true));
    rec.insert("is_polymorphic".into(), json!(false));
    rec.insert("is_trivially_copyable".into(), json!(true));
    rec.insert("has_non_trivial_dtor".into(), json!(false));
    b["records"][0]["fields"][0]["ty"] = json!({
        "kind": "ptr", "pointee": { "kind": "void" },
        "is_const": true, "is_restrict": false, "may_alias": true
    });
    b["enums"] = json!([{
        "id": null, "name": "E", "qualified_name": null, "bits": 32, "signed": false,
        "is_fixed": null, "is_scoped": null, "enumerators": null
    }]);
    let parsed = parse_cpp_bundle(&b.to_string()).expect("valid cxx bundle");
    assert_eq!(parsed.enums[0].id, None);
    let cp_t = CppType::Ptr {
        pointee: Box::new(CppType::Void),
        is_const: true,
        is_restrict: false,
        may_alias: true,
    };
    assert_eq!(parsed.records[0].fields[0].ty, cp_t);

    let bad_cases: &[(Mutator, &str)] = &[
        (
            |v| {
                v["records"][0].as_object_mut().unwrap().remove("is_trivially_copyable");
            },
            "missing required `is_trivially_copyable`",
        ),
        (
            |v| {
                v["records"][0].as_object_mut().unwrap().remove("has_non_trivial_dtor");
            },
            "missing required `has_non_trivial_dtor`",
        ),
        (
            |v| v["records"][0]["bases"] = json!([{ "record_id": "B" }]),
            "missing required `is_virtual`",
        ),
        (
            |v| v["records"][0]["bases"] = json!([{ "is_virtual": false }]),
            "missing required `record_id`",
        ),
        (
            |v| v["records"][0]["fields"][0]["ty"]["is_restrict"] = json!("no"),
            "field `is_restrict` must be a bool",
        ),
        (|v| v["records"][0]["size_bytes"] = json!(-5), "non-negative integer"),
    ];
    check_schema_cases(&b, bad_cases, false);
}
