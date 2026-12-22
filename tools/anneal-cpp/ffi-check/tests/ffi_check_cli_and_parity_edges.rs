// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::BTreeMap,
    ffi::OsStr,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_ffi_check::{
    verify_ffi_inputs, CheckReport, Diagnostic, DiagnosticCategory, DiagnosticCode, PaddingKind,
    PaddingRegionReport, PaddingResolution, ParseError,
};
use serde_json::Value;

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "anneal-ffi-check-edges-{tag}-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir_all(&dir).unwrap();
        Scratch(dir)
    }

    fn write(&self, name: &str, body: &str) -> PathBuf {
        let p = self.0.join(name);
        std::fs::write(&p, body).unwrap();
        p
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run_cli<I: IntoIterator<Item = S>, S: AsRef<OsStr>>(args: I) -> Output {
    Command::new(env!("CARGO_BIN_EXE_anneal-ffi-check")).args(args).output().unwrap()
}

fn out_str(b: &[u8]) -> &str {
    std::str::from_utf8(b).unwrap()
}

fn cpp_bundle_json() -> &'static str {
    r#"{
  "schema_version": 1,
  "tu_main_file": "cli.c",
  "target_triple": "x86_64-unknown-linux-gnu",
  "lang_policy": {
    "char_is_signed": true, "exceptions_enabled": false, "fast_math": false,
    "is_cplusplus": false, "lang_standard": "c11", "pointer_width_bits": 64,
    "signed_overflow": "iso_ub", "strict_aliasing": true
  },
  "records": [{
    "id": "struct.Point", "name": "Point", "is_union": false,
    "size_bytes": 8, "align_bytes": 4,
    "fields": [
      {"name":"x","offset_bits":0,"bit_width":null,"is_const":false,
       "ty":{"kind":"int","bits":32,"signed":true,"is_char_like":false}},
      {"name":"y","offset_bits":32,"bit_width":null,"is_const":false,
       "ty":{"kind":"int","bits":32,"signed":true,"is_char_like":false}}
    ]
  }],
  "functions": []
}"#
}

fn rust_ffi_json(repr: &str, size_bytes: u64) -> String {
    format!(
        r#"{{
  "schema_version": 1,
  "target_triple": "x86_64-unknown-linux-gnu",
  "pointer_width_bits": 64,
  "c_char_is_signed": true,
  "records": [{{
    "rust_name": "Point",
    "cpp_record": "struct.Point",
    "repr": "{repr}",
    "size_bytes": {size_bytes},
    "align_bytes": 4,
    "fields": [
      {{"name":"x","offset_bytes":0,"size_bytes":4,"ty":{{"kind":"int","bits":32,"signed":true}}}},
      {{"name":"y","offset_bytes":4,"size_bytes":4,"ty":{{"kind":"int","bits":32,"signed":true}}}}
    ]
  }}]
}}"#
    )
}

fn type_sizes_txt(y_bytes: u64) -> String {
    format!(
        "print-type-size type: `Point`: {} bytes, alignment: 4 bytes\n\
         print-type-size     field `.x`: 4 bytes, alignment: 4 bytes\n\
         print-type-size     field `.y`: {y_bytes} bytes, alignment: 4 bytes\n",
        4 + y_bytes
    )
}

#[test]
fn cli_help_flags_map_validation_and_io_errors() {
    let dir = Scratch::new("cli-errs");
    let cpp_p = dir.write("cpp.json", cpp_bundle_json());
    let ok_p = dir.write("ok.json", &rust_ffi_json("C", 8));
    let bad_p = dir.write("bad.json", "{nope");
    let (cpp, ok, bad) = (cpp_p.to_str().unwrap(), ok_p.to_str().unwrap(), bad_p.to_str().unwrap());

    for flag in ["-h", "--help"] {
        let out = run_cli([flag]);
        assert!(out.status.success() && out.stderr.is_empty());
        assert!(out_str(&out.stdout).contains("usage: anneal-ffi-check"));
    }

    let empty_out = run_cli::<_, &str>([]);
    assert_eq!(empty_out.status.code(), Some(1));
    assert!(out_str(&empty_out.stderr).contains("missing --cpp-bundle"));

    for flag in [
        "--cpp-bundle",
        "--rust-ffi",
        "--rust-type-sizes",
        "--map",
        "--format",
        "--emit-lean",
        "--lean-namespace",
    ] {
        let out = run_cli([flag]);
        assert_eq!(out.status.code(), Some(1), "{flag}");
        assert!(out_str(&out.stderr).contains(&format!("missing value for {flag}")));
    }

    for (args, needle) in [
        (&["--map", "no_eq"][..], "expected RUST_NAME=CPP_RECORD"),
        (&["--map", "=struct.Point"], "empty name"),
        (&["--map", "Point="], "empty name"),
        (&["--map", "Point=struct.Point", "--map", "Point=struct.Other"], "duplicate --map"),
        (&["--format", "xml"], "unknown --format"),
        (&["bogus"], "unexpected argument"),
        (&["--cpp-bundle", cpp], "provide --rust-ffi and/or --rust-type-sizes"),
        (&["--cpp-bundle", "/nonexistent/c.json", "--rust-ffi", ok], "cannot read"),
        (&["--cpp-bundle", cpp, "--rust-ffi", "/nonexistent/r.json"], "cannot read"),
        (&["--cpp-bundle", cpp, "--rust-type-sizes", "/nonexistent/t.txt"], "cannot read"),
        (&["--cpp-bundle", cpp, "--rust-ffi", dir.0.to_str().unwrap()], "cannot read"),
        (&["--cpp-bundle", bad, "--rust-ffi", ok], "JSON parse error"),
        (&["--cpp-bundle", cpp, "--rust-ffi", bad], "JSON parse error"),
        (
            &["--cpp-bundle", cpp, "--rust-ffi", ok, "--map", "Point=struct.Point"],
            "cannot be combined",
        ),
    ] {
        let out = run_cli(args);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {}", out_str(&out.stderr));
        assert!(out_str(&out.stderr).contains(needle), "{args:?}: {}", out_str(&out.stderr));
    }

    let bad_ts = dir.write("bad_ts.txt", "print-type-size type: `X`: not_a_num bytes");
    let ts_err = run_cli(["--cpp-bundle", cpp, "--rust-type-sizes", bad_ts.to_str().unwrap()]);
    assert!(
        ts_err.status.code() == Some(1) && out_str(&ts_err.stderr).contains("print-type-sizes")
    );

    // Standalone `--rust-type-sizes` + non-auto `--map` hits `ReprNotC`.
    let ts_rs = dir.write("sizes_rs.txt", &type_sizes_txt(4).replace("`Point`", "`PointRs`"));
    let sa = run_cli([
        "--cpp-bundle",
        cpp,
        "--rust-type-sizes",
        ts_rs.to_str().unwrap(),
        "--map",
        "PointRs=struct.Point",
    ]);
    let so = out_str(&sa.stdout);
    assert_eq!(sa.status.code(), Some(2));
    assert!(so.contains("(ReprNotC) record:PointRs<->struct.Point"), "{so}");
    assert!(so.contains("repr `unattested(print-type-sizes)`"), "{so}");
}

#[test]
fn cli_parity_pass_violation_human_json_and_cross_check() {
    let dir = Scratch::new("parity");
    let cpp_p = dir.write("cpp.json", cpp_bundle_json());
    let ok_p = dir.write("ok.json", &rust_ffi_json("C", 8));
    let bad_p = dir.write("bad_repr.json", &rust_ffi_json("Rust", 12));
    let ts_ok_p = dir.write("ts_ok.txt", &type_sizes_txt(4));
    let ts_bad_p = dir.write("ts_bad.txt", &type_sizes_txt(8));
    let (cpp, ok, bad) = (cpp_p.to_str().unwrap(), ok_p.to_str().unwrap(), bad_p.to_str().unwrap());
    let (ts_ok, ts_bad) = (ts_ok_p.to_str().unwrap(), ts_bad_p.to_str().unwrap());

    let h_pass = run_cli(["--cpp-bundle", cpp, "--rust-ffi", ok, "--rust-type-sizes", ts_ok]);
    assert!(h_pass.status.success() && h_pass.stderr.is_empty());
    let hs = out_str(&h_pass.stdout);
    assert!(hs.contains("PASS (target=x86_64-unknown-linux-gnu, records=1, enums=0"));
    assert!(hs.contains("functions=0, violations=0)"));

    let j_pass = run_cli([
        "--cpp-bundle",
        cpp,
        "--rust-ffi",
        ok,
        "--rust-type-sizes",
        ts_ok,
        "--format",
        "json",
    ]);
    assert!(j_pass.status.success() && j_pass.stderr.is_empty());
    let jv: Value = serde_json::from_str(out_str(&j_pass.stdout)).unwrap();
    assert_eq!(jv["schema_version"], 1);
    assert_eq!(jv["ok"], true);
    assert_eq!(jv["records_checked"], 1);
    assert_eq!(jv["diagnostics"].as_array().unwrap().len(), 0);

    let h_fail = run_cli(["--cpp-bundle", cpp, "--rust-ffi", bad]);
    assert_eq!(h_fail.status.code(), Some(2));
    let hfs = out_str(&h_fail.stdout);
    assert!(hfs.contains("FAIL (") && hfs.contains("violations=2)"));
    assert!(hfs.contains("error[1] (ReprNotC)") && hfs.contains("error[2] (SizeMismatch)"));
    assert!(hfs.contains("  fix:"));

    let j_fail = run_cli(["--cpp-bundle", cpp, "--rust-ffi", bad, "--format", "json"]);
    assert_eq!(j_fail.status.code(), Some(2));
    let jfv: Value = serde_json::from_str(out_str(&j_fail.stdout)).unwrap();
    assert_eq!(jfv["ok"], false);
    assert_eq!(jfv["diagnostics"][0]["code"], "REPR_NOT_C");
    assert_eq!(jfv["diagnostics"][1]["code"], "SIZE_MISMATCH");

    let cross_fail = run_cli(["--cpp-bundle", cpp, "--rust-ffi", ok, "--rust-type-sizes", ts_bad]);
    assert_eq!(cross_fail.status.code(), Some(2));
    assert!(out_str(&cross_fail.stdout).contains("PrintTypeSizesMismatch"));
}

#[test]
fn cli_emit_lean_stdout_file_namespace_and_violation_refusal() {
    let dir = Scratch::new("lean");
    let cpp_p = dir.write("cpp.json", cpp_bundle_json());
    let ok_p = dir.write("ok.json", &rust_ffi_json("C", 8));
    let bad_p = dir.write("bad.json", &rust_ffi_json("Rust", 8));
    let (cpp, ok, bad) = (cpp_p.to_str().unwrap(), ok_p.to_str().unwrap(), bad_p.to_str().unwrap());

    let run_r = |r: &str, extra: &[&str]| {
        let mut a = vec!["--cpp-bundle", cpp, "--rust-ffi", r];
        a.extend_from_slice(extra);
        run_cli(a)
    };

    // `--emit-lean -` routes human or json report to stderr and Lean to stdout.
    for (fmt, err_needle) in [("human", "anneal-ffi-check: PASS"), ("json", "\"ok\": true")] {
        let out = run_r(ok, &["--format", fmt, "--emit-lean", "-", "--lean-namespace", "My.P_1"]);
        assert!(out.status.success(), "{}", out_str(&out.stderr));
        let (so, se) = (out_str(&out.stdout), out_str(&out.stderr));
        assert!(so.contains("namespace My.P_1") && so.contains("end My.P_1"));
        assert!(so.contains("theorem Point_layout_parity") && se.contains(err_needle));
    }

    let def_out = run_r(ok, &["--emit-lean", "-"]);
    assert!(def_out.status.success(), "{}", out_str(&def_out.stderr));
    let dso = out_str(&def_out.stdout);
    let (ns_head, ns_tail) = ("namespace Anneal.FfiParity\n", "end Anneal.FfiParity\n");
    assert!(dso.contains(ns_head) && dso.contains(ns_tail), "{dso}");

    let lean_file = dir.0.join("out.lean");
    let out_f = run_r(ok, &["--emit-lean", lean_file.to_str().unwrap(), "--lean-namespace", "Mod"]);
    assert!(out_f.status.success() && out_f.stderr.is_empty());
    assert!(out_str(&out_f.stdout).contains("anneal-ffi-check: PASS"));
    let lean_txt = std::fs::read_to_string(&lean_file).unwrap();
    assert!(lean_txt.contains("namespace Mod") && lean_txt.contains("end Mod"));

    for bad_ns in ["Trusted.Bad", "_Bad", "my.class", "1Bad", ""] {
        let out = run_r(ok, &["--emit-lean", "-", "--lean-namespace", bad_ns]);
        assert!(out.status.code() == Some(1) && out_str(&out.stderr).contains("cannot emit Lean"));
    }

    // Both missing parent and directory output paths fail cleanly under uid 0.
    let bad_parent = dir.0.join("no_such_dir").join("out.lean");
    for p in [&bad_parent, &dir.0] {
        let out = run_r(ok, &["--emit-lean", p.to_str().unwrap()]);
        assert!(out.status.code() == Some(1) && out_str(&out.stderr).contains("cannot write"));
    }

    // FFI violation exits 2 and must not create the `--emit-lean` output file.
    let stale_out = dir.0.join("must_not_exist.lean");
    let refused = run_r(bad, &["--emit-lean", stale_out.to_str().unwrap()]);
    assert_eq!(refused.status.code(), Some(2));
    assert!(!stale_out.exists());
}

#[test]
fn report_api_parse_errors_and_verify_ffi_inputs_edges() {
    for (err, needle) in [
        (ParseError::Json("bad".into()), "JSON parse error: bad"),
        (ParseError::Schema("bad".into()), "schema error: bad"),
        (ParseError::TypeSizes("bad".into()), "print-type-sizes parse error: bad"),
    ] {
        assert_eq!(err.to_string(), needle);
        let _: &dyn std::error::Error = &err;
    }

    let report = CheckReport {
        schema_version: 1,
        ok: false,
        target_triple: "x86_64-unknown-linux-gnu".into(),
        records_checked: 2,
        enums_checked: 1,
        functions_checked: 3,
        padding_regions: vec![
            PaddingRegionReport {
                record: "A".into(),
                kind: PaddingKind::Interior,
                start_byte: 1,
                end_byte: 4,
                resolution: PaddingResolution::CoveredByMaybeUninit,
            },
            PaddingRegionReport {
                record: "B".into(),
                kind: PaddingKind::Tail,
                start_byte: 4,
                end_byte: 8,
                resolution: PaddingResolution::DeclaredUnread,
            },
            PaddingRegionReport {
                record: "C".into(),
                kind: PaddingKind::Tail,
                start_byte: 9,
                end_byte: 12,
                resolution: PaddingResolution::Exposed,
            },
        ],
        diagnostics: vec![
            Diagnostic {
                code: DiagnosticCode::SizeMismatch,
                category: DiagnosticCategory::AggregateGeometry,
                subject: "A".into(),
                message: "size 4 != 8".into(),
                remediation: "fix size".into(),
            },
            Diagnostic {
                code: DiagnosticCode::TailPaddingExposed,
                category: DiagnosticCategory::Padding,
                subject: "C".into(),
                message: "exposed".into(),
                remediation: "add pad".into(),
            },
        ],
    };
    let human = report.format_human();
    for needle in [
        "FAIL (target=x86_64-unknown-linux-gnu, records=2, enums=1, functions=3, violations=2)",
        "padding regions:",
        "- A [1..4) (interior): covered(MaybeUninit<u8>)",
        "- B [4..8) (tail): declared_unread",
        "- C [9..12) (tail): EXPOSED",
        "error[1] (SizeMismatch) A: size 4 != 8",
        "error[2] (TailPaddingExposed) C: exposed",
        "  fix: add pad",
    ] {
        assert!(human.contains(needle), "missing {needle:?} in {human}");
    }
    assert!(report.to_json_pretty().unwrap().contains("\"TAIL_PADDING_EXPOSED\""));

    let empty = BTreeMap::new();
    let e_none = verify_ffi_inputs(cpp_bundle_json(), None, None, &empty).unwrap_err();
    assert!(e_none.to_string().contains("required"));
    let mut maps = BTreeMap::new();
    maps.insert("Point".into(), "struct.Point".into());
    let e_map = verify_ffi_inputs(cpp_bundle_json(), Some(&rust_ffi_json("C", 8)), None, &maps)
        .unwrap_err();
    assert!(e_map.to_string().contains("--map cannot be combined"));

    let cross_bad = verify_ffi_inputs(
        cpp_bundle_json(),
        Some(&rust_ffi_json("C", 8)),
        Some(&type_sizes_txt(8)),
        &empty,
    )
    .unwrap();
    assert!(!cross_bad.report.ok && cross_bad.matched_records.is_empty());
}
