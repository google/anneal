// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Integration tests for ambiguous bundle lookups, `print-type-sizes` edge
//! cases, union padding overlap, `c_ulong`/extended-integer/SysV ABI edges,
//! array export warnings, Lean name disambiguation, and CLI emission exits.

#![forbid(unsafe_code)]

use std::{collections::BTreeMap, fs, path::PathBuf, process::Command};

use anneal_ffi_check::{
    check_ffi, cross_check_print_type_sizes_with_bundle, emit_lean_parity, parse_cpp_bundle,
    parse_print_type_sizes, parse_rust_descriptor_json,
    report::{Diagnostic, DiagnosticCode, ParseError, WarningCode},
    verify_ffi_inputs, CppBundle, RustFfiDescriptor,
};
use serde_json::{json, Value};

const LINUX: &str = "x86_64-unknown-linux-gnu";

struct TempDirGuard(PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn cpp_json(t: &str, lb: Value, r: Vec<Value>, e: Vec<Value>, f: Vec<Value>) -> Value {
    json!({
        "schema_version": 1, "tu_main_file": "ffi.hpp", "target_triple": t,
        "lang_policy": {
            "is_cplusplus": true, "lang_standard": "c++20", "pointer_width_bits": 64,
            "c_long_bits": lb, "char_is_signed": true, "strict_aliasing": true,
            "signed_overflow": "ub", "exceptions_enabled": false, "fast_math": false
        },
        "records": r, "enums": e, "functions": f
    })
}

fn rust_json(t: &str, lb: u64, r: Vec<Value>, e: Vec<Value>, f: Vec<Value>) -> Value {
    json!({
        "schema_version": 1, "target_triple": t, "pointer_width_bits": 64,
        "c_char_is_signed": true, "c_long_bits": lb,
        "records": r, "enums": e, "functions": f
    })
}

fn b_for(t: &str, lb: u64, r: Vec<Value>, e: Vec<Value>, f: Vec<Value>) -> CppBundle {
    parse_cpp_bundle(&cpp_json(t, json!(lb), r, e, f).to_string()).expect("valid CppBundle")
}

fn r_for(t: &str, lb: u64, r: Vec<Value>, e: Vec<Value>, f: Vec<Value>) -> RustFfiDescriptor {
    parse_rust_descriptor_json(&rust_json(t, lb, r, e, f).to_string()).expect("valid RustDesc")
}

fn b0(r: Vec<Value>, f: Vec<Value>) -> CppBundle {
    b_for(LINUX, 64, r, vec![], f)
}

fn r0(r: Vec<Value>, f: Vec<Value>) -> RustFfiDescriptor {
    r_for(LINUX, 64, r, vec![], f)
}

fn crec(id: &str, name: &str, sz: u64, al: u64, f: Vec<Value>) -> Value {
    json!({"id": id, "name": name, "is_union": false, "size_bytes": sz,
           "align_bytes": al, "fields": f})
}

fn rrec(rn: &str, cpp: &str, sz: u64, al: u64, f: Vec<Value>) -> Value {
    json!({"rust_name": rn, "cpp_record": cpp, "repr": "C",
           "size_bytes": sz, "align_bytes": al, "fields": f})
}

fn cfld(n: &str, ob: u64, ty: Value) -> Value {
    json!({"name": n, "offset_bits": ob, "ty": ty})
}

fn rfld(n: &str, off: u64, sz: u64, ty: Value) -> Value {
    json!({"name": n, "offset_bytes": off, "size_bytes": sz, "ty": ty})
}

fn cdecl1(sym: &str, p_ty: Value, pass: Value) -> Value {
    let abi = json!({"cc": "c", "return_passing": {"kind": "ignore"}, "param_passing": [pass]});
    json!({"symbol": sym, "unmangled_name": sym, "is_extern_c": true, "is_definition": false,
           "is_variadic": false, "has_prototype": true, "return_ty": {"kind": "void"},
           "params": [{"name": "x", "ty": p_ty}], "abi_witness": abi})
}

fn rexp1(rn: &str, cs: &str, p_ty: Value) -> Value {
    json!({"rust_name": rn, "cpp_symbol": cs, "direction": "export", "abi": "C",
           "return_ty": {"kind": "void"}, "params": [{"name": "x", "ty": p_ty}]})
}

fn uint(bits: u64) -> Value {
    json!({"kind": "int", "bits": bits, "signed": false})
}

fn has_pts(diags: &[Diagnostic], rec: &str, field: Option<&str>, msg: &str) -> bool {
    diags.iter().any(|d| {
        d.code == DiagnosticCode::PrintTypeSizesMismatch
            && d.subject.contains(rec)
            && field.is_none_or(|f| d.subject.ends_with(f))
            && d.message.contains(msg)
    })
}

#[test]
fn ambiguous_cpp_record_lookup_and_invalid_c_long_bits_parse_edges() {
    let bad = cpp_json(LINUX, json!("bad"), vec![], vec![], vec![]);
    let err = parse_cpp_bundle(&bad.to_string()).expect_err("non-integer c_long_bits must fail");
    assert!(matches!(err, ParseError::Schema(_)), "expected Schema error, got {err:?}");

    let bundle = b0(
        vec![crec("ns1_dup", "Dup", 4, 4, vec![]), crec("ns2_dup", "Dup", 4, 4, vec![])],
        vec![],
    );
    let rec_ty = |tn: &str| json!({"kind": "record", "name": tn});
    let rust = r0(
        vec![
            rrec("Inner1", "ns1_dup", 4, 4, vec![]),
            rrec("Inner2", "ns2_dup", 4, 4, vec![]),
            rrec("AmbigOuter", "outer_a", 8, 4, vec![rfld("ambig", 0, 8, rec_ty("Dup"))]),
            rrec("IdOuter", "outer_b", 8, 4, vec![rfld("exact", 0, 8, rec_ty("ns2_dup"))]),
        ],
        vec![],
    );
    let ts_text = "\
print-type-size type: `Inner1`: 4 bytes, alignment: 4 bytes
print-type-size type: `Inner2`: 4 bytes, alignment: 4 bytes
print-type-size type: `AmbigOuter`: 8 bytes, alignment: 4 bytes
  print-type-size field `.ambig`: 8 bytes, offset: 0 bytes
print-type-size type: `IdOuter`: 8 bytes, alignment: 4 bytes
  print-type-size field `.exact`: 8 bytes, offset: 0 bytes
";
    let ts = parse_print_type_sizes(ts_text).expect("valid print-type-sizes");
    let diags = cross_check_print_type_sizes_with_bundle(&rust, &ts, Some(&bundle));
    assert!(!diags.iter().any(|d| d.subject.contains("AmbigOuter")), "unexpected: {diags:#?}");
    assert!(has_pts(&diags, "IdOuter", Some(".exact"), "declared field type size (4)"));
}

#[test]
fn print_type_sizes_none_union_void_field_and_self_ref_record_edges() {
    let f_vok = json!({"name": "z", "offset_bytes": 0, "ty": {"kind": "void"}});
    let f_rec =
        json!({"name": "next", "offset_bytes": 0, "ty": {"kind": "record", "name": "SelfRec"}});
    let mut rust = r0(
        vec![
            rrec("NoUnionFlag", "none", 4, 4, vec![]),
            rrec("VoidBad", "none", 4, 4, vec![rfld("z", 0, 4, json!({"kind": "void"}))]),
            rrec("VoidOk", "none", 0, 1, vec![f_vok]),
            rrec("SelfRec", "none", 4, 4, vec![f_rec]),
        ],
        vec![],
    );
    rust.records[0].is_union = None;
    let ts_text = "\
print-type-size type: `NoUnionFlag`: 4 bytes, alignment: 4 bytes
print-type-size type: `VoidBad`: 4 bytes, alignment: 4 bytes
  print-type-size field `.z`: 4 bytes, offset: 0 bytes
print-type-size type: `VoidOk`: 0 bytes, alignment: 1 bytes
  print-type-size field `.z`: 0 bytes, offset: 0 bytes
print-type-size type: `SelfRec`: 4 bytes, alignment: 4 bytes
  print-type-size field `.next`: 4 bytes, offset: 0 bytes
";
    let ts = parse_print_type_sizes(ts_text).expect("valid print-type-sizes");
    let diags = cross_check_print_type_sizes_with_bundle(&rust, &ts, None);
    assert!(has_pts(&diags, "NoUnionFlag", None, "is_union (None)"));
    assert!(has_pts(&diags, "VoidBad", Some(".z"), "declared field type size (0)"));
    assert!(!diags.iter().any(|d| d.subject.contains("VoidOk") || d.subject.contains("SelfRec")));
}

#[test]
fn missing_record_union_padding_overlap_and_ambiguous_enum_checks() {
    let mut cu = crec("U", "U", 4, 4, vec![cfld("v", 0, uint(32))]);
    cu["is_union"] = json!(true);
    let e = json!({"name": "DupEnum", "bits": 32, "signed": true});
    let bundle = b_for(LINUX, 64, vec![cu], vec![e.clone(), e], vec![]);

    let mut ru = rrec("RustU", "U", 4, 4, vec![rfld("v", 0, 4, uint(32))]);
    ru["is_union"] = json!(true);
    ru["unread_padding_ranges"] = json!([{"start_byte": 1, "end_byte": 2}]);
    let re =
        json!({"rust_name": "RE", "cpp_name": "DupEnum", "repr_bits": 32, "repr_signed": true});
    let rust = r_for(LINUX, 64, vec![rrec("Miss", "NoSuch", 4, 4, vec![]), ru], vec![re], vec![]);
    let out = check_ffi(&bundle, &rust);
    assert!(!out.report.ok);
    for code in [
        DiagnosticCode::MissingCppRecord,
        DiagnosticCode::PaddingOverlapsValue,
        DiagnosticCode::AmbiguousCppRecord,
    ] {
        assert!(out.report.diagnostics.iter().any(|d| d.code == code), "missing {code:?}");
    }
}

#[test]
fn c_ulong_extend_int_width_and_array_export_warning_checks() {
    let cul = json!({"kind": "c_ulong"});
    let b2 = json!({"kind": "array", "elem": {"kind": "bool"}, "len": 2});
    let cfns = vec![
        cdecl1("f_ul_bad", uint(32), json!({"kind": "direct_int", "bits": 32})),
        cdecl1("f_ul_ok", uint(64), json!({"kind": "direct_int", "bits": 64})),
        cdecl1("f_ext", uint(32), json!({"kind": "extend_int", "bits": 16, "sign_ext": false})),
        cdecl1("f_arr", b2.clone(), json!({"kind": "direct_int", "bits": 16})),
    ];
    let rfns = vec![
        rexp1("r_ul_bad", "f_ul_bad", cul.clone()),
        rexp1("r_ul_ok", "f_ul_ok", cul),
        rexp1("r_ext", "f_ext", uint(32)),
        rexp1("r_arr", "f_arr", b2),
    ];
    let out = check_ffi(&b0(vec![], cfns), &r0(vec![], rfns));
    let has =
        |c, s: &str| out.report.diagnostics.iter().any(|d| d.code == c && d.subject.contains(s));
    assert!(has(DiagnosticCode::AbiPassingMismatch, "r_ul_bad"));
    assert!(!out.report.diagnostics.iter().any(|d| d.subject.contains("r_ul_ok")));
    assert!(has(DiagnosticCode::AbiPassingMismatch, "r_ext"));
    assert!(!out.report.diagnostics.iter().any(|d| d.code == DiagnosticCode::BoolU8Conflation));
    assert!(out.report.warnings.iter().any(|w| {
        w.code == WarningCode::ExportValidityObligation && w.subject.contains("r_arr")
    }));
}

#[test]
fn sysv_direct_ptr_zero_len_array_alignment_and_windows_exclusion() {
    let cptr_ty = json!({"kind": "ptr", "pointee": {"kind": "void"},
                         "is_const": true, "is_restrict": false, "may_alias": false});
    let rptr_ty = json!({"kind": "ptr", "pointee": {"kind": "void"}, "is_const": true});
    let z_ty = json!({"kind": "array", "elem": uint(32), "len": 0});
    let cptr = crec("PtrW", "PtrW", 8, 8, vec![cfld("p", 0, cptr_ty)]);
    let cz = crec(
        "ZeroW",
        "ZeroW",
        8,
        4,
        vec![cfld("a", 0, uint(32)), cfld("b", 32, uint(8)), cfld("z", 40, z_ty.clone())],
    );
    let rptr = rrec("PtrW", "PtrW", 8, 8, vec![rfld("p", 0, 8, rptr_ty)]);
    let mut rz = rrec(
        "ZeroW",
        "ZeroW",
        8,
        4,
        vec![rfld("a", 0, 4, uint(32)), rfld("b", 4, 1, uint(8)), rfld("z", 5, 0, z_ty)],
    );
    rz["unread_padding_ranges"] = json!([{"start_byte": 5, "end_byte": 8}]);

    let cid = |n: &str| json!({"kind": "record", "id": n});
    let rnm = |n: &str| json!({"kind": "record", "name": n});
    let sysv_b = b0(
        vec![cptr, cz],
        vec![
            cdecl1("f_ptr", cid("PtrW"), json!({"kind": "direct_ptr"})),
            cdecl1("f_zero", cid("ZeroW"), json!({"kind": "direct_int", "bits": 64})),
        ],
    );
    let sysv_r = r0(
        vec![rptr, rz],
        vec![rexp1("r_ptr", "f_ptr", rnm("PtrW")), rexp1("r_zero", "f_zero", rnm("ZeroW"))],
    );
    let sysv_out = check_ffi(&sysv_b, &sysv_r);
    assert!(sysv_out.report.ok, "SysV direct_ptr + zero-len array failed: {:#?}", sysv_out.report);

    for triple in ["x86_64-pc-windows-msvc", "x86_64-unknown-linux-windows"] {
        let wb = b_for(
            triple,
            32,
            vec![crec("Big", "Big", 24, 8, vec![])],
            vec![],
            vec![cdecl1("f_big", cid("Big"), json!({"kind": "indirect", "byval": true}))],
        );
        let wr = r_for(
            triple,
            32,
            vec![rrec("Big", "Big", 24, 8, vec![])],
            vec![],
            vec![rexp1("r_big", "f_big", rnm("Big"))],
        );
        let win_out = check_ffi(&wb, &wr);
        assert!(win_out.report.diagnostics.iter().any(|d| {
            d.code == DiagnosticCode::MissingAbiField
                && d.subject.contains("fn:r_big")
                && d.message.contains("only implemented for 64-bit System V")
        }));
    }
}

#[test]
fn lean_collision_suffix_and_cli_emit_error_exits() {
    let cf = vec![json!({"name": "v", "offset_bits": 0, "is_const": false, "ty": uint(32)})];
    let rf = vec![rfld("v", 0, 4, uint(32))];
    let cpp = cpp_json(
        LINUX,
        json!(64),
        vec![
            crec("c1", "c1", 4, 4, cf.clone()),
            crec("c2", "c2", 4, 4, cf.clone()),
            crec("c3", "c3", 4, 4, cf),
        ],
        vec![],
        vec![],
    );
    let rust = rust_json(
        LINUX,
        64,
        vec![
            rrec("R$a", "c1", 4, 4, rf.clone()),
            rrec("R#a", "c2", 4, 4, rf.clone()),
            rrec("R@a", "c3", 4, 4, rf),
        ],
        vec![],
        vec![],
    );
    let out = verify_ffi_inputs(&cpp.to_string(), Some(&rust.to_string()), None, &BTreeMap::new())
        .expect("valid");
    assert!(out.report.ok, "expected ok report: {:#?}", out.report);
    let lean =
        emit_lean_parity("Anneal.FfiTest", &out.target_policy.target_triple, &out.matched_records)
            .expect("emit");
    assert!(
        lean.contains("cppRecord_R_a ")
            && lean.contains("cppRecord_R_a_2 ")
            && lean.contains("cppRecord_R_a_3 ")
    );

    let dir = std::env::temp_dir().join(format!("anneal_ffi_emit_{}", std::process::id()));
    let _guard = TempDirGuard(dir.clone());
    fs::create_dir_all(&dir).expect("create temp dir");
    let (cp, rp, bcp, brp) =
        (dir.join("c.json"), dir.join("r.json"), dir.join("bc.json"), dir.join("br.json"));
    fs::write(&cp, cpp.to_string()).expect("write");
    fs::write(&rp, rust.to_string()).expect("write");
    fs::write(
        &bcp,
        cpp_json("x86_64-unknown-linux-gnu*/bad", json!(64), vec![], vec![], vec![]).to_string(),
    )
    .expect("write");
    fs::write(
        &brp,
        rust_json("x86_64-unknown-linux-gnu*/bad", 64, vec![], vec![], vec![]).to_string(),
    )
    .expect("write");

    let bin = env!("CARGO_BIN_EXE_anneal-ffi-check");
    let run = |args: &[&str]| Command::new(bin).args(args).output().expect("bin");
    let (cp_s, rp_s) = (cp.to_str().unwrap(), rp.to_str().unwrap());
    let (bcp_s, brp_s) = (bcp.to_str().unwrap(), brp.to_str().unwrap());
    let out_lean = run(&[
        "--cpp-bundle",
        cp_s,
        "--rust-ffi",
        rp_s,
        "--emit-lean",
        "-",
        "--lean-namespace",
        "Bad*Ns",
    ]);
    assert_eq!(out_lean.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out_lean.stderr).contains("cannot emit Lean"));

    let out_c = run(&["--cpp-bundle", bcp_s, "--rust-ffi", brp_s, "--emit-c-asserts", "-"]);
    assert_eq!(out_c.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&out_c.stderr).contains("cannot emit C asserts"));
}
