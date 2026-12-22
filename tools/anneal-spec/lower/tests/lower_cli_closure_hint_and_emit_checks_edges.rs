// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `anneal-spec-lower` unmatched identity formatting, pure
//! helper topological ordering, MIR capture `FakePtrMetadata` filtering,
//! hint-site checks, CLI `emit-checks` option errors, and harness emission.

#![forbid(unsafe_code)]

use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_spec_lower::{
    closure::parse_capture_json,
    emit_checks::{emit_checks, EmitChecksOptions, HarnessMode},
    hint_sites::{parse_mir_span_map, HintSiteError, MIR_SPAN_MAP_SCHEMA_VERSION},
    lower, lower_with, Format, Options, Scope, Source,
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
            let dir = env::temp_dir().join(format!("spec-lower-edge-{tag}-{pid}-{seq}"));
            if b.create(&dir).is_ok() {
                return Self(dir);
            }
        }
        panic!("failed to create scoped temp dir");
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

fn src(label: &str, text: &str) -> Source {
    Source { label: label.into(), text: text.into(), module: Vec::new() }
}

fn cap_bodies_json(bodies: Value) -> String {
    json!({
        "program": {
            "scope": "unit",
            "mir_profile_version": 2,
            "bodies": bodies
        }
    })
    .to_string()
}

#[test]
fn lower_unmatched_count_diamond_dag_closure_and_hint_site_edges() {
    // 5 captured bodies omit "(and 0 more)"; 6 bodies append "(and 1 more)".
    let mk_bodies = |n: usize| -> Value {
        Value::Array(
            (1..=n)
                .map(|i| {
                    json!({
                        "identity": format!("rust-path-v1::b{i}"),
                        "is_unsafe": false,
                        "arg_count": 0,
                        "local_tys": [{"kind": "unit"}],
                        "blocks": [{"statements": [], "terminator": {"kind": "ret"}}]
                    })
                })
                .collect(),
        )
    };
    let miss = [src("lib.rs", "#[cfg_attr(anneal, anneal::spec(ensures(true)))] fn missing() {}")];
    let run_miss = |n: usize| {
        let cap = parse_capture_json(&cap_bodies_json(mk_bodies(n))).unwrap();
        let opts = Options {
            format: Format::V2Specs,
            scope: Scope::Unit,
            capture: Some(cap),
            ..Options::default()
        };
        match lower_with(&miss, &opts) {
            Ok(_) => panic!("expected lower_with to fail"),
            Err(errs) => errs[0].render(&miss),
        }
    };
    let e5 = run_miss(5);
    assert!(e5.contains("available captured identities:") && !e5.contains("(and 0 more)"), "{e5}");
    assert!(run_miss(6).contains("(and 1 more)"));

    // Diamond pure-helper DAG emits `z_leaf` once before `mid_a` and `mid_b`.
    let dag = [src(
        "lib.rs",
        r#"
#[cfg_attr(anneal, anneal::pure)]
fn mid_a(x: u8) -> u8 { z_leaf(x) }
#[cfg_attr(anneal, anneal::pure)]
fn mid_b(x: u8) -> u8 { z_leaf(x) }
#[cfg_attr(anneal, anneal::pure)]
fn z_leaf(x: u8) -> u8 { x }
#[cfg_attr(anneal, anneal::spec(ensures(|r| r == mid_a(x) && mid_b(x) == mid_b(x))))]
fn top(x: u8) -> u8 { mid_a(x) }
"#,
    )];
    let lowered_dag = lower(&dag).unwrap_or_else(|e| panic!("{}", e[0].render(&dag)));
    let leaf_defs = lowered_dag.spec_lean.matches("def pure_z_leaf (").count();
    assert_eq!(leaf_defs, 1, "{}", lowered_dag.spec_lean);
    let z_pos = lowered_dag.spec_lean.find("def pure_z_leaf (").expect("missing pure_z_leaf");
    let a_pos = lowered_dag.spec_lean.find("def pure_mid_a (").expect("missing pure_mid_a");
    let b_pos = lowered_dag.spec_lean.find("def pure_mid_b (").expect("missing pure_mid_b");
    assert!(z_pos < a_pos && z_pos < b_pos, "wrong helper topo order:\n{}", lowered_dag.spec_lean);

    // `FakePtrMetadata` accepts shared raw pointers to `(u8, u8)` and
    // `(bool, bool)` (not overflow pairs per `is_overflow_pair_ty`), but
    // rejects `(i32, bool)` overflow pairs and `*mut` locals; an unrelated
    // `assign_place` does not disqualify the local.
    let u8_ty = json!({"kind": "int", "width": "i8", "signed": false});
    let i32_ty = json!({"kind": "int", "width": "i32", "signed": true});
    let bool_ty = json!({"kind": "bool"});
    let unit_ty = json!({"kind": "unit"});
    let ref_ty = |pt: Value| json!({"kind": "ref", "mutability": "shared", "pointee": pt});
    let ptr_ty = |m: &str, pt: Value| json!({"kind": "raw_ptr", "mutability": m, "pointee": pt});
    let pair_ty = |a: Value, b: Value| json!({"kind": "tuple", "fields": [a, b]});
    let fake_stmt = |dst: u64, src_loc: u64| {
        let deref = json!({"local": src_loc, "projection": [{"kind": "deref"}]});
        let val = json!({"kind": "fake_address_of", "place": deref});
        json!({"kind": "assign", "local": dst, "value": val})
    };
    let meta_read = |meta_loc: u64| {
        json!({
            "kind": "assign_place",
            "place": {"local": 0, "projection": []},
            "value": {
                "kind": "unary",
                "op": "ptr_metadata",
                "operand": {"kind": "copy_place", "place": {"local": meta_loc, "projection": []}}
            }
        })
    };
    let unrelated_ap = json!({
        "kind": "assign_place",
        "place": {"local": 0, "projection": []},
        "value": {"kind": "use", "operand": {"kind": "constant"}}
    });
    let pair_u8 = pair_ty(u8_ty.clone(), u8_ty);
    let pair_bool = pair_ty(bool_ty.clone(), bool_ty.clone());
    let ok_cap = parse_capture_json(&cap_bodies_json(json!([{
        "identity": "rust-path-v1::f",
        "is_unsafe": false,
        "arg_count": 0,
        "local_tys": [
            unit_ty,
            ref_ty(pair_u8.clone()),
            ptr_ty("shared", pair_u8),
            ref_ty(pair_bool.clone()),
            ptr_ty("shared", pair_bool)
        ],
        "blocks": [{
            "statements": [
                fake_stmt(2, 1),
                meta_read(2),
                fake_stmt(4, 3),
                meta_read(4),
                unrelated_ap
            ],
            "terminator": {"kind": "ret"}
        }]
    }])))
    .unwrap();
    assert!(!ok_cap.bodies[0].has_raw_ptr_local);

    let ovf = pair_ty(i32_ty, bool_ty);
    let bad_ovf = parse_capture_json(&cap_bodies_json(json!([{
        "identity": "rust-path-v1::f",
        "is_unsafe": false,
        "arg_count": 0,
        "local_tys": [unit_ty, ref_ty(ovf.clone()), ptr_ty("shared", ovf)],
        "blocks": [{"statements": [fake_stmt(2, 1), meta_read(2)], "terminator": {"kind": "ret"}}]
    }])))
    .unwrap();
    assert!(bad_ovf.bodies[0].has_raw_ptr_local);

    let bad_mut = parse_capture_json(&cap_bodies_json(json!([{
        "identity": "rust-path-v1::f",
        "is_unsafe": false,
        "arg_count": 0,
        "local_tys": [unit_ty, ref_ty(unit_ty.clone()), ptr_ty("mut", unit_ty)],
        "blocks": [{"statements": [fake_stmt(2, 1), meta_read(2)], "terminator": {"kind": "ret"}}]
    }])))
    .unwrap();
    assert!(bad_mut.bodies[0].has_raw_ptr_local);

    // Hint-site parser rejects `line == 0` at `entries[0]` before `entries[1]`.
    let span_json = |line: u32, col: u32, extra: Option<Value>| {
        let mut entries = vec![json!({
            "body": "demo::f",
            "block": 0,
            "stmt": 0,
            "call_site": {"file": "a.rs", "lo": 0, "hi": 1, "line": line, "col": col},
            "macro_path": "demo::m"
        })];
        entries.extend(extra);
        json!({
            "schema_version": MIR_SPAN_MAP_SCHEMA_VERSION,
            "hint_mode": "compact",
            "entries": entries
        })
        .to_string()
    };
    let trailing_bad = json!({
        "body": "demo::f",
        "block": 0,
        "stmt": 0,
        "call_site": {"file": "a.rs", "lo": 0, "hi": 1, "line": 1, "col": 1},
        "macro_path": ""
    });
    match parse_mir_span_map(&span_json(0, 1, Some(trailing_bad))) {
        Err(HintSiteError::InvalidSchema(msg)) => {
            assert!(msg.contains("entries[0].call_site: line (0)"), "{msg}");
        }
        other => panic!("expected entries[0].call_site error, got {other:?}"),
    }
    assert!(parse_mir_span_map(&span_json(1, 1, None)).is_ok());
}

#[test]
fn cli_emit_checks_unknown_flag_and_report_quantifier_target_edges() {
    let dir = ScopedDir::new("cli");
    let rs_path = dir.path().join("lib.rs");
    let valid_src = r#"
#[cfg_attr(anneal, anneal::spec(requires(forall(|k: u8| k == k))))]
fn q_req(x: u8) -> u8 { x }

anneal::external_spec! {
    #[spec(target = "crate::real_fn", ensures(|_r| forall(|k: u8| k == k)))]
    fn placeholder(x: u8) -> u8;
}
"#;
    fs::write(&rs_path, valid_src).unwrap();

    let out_dir = dir.path().join("checks");
    let bin = env!("CARGO_BIN_EXE_anneal-spec-lower");
    let gen_cli = Command::new(bin)
        .args(["emit-checks", "--out-dir", out_dir.to_str().unwrap(), rs_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(gen_cli.status.success(), "stderr={}", String::from_utf8_lossy(&gen_cli.stderr));

    let bad_cli = Command::new(bin)
        .args([
            "emit-checks",
            "--check",
            out_dir.to_str().unwrap(),
            "--bogus-flag",
            rs_path.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!bad_cli.status.success());
    let err = String::from_utf8_lossy(&bad_cli.stderr);
    assert!(err.contains("unknown option `--bogus-flag`"), "{err}");

    let ok_cli = Command::new(bin)
        .args(["emit-checks", "--check", out_dir.to_str().unwrap(), rs_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(ok_cli.status.success(), "stderr={}", String::from_utf8_lossy(&ok_cli.stderr));

    let sources = [src("lib.rs", valid_src)];
    let sc = emit_checks(
        &sources,
        &EmitChecksOptions { harness: HarnessMode::SelfContained, ..Default::default() },
    )
    .unwrap_or_else(|e| panic!("{}", e[0].render(&sources)));
    let sc_rep: Value = serde_json::from_str(&sc.report_json).unwrap();
    assert_eq!(sc_rep["harness"], "self-contained");
    let fns = sc_rep["functions"].as_array().unwrap();
    let q_req = fns.iter().find(|f| f["function"] == "q_req").unwrap();
    assert_eq!(q_req["has_requires"], true);
    assert_eq!(q_req["has_ensures"], false);
    assert!(
        sc_rep["unchecked_clauses"]
            .as_array()
            .unwrap()
            .iter()
            .any(|u| u["clause_kind"] == "quantifier" && u["function"] == "crate::real_fn"),
        "{sc_rep}"
    );

    let prop = emit_checks(
        &sources,
        &EmitChecksOptions { harness: HarnessMode::Proptest, ..Default::default() },
    )
    .unwrap_or_else(|e| panic!("{}", e[0].render(&sources)));
    let prop_rep: Value = serde_json::from_str(&prop.report_json).unwrap();
    assert_eq!(prop_rep["harness"], "proptest");
}

#[test]
fn emit_checks_ops_methods_conjunction_inputs_and_edge_slices() {
    let code = r#"
#[cfg_attr(anneal, anneal::spec(
    requires(b != 0u32 && a >= b),
    ensures(|r|
        (r == ((a | b) ^ 1u32) || math(a) - math(b) >= 0)
            && (a.is_multiple_of(b) || !a.is_multiple_of(b))
            && s.unsigned_abs() >= 0u8
            && s.wrapping_rem(1i8) == 0i8
    )
))]
fn ops_fn(a: u32, b: u32, s: i8) -> u32 { (a | b) ^ 1u32 }

#[cfg_attr(anneal, anneal::spec(
    requires(x < 255u8),
    ensures(|r| r >= x),
    ensures(|r| math(r) == math(x) + 1)
))]
fn two_ens(x: u8) -> u8 { x + 1u8 }

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == (if b { x } else { y as u8 }))))]
fn pick3(b: bool, x: u8, y: i8) -> u8 { if b { x } else { y as u8 } }

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]
fn id_i64(x: i64) -> i64 { x }

#[cfg_attr(anneal, anneal::spec(ensures(|r| r == x)))]
fn id_isize(x: isize) -> isize { x }
"#;
    let srcs = [src("lib.rs", code)];
    let out = emit_checks(
        &srcs,
        &EmitChecksOptions { harness: HarnessMode::SelfContained, cases: 4, ..Default::default() },
    )
    .unwrap_or_else(|e| panic!("{}", e[0].render(&srcs)));

    fn fn_body<'a>(src: &'a str, fn_header: &str) -> &'a str {
        src.split(fn_header)
            .nth(1)
            .unwrap_or_else(|| panic!("missing `{fn_header}`"))
            .split("\n    }\n")
            .next()
            .unwrap_or_else(|| panic!("unterminated `{fn_header}`"))
    }
    let post_ops = fn_body(&out.wrappers_rs, "pub fn post_ops_fn(");
    for needle in [".bit_or(", ".bit_xor(", ").sub(&(", ".abs()"] {
        assert!(post_ops.contains(needle), "missing `{needle}` in post_ops_fn:\n{post_ops}");
    }
    assert_eq!(
        post_ops.matches(").tmod(&(").count(),
        3,
        "expected two is_multiple_of + one wrapping_rem tmod calls in post_ops_fn:\n{post_ops}"
    );
    assert!(
        out.wrappers_rs.contains("on inputs ({:?})\","),
        "missing inputs format in:\n{}",
        out.wrappers_rs
    );
    assert!(out.wrappers_rs.contains(", __anneal_p0_x"), "{}", out.wrappers_rs);

    let post_two = fn_body(&out.wrappers_rs, "pub fn post_two_ens(");
    assert!(
        post_two.contains(") >= (") && post_two.contains(").add(&(") && post_two.contains(") && ("),
        "expected both lowered ensures conjuncts joined by `&&` in post_two_ens:\n{post_two}"
    );

    let prop_pick3 = fn_body(&out.tests_rs, "fn prop_pick3()");
    let a1 = "__anneal_edges_1[__anneal_anchor.min(__anneal_edges_1.len() - 1)]";
    let sweep0 = format!("__anneal_run_one(__anneal_v, {a1}, __anneal_edges_2[");
    assert!(prop_pick3.contains(&sweep0), "missing arg0 sweep call in:\n{prop_pick3}");
    let a0 = "__anneal_edges_0[__anneal_anchor.min(__anneal_edges_0.len() - 1)]";
    let sweep1 = format!("__anneal_run_one({a0}, __anneal_v,");
    assert!(prop_pick3.contains(&sweep1), "missing arg1+ sweep call in:\n{prop_pick3}");
    assert!(prop_pick3.contains("&[false, true][..]"), "missing bool edge slice in:\n{prop_pick3}");
    for needle in [
        "i64::MAX",
        "isize::MAX",
        "__anneal_rng.next_u64() as i64",
        "__anneal_rng.next_u64() as isize",
    ] {
        assert!(out.tests_rs.contains(needle), "missing `{needle}` in:\n{}", out.tests_rs);
    }
}
