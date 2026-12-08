// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{HashMap, HashSet},
    ffi::OsStr,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

use anneal_lower_cpp::{
    raw::{
        parse_bundle, parse_expr, parse_stmt, parse_type, BinaryOp, CastKind, RawExpr, RawExprKind,
        RawType, UnaryOp,
    },
    ssenf::{
        collect_escaped, collect_escaped_with_ref_fields, collect_glvalue_root_vars,
        collect_written_vars_expr, collect_written_vars_stmt, Footprint, Ssenf,
    },
};
use serde_json::{json, Value};

use super::{fixture, fixture_path, lower_bundle_json_to_lean, LowerError, Options};

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "anneal-lower-cpp-edges-{tag}-{}-{}",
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
    Command::new(env!("CARGO_BIN_EXE_anneal-lower-cpp")).args(args).output().unwrap()
}

fn out_str(b: &[u8]) -> &str {
    std::str::from_utf8(b).unwrap()
}

fn i32_ty() -> RawType {
    RawType::Int { bits: 32, signed: true, is_char_like: false }
}

fn re(kind: RawExprKind) -> RawExpr {
    RawExpr { ty: i32_ty(), is_lvalue: false, is_const: false, kind }
}

fn lre(kind: RawExprKind) -> RawExpr {
    RawExpr { ty: i32_ty(), is_lvalue: true, is_const: false, kind }
}

fn lit(v: i128) -> RawExpr {
    re(RawExprKind::IntLit { value: v })
}

fn var(id: u32) -> RawExpr {
    let k =
        RawExprKind::VarRef { var_id: id, is_param: false, param_idx: None, is_ref_binding: false };
    lre(k)
}

fn rval(id: u32) -> RawExpr {
    re(RawExprKind::Cast { kind: CastKind::LvalueToRvalue, sub: Box::new(var(id)) })
}

fn inc(id: u32) -> RawExpr {
    re(RawExprKind::Unary { op: UnaryOp::PostInc, sub: Box::new(var(id)) })
}

fn bin(op: BinaryOp, lhs: RawExpr, rhs: RawExpr) -> RawExpr {
    re(RawExprKind::Binary { op, lhs: Box::new(lhs), rhs: Box::new(rhs), compute_tys: None })
}

fn deref(ptr: RawExpr) -> RawExpr {
    lre(RawExprKind::Unary { op: UnaryOp::Deref, sub: Box::new(ptr) })
}

fn call_expr(args: Vec<RawExpr>, obj: Option<RawExpr>, is_ptr: bool, p_ref: Vec<bool>) -> RawExpr {
    re(RawExprKind::Call {
        callee_symbol: Some("f".into()),
        args,
        is_indirect: false,
        is_builtin: false,
        implicit_object: obj.map(Box::new),
        implicit_object_is_ptr: is_ptr,
        is_virtual: false,
        param_is_ref: p_ref,
        returns_ref: false,
        trivial_assign: false,
    })
}

fn de_expr(s: &str) -> Value {
    let t = r#"{"kind":"int","bits":32,"signed":true}"#;
    let b = r#"{"kind":"bool_lit","ty":{"kind":"bool"},"value_category":"prvalue","value":true}"#;
    serde_json::from_str(&s.replace("$T", t).replace("$B", b)).unwrap()
}

#[test]
fn cli_flags_errors_stdout_and_digest() {
    let dir = Scratch::new("cli");
    let adler_p = fixture_path("clean_adler32.json");
    let unseq_p = fixture_path("neg_unseq_assign_read.json");
    let struct_p = fixture_path("pos_struct_ptr.json");
    let (adler, unseq) = (adler_p.to_str().unwrap(), unseq_p.to_str().unwrap());
    let bad_p = dir.write("bad.json", "{nope");
    let (sp, bad, ds) =
        (struct_p.to_str().unwrap(), bad_p.to_str().unwrap(), dir.0.to_str().unwrap());

    for flag in ["-h", "--help"] {
        let out = run_cli([flag]);
        assert!(out.status.success() && out.stderr.is_empty());
        assert!(out_str(&out.stdout).contains("usage: anneal-lower-cpp"));
    }

    let bare = run_cli::<_, &str>([]);
    assert!(bare.status.code() == Some(1) && out_str(&bare.stderr).contains("usage:"));

    for (args, needle) in [
        (&["--entry"][..], "missing value for --entry"),
        (&["--namespace"], "missing value for --namespace"),
        (&["-o"], "missing value for -o"),
        (&["--output"], "missing value for -o"),
        (&["--bogus"], "unexpected argument `--bogus`"),
        (&[adler, unseq], "unexpected argument"),
    ] {
        let out = run_cli(args);
        assert!(out.status.code() == Some(1) && out_str(&out.stderr).contains(needle), "{args:?}");
    }

    let miss = dir.0.join("missing.json");
    for p in [miss.to_str().unwrap(), ds] {
        let out = run_cli([p]);
        assert!(out.status.code() == Some(1) && out_str(&out.stderr).contains("cannot read"));
    }

    for args in
        [&[bad][..], &[unseq], &["--namespace", "1Bad", adler], &["--entry", "missing_fn", adler]]
    {
        let out = run_cli(args);
        assert!(out.status.code() == Some(2) && out_str(&out.stderr).contains("error:"));
    }

    let s_out = run_cli(["--namespace", "A.B_1._C", "--entry", "mix", sp]);
    assert!(s_out.status.success() && s_out.stderr.is_empty());
    let emitted = out_str(&s_out.stdout);
    assert!(emitted.contains("namespace A.B_1._C") && emitted.contains("def program"));
    assert!(emitted.contains("def body_0_mix") && !emitted.contains("def body_0_pos_struct_ptr"));

    for (flag, name) in [("-o", "sub_out.lean"), ("--output", "out2.lean")] {
        let out_file = dir.0.join(name);
        let of = out_file.to_str().unwrap();
        let res = run_cli([flag, of, "--namespace", "A.B_1._C", "--entry", "mix", sp]);
        assert!(res.status.success() && res.stdout.is_empty() && res.stderr.is_empty());
        assert_eq!(std::fs::read_to_string(&out_file).unwrap(), emitted);
        let sha_txt = std::fs::read_to_string(format!("{of}.sha256")).unwrap();
        assert_eq!(sha_txt, anneal_lower_common::digest::sha256sum_line(emitted.as_bytes(), name));
    }

    // Nonexistent parent and directory path fail cleanly on Linux/macOS/uid 0.
    let bad_parent = dir.0.join("no_such_dir").join("out.lean");
    for p in [bad_parent.to_str().unwrap(), ds] {
        let out = run_cli(["-o", p, adler]);
        assert!(out.status.code() == Some(1) && out_str(&out.stderr).contains("cannot write"));
    }
}

#[test]
fn namespace_error_kinds_and_raw_schema_edges() {
    let adler = fixture("clean_adler32");
    let ok_opts =
        anneal_lower_cpp::EmitOptions { lower: Options::default(), namespace: "A.B_1._C".into() };
    assert!(lower_bundle_json_to_lean(&adler, &ok_opts).unwrap().contains("namespace A.B_1._C"));

    for bad_ns in [
        "", ".Foo", "Foo.", "Foo..Bar", "1Foo", "Foo.2Bar", "Foo-Bar", "Foo Bar", "Foo.a!",
        "\u{e9}",
    ] {
        let mut opts = ok_opts.clone();
        opts.namespace = bad_ns.into();
        let err = lower_bundle_json_to_lean(&adler, &opts).unwrap_err();
        assert!(
            matches!(err, LowerError::Malformed { .. }) && err.to_string().contains("valid Lean")
        );
    }

    let all_errs = [
        (LowerError::Json { detail: "a".into() }, "Json: a"),
        (LowerError::Schema { detail: "b".into() }, "Schema: b"),
        (LowerError::UnsupportedLangPolicy { detail: "c".into() }, "UnsupportedLangPolicy: c"),
        (LowerError::UnsequencedSideEffects { detail: "d".into() }, "UnsequencedSideEffects: d"),
        (LowerError::UnsupportedConstruct { detail: "e".into() }, "UnsupportedConstruct: e"),
        (LowerError::AbiMismatch { detail: "f".into() }, "AbiMismatch: f"),
        (LowerError::Malformed { detail: "g".into() }, "Malformed: g"),
    ];
    for (err, text) in all_errs {
        assert_eq!(err.to_string(), text);
        let _: &dyn std::error::Error = &err;
    }

    assert!(matches!(parse_bundle("{bad"), Err(LowerError::Json { .. })));
    for bad in ["[]", r#"{"schema_version":1,"lang_policy":1}"#] {
        assert!(matches!(parse_bundle(bad), Err(LowerError::Schema { .. })));
    }
    assert!(matches!(parse_type(&json!({"kind":"float"})), Err(LowerError::Schema { .. })));

    for row in r#"
{"kind":"int_lit","ty":$T,"value_category":"prvalue","value_str":"bad","bits":32,"signed":true};
{"kind":"int_lit","ty":$T,"value_category":"prvalue","value_str":"1","bits":64,"signed":true};
{"kind":"var_ref","ty":$T,"value_category":"lvalue","var_id":0,"is_param":false,"param_idx":"x"};
{"kind":"cast","ty":$T,"value_category":"prvalue","cast_kind":"derived_to_base","sub":$B};
{"kind":"call","ty":$T,"value_category":"prvalue","callee_symbol":5,"args":[],"is_indirect":false};
{"kind":"unary_op","ty":$T,"value_category":"prvalue","op":"weird","sub":$B};
{"kind":"binary_op","ty":$T,"value_category":"prvalue","op":"weird","lhs":$B,"rhs":$B};
{"kind":"bogus_expr","ty":$T,"value_category":"prvalue"}
"#
    .split(';')
    {
        assert!(
            matches!(parse_expr(&de_expr(row.trim())), Err(LowerError::Schema { .. })),
            "{row}"
        );
    }
    let unsup = parse_expr(&de_expr(r#"{"kind":"int_lit","ty":$T,"value_category":"glvalue"}"#));
    assert!(matches!(unsup.unwrap().kind, RawExprKind::Unsupported { .. }));
    let bad_cast = parse_expr(&de_expr(
        r#"{"kind":"cast","ty":$T,"value_category":"prvalue","cast_kind":"dyn_cast","sub":$B}"#,
    ));
    assert!(matches!(bad_cast.unwrap().kind, RawExprKind::Unsupported { .. }));

    for s in [
        json!({"kind":"decl_group","decls":[{"kind":"null_stmt"}]}),
        json!({"kind":"case","value_str":"bad","sub":{"kind":"null_stmt"}}),
        json!({"kind":"weird_stmt"}),
    ] {
        assert!(matches!(parse_stmt(&s), Err(LowerError::Schema { .. })), "{s}");
    }
}

#[test]
fn ssenf_conflicts_stores_sequenced_ops_and_escapes() {
    let empty = HashSet::new();
    let esc_one: HashSet<u32> = [1, 3].into_iter().collect();
    let fp = Footprint { calls: 2, mem_writes: 3, ..Footprint::default() };
    assert_eq!(fp.mem_writes_or_calls(), 5);

    let (s_none, s_esc) = (Ssenf::new(&empty), Ssenf::new(&esc_one));
    let call0 = || call_expr(vec![], None, false, vec![]);
    let mem_r =
        |p| re(RawExprKind::Cast { kind: CastKind::LvalueToRvalue, sub: Box::new(deref(rval(p))) });
    let mem_w = |p| bin(BinaryOp::Assign, deref(rval(p)), lit(1));

    for (ssenf, expr, needle) in [
        (&s_none, bin(BinaryOp::Add, inc(1), inc(1)), "both operands write variable #1"),
        (&s_none, bin(BinaryOp::Add, inc(1), rval(1)), "writes variable #1 that the other reads"),
        (&s_none, bin(BinaryOp::Add, rval(1), inc(1)), "writes variable #1 that the other reads"),
        (&s_none, bin(BinaryOp::Add, mem_r(2), call0()), "while the other reads memory"),
        (&s_none, bin(BinaryOp::Add, mem_w(2), call0()), "both operands write memory or call"),
        (&s_esc, bin(BinaryOp::Add, rval(1), call0()), "while the other reads memory"),
        (&s_none, bin(BinaryOp::Assign, var(1), inc(1)), "store to variable #1 is unsequenced"),
        (&s_esc, bin(BinaryOp::Assign, var(1), mem_w(2)), "address-taken variable #1"),
        (&s_none, bin(BinaryOp::Assign, deref(rval(2)), mem_w(4)), "memory store is unsequenced"),
        (&s_esc, bin(BinaryOp::Assign, deref(rval(2)), inc(1)), "with another memory write"),
    ] {
        let Err(LowerError::UnsequencedSideEffects { detail }) = ssenf.check_full_expr(&expr)
        else {
            panic!("expected UnsequencedSideEffects ({needle}) for {expr:?}");
        };
        assert!(detail.contains(needle), "missing {needle:?} in {detail}");
    }

    // Sequenced operators permit conflicting side effects across arms.
    for op in [BinaryOp::LogAnd, BinaryOp::LogOr, BinaryOp::Comma] {
        s_none.check_full_expr(&bin(op, inc(1), inc(1))).unwrap();
    }
    let cond = re(RawExprKind::Conditional {
        cond: Box::new(inc(1)),
        then_expr: Box::new(inc(1)),
        else_expr: Box::new(inc(1)),
    });
    assert_eq!(s_none.check_full_expr(&cond).unwrap().writes.len(), 1);

    // Subscript through paren-wrapped decay does not escape local array #7.
    let dec = re(RawExprKind::Cast { kind: CastKind::ArrayToPointerDecay, sub: Box::new(var(7)) });
    let sub_decay = re(RawExprKind::Paren { sub: Box::new(dec) });
    let subscript =
        lre(RawExprKind::ArraySubscript { base: Box::new(sub_decay), idx: Box::new(lit(0)) });
    let mut esc_out = HashSet::new();
    collect_escaped(&subscript, &mut esc_out);
    assert!(!esc_out.contains(&7));

    let init_ref = parse_expr(&de_expr(
        r#"{"kind":"init_list","ty":{"kind":"record","id":"S"},"value_category":"prvalue",
"is_const":false,"inits":[{"kind":"var_ref","ty":$T,"value_category":"lvalue",
"var_id":9,"is_param":false}]}"#,
    ))
    .unwrap();
    let ref_map: HashMap<String, Vec<bool>> = [("S".to_owned(), vec![true])].into();
    collect_escaped_with_ref_fields(&init_ref, &ref_map, &mut esc_out);
    assert!(esc_out.contains(&9));

    let triv_call = parse_expr(&de_expr(
        r#"{"kind":"call","ty":$T,"value_category":"lvalue","args":[],"is_indirect":false,
"trivial_assign":true,"implicit_object":{"kind":"var_ref","ty":$T,"value_category":"lvalue",
"var_id":11,"is_param":false}}"#,
    ))
    .unwrap();
    let mut roots = HashSet::new();
    collect_glvalue_root_vars(&triv_call, &mut roots);
    assert!(roots.contains(&11));

    let inc_j = |id| {
        json!({"kind":"unary_op","ty":{"kind":"int","bits":32,"signed":true},
            "value_category":"prvalue","op":"post_inc",
            "sub":{"kind":"var_ref","ty":{"kind":"int","bits":32,"signed":true},
                "value_category":"lvalue","var_id":id,"is_param":false}})
    };
    let stmt = parse_stmt(&json!({
        "kind":"compound","stmts":[
            {"kind":"decl_group","decls":[{"kind":"decl_stmt","var_id":1,"name":"a",
                "ty":{"kind":"int","bits":32,"signed":true},"is_const":false,"init":inc_j(2)}]},
            {"kind":"for","init":{"kind":"expr_stmt","expr":inc_j(3)},"cond":inc_j(4),
                "inc":inc_j(5),"body":{"kind":"return","expr":inc_j(6)}}
        ]
    }))
    .unwrap();
    let mut written = HashSet::new();
    collect_written_vars_expr(&triv_call, &mut written);
    collect_written_vars_stmt(&stmt, &mut written);
    assert_eq!(written, [2, 3, 4, 5, 6, 11].into_iter().collect());
}

#[test]
fn ssenf_construct_bind_temp_bitcast_and_ref_member_edges() {
    let empty = HashSet::new();
    let rf: HashMap<String, HashSet<u32>> = [("R".to_owned(), [0u32].into())].into();
    let ssenf = Ssenf::new(&empty).with_ref_fields(&rf);

    let bind = re(RawExprKind::BindTemporary { sub: Box::new(lit(1)), dtor_symbol: "D".into() });
    let fp_b = ssenf.check_full_expr(&bind).unwrap();
    assert!(fp_b.calls == 1 && fp_b.mem_reads);

    let bcast = re(RawExprKind::BuiltinBitCast { sub: Box::new(var(5)), from_ty: i32_ty() });
    assert!(ssenf.check_full_expr(&bcast).unwrap().reads.contains(&5));

    let ctor = parse_expr(&de_expr(
        r#"{"kind":"construct","ty":$T,"value_category":"prvalue","is_const":false,
"ctor_symbol":"C","record_id":"R","is_trivial":false,"param_is_ref":[true,false],
"args":[{"kind":"var_ref","ty":$T,"value_category":"lvalue","var_id":4,"is_param":false},
{"kind":"unary_op","ty":$T,"value_category":"prvalue","op":"post_inc",
"sub":{"kind":"var_ref","ty":$T,"value_category":"lvalue","var_id":4,"is_param":false}}]}"#,
    ))
    .unwrap();
    assert!(matches!(ssenf.check_full_expr(&ctor), Err(LowerError::UnsequencedSideEffects { .. })));

    let mem_ref = parse_expr(&de_expr(
        r#"{"kind":"member","ty":$T,"value_category":"lvalue","is_arrow":false,"field_name":"r",
"record_id":"R","field_idx":0,"base":{"kind":"var_ref","ty":$T,"value_category":"lvalue",
"var_id":8,"is_param":false}}"#,
    ))
    .unwrap();
    let fp_m = ssenf.check_full_expr(&bin(BinaryOp::Assign, mem_ref, lit(1))).unwrap();
    assert!(fp_m.reads.contains(&8) && fp_m.mem_writes == 1);
}
