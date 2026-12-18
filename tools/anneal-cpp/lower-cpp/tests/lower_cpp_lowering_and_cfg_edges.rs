// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    collections::{BTreeSet, HashSet},
    error::Error,
};

use anneal_lower_common::chunk::INLINE_LIMIT;
use anneal_lower_cpp::{
    ir::{
        AbiAlignTable, BinOp, Block, Body, EmitMeta, Expr, FieldDecl, LangPolicy, LocalDecl, Place,
        Program, Proj, RecordDef, Sign, Signature, SignedOverflowMode, Stmt, Terminator, Ty, UnOp,
        Width,
    },
    lower::{check_abi, check_policy, lower_bundle, lower_ty, GLOBAL_LOAD_STUB_PREFIX},
    lower_bundle_json, lower_bundle_json_to_lean,
    raw::{parse_bundle, RawBundle, RawPassing, RawType},
    EmitOptions, LowerError, Options,
};

const LP64: LangPolicy = LangPolicy {
    pointer_width_bits: 64,
    char_is_signed: true,
    strict_aliasing: true,
    signed_overflow: SignedOverflowMode::IsoUB,
    exceptions_off: true,
    little_endian: true,
    int_aligns: AbiAlignTable::LP64_NATURAL,
};
const COMPOUND_EMPTY: &str = r#"{"kind":"compound","stmts":[]}"#;
const INT32_LIT: &str = r#"{"kind":"int_lit","ty":{"kind":"int","bits":32,"signed":true},
"value_category":"prvalue","bits":32,"signed":true,"value_str":"1"}"#;

fn fn_sig_json(sym: &str, params: &str, passing: &str, body_opt: Option<&str>) -> String {
    let is_def = body_opt.is_some();
    let body_kv = body_opt.map_or_else(String::new, |body| format!(r#","body_stmt":{body}"#));
    format!(
        r#"{{"symbol":"{sym}","unmangled_name":"{sym}","is_definition":{is_def},
        "return_ty":{{"kind":"void"}},"params":[{params}],"abi_witness":{{"cc":"c",
        "return_passing":{{"kind":"ignore"}},"param_passing":[{passing}]}}{body_kv}}}"#
    )
}

fn fn_json(sym: &str, body_opt: Option<&str>) -> String {
    fn_sig_json(sym, "", "", body_opt)
}

fn rec_json(id: &str, extra: &str) -> String {
    format!(r#"{{"id":"{id}","is_union":false,"size_bytes":4,"align_bytes":4,"fields":[]{extra}}}"#)
}

fn bundle_json(recs: &[&str], fns: &[&str], is_cxx: bool, std: &str) -> String {
    format!(
        r#"{{"schema_version":1,"tu_main_file":"a.c","target_triple":"x86_64-unknown-linux-gnu",
        "lang_policy":{{"is_cplusplus":{is_cxx},"lang_standard":"{std}","pointer_width_bits":64,
        "char_is_signed":true,"strict_aliasing":true,"signed_overflow":"iso_ub",
        "exceptions_enabled":false,"fast_math":false,"little_endian":true}},
        "records":[{}],"functions":[{}]}}"#,
        recs.join(","),
        fns.join(",")
    )
}

fn parse_c(recs: &[&str], fns: &[&str]) -> RawBundle {
    parse_bundle(&bundle_json(recs, fns, false, "c11")).expect("valid fixture json")
}

fn parse_cxx(recs: &[&str], fns: &[&str]) -> RawBundle {
    parse_bundle(&bundle_json(recs, fns, true, "c++20")).expect("valid fixture json")
}

fn lower_c(recs: &[&str], fns: &[&str]) -> Result<Program, LowerError> {
    lower_bundle(&parse_c(recs, fns), &Options::default())
}

fn assert_err_kind<T: std::fmt::Debug>(res: Result<T, LowerError>, kind: &str) {
    let err = res.expect_err("expected lowering error");
    assert_eq!(err.kind_name(), kind, "unexpected error: {err}");
}

fn assert_err_msg<T: std::fmt::Debug>(res: Result<T, LowerError>, kind: &str, needle: &str) {
    let err = res.expect_err("expected lowering error");
    assert!(err.kind_name() == kind && err.to_string().contains(needle), "{err}");
}

fn empty_body(identity: &str, ret: Ty) -> Body {
    Body {
        identity: identity.into(),
        is_external: false,
        sig: Signature::c(vec![], ret),
        locals: vec![],
        blocks: vec![Block { stmts: vec![], term: Terminator::Ret }],
        entry_block: 0,
    }
}

fn boxed<T>(value: T) -> Box<T> {
    Box::new(value)
}

#[test]
fn lean_namespace_errors_and_ir_helpers() {
    let empty_fn = fn_json("f", Some(COMPOUND_EMPTY));
    let valid = bundle_json(&[], &[&empty_fn], false, "c11");
    for bad_ns in ["", "1Bad", "Good..Sub", "Good.1Sub", "Good.Bad-1"] {
        let opts = EmitOptions { lower: Options::default(), namespace: bad_ns.into() };
        let err = lower_bundle_json_to_lean(&valid, &opts).unwrap_err();
        assert!(err.kind_name() == "Malformed" && err.to_string().starts_with("Malformed: "));
        assert!(err.source().is_none());
    }
    let ok_opts = EmitOptions { lower: Options::default(), namespace: "Mod_1.Sub_2".into() };
    let lean = lower_bundle_json_to_lean(&valid, &ok_opts).unwrap();
    assert!(lean.contains("namespace Mod_1.Sub_2\n") && lean.contains("end Mod_1.Sub_2\n"));
    let json_err = lower_bundle_json("{bad", &Options::default()).unwrap_err();
    assert!(json_err.kind_name() == "Json" && json_err.to_string().starts_with("Json: "));
    let no_body = valid.replace(&format!(r#","body_stmt":{COMPOUND_EMPTY}"#), "");
    assert_err_kind(lower_bundle_json(&no_body, &Options::default()), "Schema");
    let width_cases =
        [(8, Width::W8), (16, Width::W16), (32, Width::W32), (64, Width::W64), (128, Width::W128)];
    for (bits, width) in width_cases {
        assert_eq!((Width::from_bits(bits), u64::from(width.bits())), (Some(width), bits));
    }
    assert!([0, 1, 24, 256].into_iter().all(|bad| Width::from_bits(bad).is_none()));
    let ptr_u32 = Ty::Ptr(boxed(Ty::U32), true, false, false);
    assert_eq!(Ty::I32.int_parts(), Some((Width::W32, Sign::Signed, false)));
    assert_eq!(
        (Ty::Bool.int_parts(), ptr_u32.pointee(), Ty::Void.pointee()),
        (None, Some(&Ty::U32), None)
    );
}

#[test]
fn ir_lean_escaping_comments_scc_and_chunk_limits() {
    let tricky = "id\"\\\n\t\x07\x7f\u{202e}\u{1f600}/--/";
    let rec = RecordDef {
        record_id: tricky.into(),
        is_union: false,
        size_bytes: 16,
        align_bytes: 8,
        fields: vec![FieldDecl {
            name: "bf".into(),
            offset_bits: 3,
            bit_width: Some(5),
            ty: Ty::Int(Width::W128, Sign::Unsigned, true),
            is_const: true,
        }],
    };
    let local0 = Place::local(0);
    let void_ptr_ty = Ty::Ptr(boxed(Ty::Void), false, false, false);
    let u32_ptr_ty = Ty::Ptr(boxed(Ty::U32), false, false, false);
    let signed = Sign::Signed;
    let const_int = |width, val| Expr::ConstInt(width, signed, false, val);
    let deref = local0.clone().with(Proj::Deref).with(Proj::Bitfield("r".into(), 0, 1, 4, true));
    let int_to_bool = Expr::IntToBool(boxed(const_int(Width::W128, i128::MIN)));
    let bool_to_int = Expr::BoolToInt(Width::W64, signed, boxed(int_to_bool));
    let int_cast = Expr::IntCast(Width::W32, signed, Width::W64, signed, false, boxed(bool_to_int));
    let ptr_cast = Expr::PtrCast(u32_ptr_ty.clone(), boxed(Expr::NullPtr(Ty::Void)));
    let ptr_add =
        Expr::PtrAdd(Ty::Array(boxed(Ty::U32), 3), u32_ptr_ty, boxed(ptr_cast), boxed(int_cast));
    let xor_left = boxed(Expr::AddrOf(deref, Ty::I32));
    let xor_right = boxed(Expr::BitCast(void_ptr_ty, Ty::I64, boxed(ptr_add)));
    let assign_local0 = |expr| Stmt::Assign(local0.clone(), Ty::I64, expr);
    let stmts = vec![
        Stmt::ZeroInit(local0.clone(), Ty::I64),
        assign_local0(Expr::Unary(UnOp::LogNot, Ty::Bool, boxed(Expr::ConstBool(true)))),
        assign_local0(Expr::Binary(BinOp::BitXor, Ty::I64, xor_left, xor_right)),
    ];
    let local =
        LocalDecl { ty: Ty::I64, is_param: false, is_const: false, debug_name: tricky.into() };
    let call_args = vec![const_int(Width::W64, 0), const_int(Width::W32, -1)];
    let caller = Body {
        identity: tricky.into(),
        is_external: false,
        sig: Signature {
            params: vec![Ty::I32],
            ret: Ty::I64,
            abi_cxx: true,
            param_non_null: vec![true],
        },
        locals: vec![local.clone()],
        blocks: vec![
            Block { stmts, term: Terminator::Call("callee".into(), call_args, None, 1) },
            Block { stmts: vec![], term: Terminator::Unreachable },
        ],
        entry_block: 0,
    };
    let prog = Program {
        policy: LP64,
        is_partial: false,
        records: vec![rec],
        bodies: vec![caller, empty_body("callee", Ty::Void)],
        entry_def_id: 0,
    };
    let meta = EmitMeta {
        namespace: "TestNs",
        tu_main_file: "/-nest-/\nbidi\u{202e}",
        target_triple: "x86_64-unknown-linux-gnu",
        lang_standard: "c11",
    };
    let lean = prog.lean(&meta);
    assert!(lean.contains("-- tu_main_file: / -nest- /?bidi?"));
    assert!(lean.contains("\\\"\\\\\\n\\t\\x07\\x7f\\u202e\u{1f600}/--/"));
    assert!(lean.contains("(Int.ofNat 0)") && lean.contains("(Int.negSucc 0)"));
    assert!(lean.contains("(Int.negSucc 170141183460469231731687303715884105727)"));
    assert!(lean.contains("CppExpr.bitCast") && lean.contains("CppExpr.ptrAdd"));
    assert!(lean.contains("CppExpr.ptrCast") && lean.contains("CppExpr.intToBool"));
    assert!(lean.contains("CppExpr.boolToInt") && lean.contains("CppUnOp.logNot"));
    assert!(lean.contains("CppBinOp.bitXor") && lean.contains("CppStmt.zeroInit"));
    assert!(lean.contains("CppTerminator.unreachable") && lean.contains("paramNonNull := [true]"));
    assert!(lean.contains("CppProjElem.bitfield \"r\" 0 1 4 true"));
    assert!(lean.find("def body_1_callee").unwrap() < lean.find("def body_0_id_").unwrap());
    let dup = Program {
        bodies: vec![empty_body("dup", Ty::Void), empty_body("dup", Ty::Void)],
        ..prog.clone()
    }
    .lean(&meta);
    assert!(dup.find("def body_0_dup").unwrap() < dup.find("def body_1_dup").unwrap());

    let (mut at_limit, mut over_limit) = (empty_body("at", Ty::Void), empty_body("over", Ty::Void));
    at_limit.locals = vec![local.clone(); INLINE_LIMIT];
    over_limit.locals = vec![local; INLINE_LIMIT + 1];
    let long_block =
        Block { stmts: vec![Stmt::StorageLive(0); INLINE_LIMIT + 1], term: Terminator::Ret };
    over_limit.blocks = vec![long_block; INLINE_LIMIT + 1];
    let at_lean = Program { bodies: vec![at_limit], ..prog.clone() }.lean(&meta);
    let over_lean = Program { bodies: vec![over_limit], ..prog }.lean(&meta);
    assert!(at_lean.contains("-- _0: id") && !at_lean.contains("_locals_"));
    assert!(over_lean.contains("_locals_0") && over_lean.contains("_blocks_0"));
    assert!(over_lean.contains("_bb0_stmts_0"));
}

#[test]
fn policy_abi_entry_and_duplicate_bundle_guards() {
    let ok_fn = fn_json("ok", Some(COMPOUND_EMPTY));
    let mut lang_policy = parse_c(&[], &[&ok_fn]).lang_policy;
    lang_policy.is_cplusplus = true;
    for std in ["gnu++17", "gnu++20"] {
        lang_policy.lang_standard = std.into();
        for triple in [
            "aarch64-linux-gnu",
            "arm64-apple-darwin",
            "riscv64-linux-gnu",
            "loongarch64-linux-gnu",
        ] {
            assert!(check_policy(&lang_policy, triple).is_ok());
        }
    }
    for (std, bits, overflow, triple) in [
        ("c++14", 64, "iso_ub", "x86_64-unknown-linux-gnu"),
        ("c++20", 32, "iso_ub", "x86_64-unknown-linux-gnu"),
        ("c++20", 64, "trap", "x86_64-unknown-linux-gnu"),
        ("c++20", 64, "iso_ub", "mips64-unknown-linux-gnu"),
    ] {
        (lang_policy.lang_standard, lang_policy.pointer_width_bits, lang_policy.signed_overflow) =
            (std.into(), bits, overflow.into());
        assert_err_kind(check_policy(&lang_policy, triple), "UnsupportedLangPolicy");
    }
    let bad_int = RawType::Int { bits: 24, signed: false, is_char_like: false };
    assert_err_kind(lower_ty(&bad_int, &mut BTreeSet::new()), "UnsupportedConstruct");

    let simple_rec = rec_json("S", "");
    let ext_decl_fn = fn_json("ext", None);
    let default_opts = Options::default();
    let entry_opts = |name: &str| Options { entry: Some(name.into()) };
    for (res, needle) in [
        (lower_c(&[&simple_rec, &simple_rec], &[&ok_fn]), "duplicate record id"),
        (lower_c(&[], &[&ok_fn, &ok_fn]), "duplicate function symbol"),
        (lower_c(&[], &[]), "entry function is missing"),
        (lower_bundle(&parse_c(&[], &[&ok_fn]), &entry_opts("missing")), "is not in the bundle"),
        (lower_bundle(&parse_c(&[], &[&ext_decl_fn]), &entry_opts("ext")), "has no definition"),
    ] {
        assert_err_msg(res, "Malformed", needle);
    }

    let base_fn = parse_c(&[], &[&ok_fn]).functions.pop().unwrap();
    let (mut bad_cc, mut bad_len, mut bad_ret) =
        (base_fn.clone(), base_fn.clone(), base_fn.clone());
    bad_cc.abi_witness.cc = "fastcc".into();
    bad_len.abi_witness.param_passing.push(RawPassing::DirectPtr);
    bad_ret.abi_witness.return_passing = RawPassing::DirectPtr;
    for bad_fn in [&bad_cc, &bad_len, &bad_ret] {
        assert_err_kind(check_abi(bad_fn, &[], &Ty::Void, false, &HashSet::new()), "AbiMismatch");
    }

    let mut mangled = base_fn;
    (mangled.symbol, mangled.unmangled_name) = ("_Z6prettyv".into(), "pretty".into());
    bad_cc.symbol = "unused_bad".into();
    let mut entry_select_bundle = parse_c(&[], &[]);
    entry_select_bundle.functions = vec![bad_cc, mangled];
    let sel = lower_bundle(&entry_select_bundle, &entry_opts("pretty")).unwrap();
    assert_eq!(
        (sel.bodies.len(), sel.entry_def_id, sel.bodies[0].identity.as_str()),
        (1, 0, "_Z6prettyv")
    );

    let call_ext = fn_json(
        "caller",
        Some(
            r#"{"kind":"expr_stmt","expr":{"kind":"call","ty":{"kind":"int","bits":32,
            "signed":true},"value_category":"prvalue","callee_symbol":"outside","args":[],
            "is_indirect":false,"is_builtin":false}}"#,
        ),
    );
    let call_res = lower_bundle(&parse_c(&[], &[&call_ext]), &entry_opts("caller"));
    assert_err_msg(call_res, "Malformed", "is not declared in the bundle");

    let mut variadic_bundle = parse_c(&[], &[&ok_fn]);
    variadic_bundle.functions[0].is_variadic = true;
    assert_err_kind(lower_bundle(&variadic_bundle, &default_opts), "UnsupportedConstruct");

    let mut_rec = rec_json("Mut", r#","has_mutable":true"#);
    let mut_param = r#"{"name":"p","ty":{"kind":"record","id":"Mut"},"is_const":true}"#;
    let mut_fn = fn_sig_json("cm", mut_param, r#"{"kind":"ignore"}"#, Some(COMPOUND_EMPTY));
    let mut_res = lower_bundle(&parse_cxx(&[&mut_rec], &[&mut_fn]), &default_opts);
    assert_err_msg(mut_res, "UnsupportedConstruct", "`mutable` subobject");
}

#[test]
fn switch_case_break_continue_label_and_goto_edges() {
    let make_switch =
        |cond: &str, body: &str| format!(r#"{{"kind":"switch","cond":{cond},"body":{body}}}"#);
    let valid_switch = make_switch(
        INT32_LIT,
        r#"{"kind":"compound","stmts":[{"kind":"case","value_str":"1","sub":{"kind":"null_stmt"}},
        {"kind":"case","value_str":"2","sub":{"kind":"break"}},
        {"kind":"default","sub":{"kind":"break"}}]}"#,
    );
    let prog = lower_c(&[], &[&fn_json("sw", Some(&valid_switch))]).unwrap();
    assert!(prog.bodies[0].blocks.iter().any(|blk| matches!(blk.term, Terminator::Branch(..))));

    let bool_expr =
        r#"{"kind":"bool_lit","ty":{"kind":"bool"},"value_category":"prvalue","value":true}"#;
    let u8_expr = r#"{"kind":"int_lit","ty":{"kind":"int","bits":8,"signed":false},
    "value_category":"prvalue","bits":8,"signed":false,"value_str":"1"}"#;
    let default_node = r#"{"kind":"default","sub":{"kind":"null_stmt"}}"#;
    let label_node = r#"{"kind":"label","label":"L","sub":{"kind":"null_stmt"}}"#;
    let pair_stmt = |node: &str| format!(r#"{{"kind":"compound","stmts":[{node},{node}]}}"#);
    let case_stmt = |val: &str| {
        format!(r#"{{"kind":"case","value_str":"{val}","sub":{{"kind":"null_stmt"}}}}"#)
    };
    for (bad_stmt, needle) in [
        (make_switch(bool_expr, r#"{"kind":"null_stmt"}"#), "switch on a non-integer"),
        (make_switch(INT32_LIT, &pair_stmt(default_node)), "two default labels"),
        (make_switch(u8_expr, &case_stmt("300")), "does not fit"),
        (case_stmt("0"), "case label outside a switch"),
        (default_node.into(), "case label outside a switch"),
        (r#"{"kind":"break"}"#.into(), "outside a loop or switch"),
        (make_switch(INT32_LIT, r#"{"kind":"continue"}"#), "outside a loop"),
        (pair_stmt(label_node), "defined twice"),
        (r#"{"kind":"goto","label":"missing"}"#.into(), "without a matching label"),
    ] {
        assert_err_msg(lower_c(&[], &[&fn_json("bad", Some(&bad_stmt))]), "Malformed", needle);
    }

    let dtor_rec = rec_json("D", r#","dtor_symbol":"dtor_d""#);
    let dtor_body = r#"{"kind":"compound","stmts":[
    {"kind":"decl_stmt","var_id":1,"name":"x","ty":{"kind":"record","id":"D"},
    "is_const":false,"dtor_symbol":"dtor_d"},
    {"kind":"goto","label":"e"},{"kind":"label","label":"e","sub":{"kind":"null_stmt"}}]}"#;
    let dtor_bundle =
        parse_cxx(&[&dtor_rec], &[&fn_json("g", Some(dtor_body)), &fn_json("dtor_d", None)]);
    assert_err_kind(lower_bundle(&dtor_bundle, &Options::default()), "UnsupportedConstruct");
}

#[test]
fn record_closure_unknown_and_polymorphic_and_global_stub_edges() {
    let ptr_fn = |sym: &str, rec: &str| {
        let param = format!(
            r#"{{"name":"p","ty":{{"kind":"ptr","pointee":{{"kind":"record","id":"{rec}"}},
            "is_const":false,"is_restrict":false,"may_alias":false}},"is_const":false}}"#
        );
        fn_sig_json(sym, &param, r#"{"kind":"direct_ptr"}"#, Some(COMPOUND_EMPTY))
    };
    assert_err_msg(lower_c(&[], &[&ptr_fn("unk", "Ghost")]), "Malformed", "unknown record");
    let poly_rec = rec_json("Poly", r#","is_polymorphic":true"#);
    assert_err_kind(lower_c(&[&poly_rec], &[&ptr_fn("poly", "Poly")]), "UnsupportedConstruct");

    let global_stmt = r#"{"kind":"expr_stmt","expr":{"kind":"cast","ty":{"kind":"int","bits":32,
    "signed":true},"value_category":"prvalue","cast_kind":"lvalue_to_rvalue",
    "sub":{"kind":"global_ref","ty":{"kind":"int","bits":32,"signed":true},
    "value_category":"lvalue","symbol":"g"}}}"#;
    let global_fn = fn_json("fg", Some(global_stmt));
    let collide = fn_json(&format!("{GLOBAL_LOAD_STUB_PREFIX}g"), None);
    assert_err_msg(lower_c(&[], &[&global_fn, &collide]), "Malformed", "collides with a function");
    let partial = lower_c(&[], &[&global_fn]).unwrap();
    assert!(partial.is_partial && partial.bodies.iter().any(|body| body.is_external));
}
