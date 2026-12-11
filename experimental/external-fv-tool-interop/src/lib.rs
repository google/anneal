// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Experimental incubator crate for Anneal external verification tool
//! interoperability: shared specification core, content-addressed digests, and
//! multi-mode state-bridge emitters (runtime checks, proptest, Kani,
//! Stateright, and TLA+/TLC with `_action`, `VIEW`, and per-mutant isolated
//! `BugControl` configs).

pub mod emitters;
pub mod sha256;
pub mod spec_core;

#[cfg(test)]
mod tests {
    use std::{
        collections::BTreeMap,
        path::PathBuf,
        process::Command,
        sync::atomic::{AtomicU64, Ordering},
    };

    use crate::{
        emitters::{
            emit_kani_contract, emit_kani_playback_shim, emit_proptest_harness,
            emit_runtime_checks, emit_stateright_model, emit_tlc_module, fn_contract_slug,
        },
        spec_core::{
            ActionArg, ActionContract, BinOp, ClauseClass, Expr, ExprTy, FnContract, IntTy,
            NamedClause, ParamSpec, ProtocolInvariant, ProtocolSpec, StateBridgeMode, StateField,
            Val,
        },
    };

    static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);
    struct ScopedTempDir(PathBuf);
    impl ScopedTempDir {
        fn new(tag: &str) -> Self {
            let mut builder = std::fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            for _ in 0..64 {
                let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
                let dir = std::env::temp_dir()
                    .join(format!("anneal-ext-fv-{tag}-{}-{n}", std::process::id()));
                match builder.create(&dir) {
                    Ok(()) => return Self(dir),
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => panic!("create private temp dir: {e}"),
                }
            }
            panic!("failed to allocate unique private temp dir");
        }
    }
    impl Drop for ScopedTempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn run_rustc_snippet(tag: &str, src: &str, extra_args: &[&str]) -> bool {
        let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
        if Command::new(&rustc).arg("--version").output().is_err() {
            return false;
        }
        let td = ScopedTempDir::new(tag);
        let rs_path = td.0.join("probe.rs");
        let bin_path = td.0.join("probe_bin");
        std::fs::write(&rs_path, src).expect("write probe.rs");
        let comp = Command::new(&rustc)
            .arg("--edition=2021")
            .args(extra_args)
            .arg(&rs_path)
            .arg("-o")
            .arg(&bin_path)
            .output()
            .expect("invoke rustc");
        assert!(
            comp.status.success(),
            "rustc failed on {tag}:\n{}",
            String::from_utf8_lossy(&comp.stderr)
        );
        let run = Command::new(&bin_path).output().expect("run probe_bin");
        assert!(
            run.status.success(),
            "probe_bin failed on {tag}:\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        true
    }

    pub fn sample_padding_contract() -> FnContract {
        FnContract {
            fn_path: "padding_needed_for".to_string(),
            params: vec![
                ParamSpec { name: "len".to_string(), ty: IntTy::USIZE, power_of_two_guard: false },
                ParamSpec { name: "align".to_string(), ty: IntTy::USIZE, power_of_two_guard: true },
            ],
            return_ty: IntTy::USIZE,
            requires: vec![NamedClause::new(
                "req_pow2",
                Expr::IsPowerOfTwo(Box::new(Expr::Var("align".to_string()))),
            )],
            ensures: vec![
                NamedClause::new(
                    "ens_lt_align",
                    Expr::Binary(
                        BinOp::Lt,
                        Box::new(Expr::Var("ret".to_string())),
                        Box::new(Expr::Var("align".to_string())),
                    ),
                ),
                NamedClause::new(
                    "ens_fin_quant",
                    Expr::ForAllFinite {
                        var: "k".to_string(),
                        domain: vec![1, 2, 4],
                        body: Box::new(Expr::Binary(
                            BinOp::Gt,
                            Box::new(Expr::Var("k".to_string())),
                            Box::new(Expr::Int(0)),
                        )),
                    },
                ),
                NamedClause::new(
                    "ens_ghost_nonexec",
                    Expr::NonExecutable("forall_unbounded_ghost".to_string()),
                ),
            ],
        }
    }

    pub fn sample_dst_layout_protocol(mode: StateBridgeMode) -> ProtocolSpec {
        let mut params = BTreeMap::new();
        params.insert("MaxFields".to_string(), 2);
        ProtocolSpec {
            name: "DstLayout".to_string(),
            state_type: "zerocopy::DstLayout".to_string(),
            state_bridge: mode,
            state_fields: vec![
                StateField { name: "align".into(), ty: "usize".into(), init_expr: "1".into(), rust_init_expr: "1".into() },
                StateField { name: "size".into(), ty: "usize".into(), init_expr: "0".into(), rust_init_expr: "0".into() },
                StateField { name: "fields".into(), ty: "usize".into(), init_expr: "0".into(), rust_init_expr: "0".into() },
                StateField { name: "finalized".into(), ty: "bool".into(), init_expr: "FALSE".into(), rust_init_expr: "false".into() },
            ],
            params,
            actions: vec![
                ActionContract {
                    name: "Extend".to_string(),
                    args: vec![ActionArg { name: "fa".into(), rust_ty: "usize".into(), finite_values: vec![1, 2, 4] }],
                    guard_tla: "finalized = FALSE /\\ fields < MaxFields".to_string(),
                    effect_tla: concat!(
                        "(align' = IF fa > align THEN fa ELSE align)",
                        " /\\ (size' = size + ((fa - (size % fa)) % fa) + fa)",
                        " /\\ (fields' = fields + 1)",
                        " /\\ (finalized' = FALSE)"
                    ).to_string(),
                    bug_effect_tla: None,
                    rust_guard: Some(
                        "!state.finalized && (state.fields as i64) < MaxFields".to_string(),
                    ),
                    rust_handler: Some("super::extend".to_string()),
                    clause_class: ClauseClass::Executable,
                },
                ActionContract {
                    name: "PadToAlign".to_string(),
                    args: vec![],
                    guard_tla: "finalized = FALSE".to_string(),
                    effect_tla: concat!(
                        "(align' = align)",
                        " /\\ (size' = size + ((align - (size % align)) % align))",
                        " /\\ (fields' = fields)",
                        " /\\ (finalized' = TRUE)"
                    ).to_string(),
                    bug_effect_tla: Some(
                        "(align' = align) /\\ (size' = size) /\\ (fields' = fields) /\\ (finalized' = TRUE)".to_string(),
                    ),
                    rust_guard: Some("!state.finalized".to_string()),
                    rust_handler: Some("super::pad_to_align".to_string()),
                    clause_class: ClauseClass::Executable,
                },
            ],
            invariants: vec![
                ProtocolInvariant {
                    name: "FinalAligned".to_string(),
                    tla_body: "finalized => (size % align = 0)".to_string(),
                    rust_predicate: Some("!s.finalized || (s.size % s.align == 0)".to_string()),
                },
                ProtocolInvariant {
                    name: "TlaOnlyGhost".to_string(),
                    tla_body: "fields <= MaxFields".to_string(),
                    rust_predicate: None,
                },
            ],
        }
    }

    #[test]
    fn expr_eval_lowering_parity_and_exhaustive_digests() {
        let div_expr = Expr::Binary(
            BinOp::Div,
            Box::new(Expr::Var("a".into())),
            Box::new(Expr::Var("d".into())),
        );
        let rem_expr = Expr::Binary(
            BinOp::Rem,
            Box::new(Expr::Var("a".into())),
            Box::new(Expr::Var("d".into())),
        );
        let env = BTreeMap::from([("a".into(), Val::Int(-128)), ("d".into(), Val::Int(-1))]);
        let vt_i8 = BTreeMap::from([
            ("a".into(), ExprTy::Int(IntTy::I8)),
            ("d".into(), ExprTy::Int(IntTy::I8)),
        ]);

        assert!(div_expr.eval(&env, &vt_i8).is_err());
        assert!(rem_expr.eval(&env, &vt_i8).is_err());
        assert_eq!(Expr::Math(Box::new(div_expr.clone())).eval(&env, &vt_i8), Ok(Val::Int(128)));
        assert_eq!(Expr::Math(Box::new(rem_expr)).eval(&env, &vt_i8), Ok(Val::Int(0)));

        let guarded = Expr::Binary(
            BinOp::Implies,
            Box::new(Expr::Binary(
                BinOp::Ne,
                Box::new(Expr::Var("d".into())),
                Box::new(Expr::Int(0)),
            )),
            Box::new(Expr::Binary(BinOp::Eq, Box::new(div_expr), Box::new(Expr::Int(0)))),
        );
        let zero_env = BTreeMap::from([("a".into(), Val::Int(1)), ("d".into(), Val::Int(0))]);
        assert_eq!(guarded.eval(&zero_env, &vt_i8), Ok(Val::Bool(true)));

        let vt = BTreeMap::from([
            ("a".into(), ExprTy::Int(IntTy::U8)),
            ("b".into(), ExprTy::Int(IntTy::U8)),
            ("x".into(), ExprTy::Int(IntTy::U32)),
            ("y".into(), ExprTy::Int(IntTy::U32)),
            ("flag".into(), ExprTy::Bool),
        ]);
        let math_pow2_and_bool = Expr::Math(Box::new(Expr::Binary(
            BinOp::And,
            Box::new(Expr::Var("flag".into())),
            Box::new(Expr::IsPowerOfTwo(Box::new(Expr::Binary(
                BinOp::Add,
                Box::new(Expr::Var("a".into())),
                Box::new(Expr::Var("b".into())),
            )))),
        )));
        let wide_env = BTreeMap::from([
            ("a".into(), Val::Int(200)),
            ("b".into(), Val::Int(56)),
            ("flag".into(), Val::Bool(true)),
        ]);
        assert_eq!(math_pow2_and_bool.eval(&wide_env, &vt), Ok(Val::Bool(true)));
        let lowered = math_pow2_and_bool.to_rust_bool_expr(&vt).expect("lower math");
        assert!(!lowered.contains("(flag as i128)"));
        assert!(lowered.contains("let __v: i128"));

        // Differential mixed-width clause parity: (a+b >= a) && (x+y >= x).
        let mixed_clause = Expr::Binary(
            BinOp::And,
            Box::new(Expr::Binary(
                BinOp::Ge,
                Box::new(Expr::Binary(
                    BinOp::Add,
                    Box::new(Expr::Var("a".into())),
                    Box::new(Expr::Var("b".into())),
                )),
                Box::new(Expr::Var("a".into())),
            )),
            Box::new(Expr::Binary(
                BinOp::Ge,
                Box::new(Expr::Binary(
                    BinOp::Add,
                    Box::new(Expr::Var("x".into())),
                    Box::new(Expr::Var("y".into())),
                )),
                Box::new(Expr::Var("x".into())),
            )),
        );
        let ok_mixed = BTreeMap::from([
            ("a".into(), Val::Int(100)),
            ("b".into(), Val::Int(100)),
            ("x".into(), Val::Int(200)),
            ("y".into(), Val::Int(100)),
        ]);
        let trap_mixed = BTreeMap::from([
            ("a".into(), Val::Int(200)),
            ("b".into(), Val::Int(100)),
            ("x".into(), Val::Int(200)),
            ("y".into(), Val::Int(100)),
        ]);
        assert_eq!(mixed_clause.eval(&ok_mixed, &vt), Ok(Val::Bool(true)));
        assert!(mixed_clause.eval(&trap_mixed, &vt).is_err());
        let mixed_lowered = mixed_clause.to_rust_bool_expr(&vt).expect("lower mixed");
        let mixed_probe = format!(
            "\
fn eval_c(a: u8, b: u8, x: u32, y: u32) -> bool {{
    {mixed_lowered}
}}
fn main() {{
    assert!(eval_c(100, 100, 200, 100));
    assert!(std::panic::catch_unwind(|| eval_c(200, 100, 200, 100)).is_err());
}}
"
        );
        let _ =
            run_rustc_snippet("mixed_width_parity", &mixed_probe, &["-C", "overflow-checks=no"]);

        // Non-boolean clause rejected by to_rust_bool_expr & lower_fn_clauses.
        assert!(Expr::Var("a".into()).to_rust_bool_expr(&vt).is_err());
        let mut non_bool_c = sample_padding_contract();
        non_bool_c.requires.push(NamedClause::new("req_non_bool", Expr::Var("len".into())));
        let nb_rt = emit_runtime_checks(&non_bool_c).expect("non bool emit");
        assert!(nb_rt.unchecked_clauses.contains(&("req_non_bool".into(), "not_lowered".into())));

        // Static type checking rejects ill-typed, mixed-width narrow, signed
        // narrow IsPowerOfTwo, requires-with-ret, wide/narrow mixed, and u128
        // wide lowering.
        assert!(Expr::Not(Box::new(Expr::Var("a".into()))).to_rust_expr(&vt).is_err());
        assert!(Expr::Binary(
            BinOp::Lt,
            Box::new(Expr::Var("flag".into())),
            Box::new(Expr::Bool(true))
        )
        .to_rust_expr(&vt)
        .is_err());
        assert!(Expr::Binary(
            BinOp::WrappingAdd(IntTy::U8),
            Box::new(Expr::Var("flag".into())),
            Box::new(Expr::Int(1))
        )
        .to_rust_expr(&vt)
        .is_err());
        let vt_mixed = BTreeMap::from([
            ("x".into(), ExprTy::Int(IntTy::U8)),
            ("s".into(), ExprTy::Int(IntTy::I8)),
            ("ret".into(), ExprTy::Int(IntTy::U32)),
        ]);
        assert!(Expr::Binary(
            BinOp::Ge,
            Box::new(Expr::Var("ret".into())),
            Box::new(Expr::Var("x".into()))
        )
        .to_rust_expr(&vt_mixed)
        .is_err());
        assert!(Expr::IsPowerOfTwo(Box::new(Expr::Var("s".into())))
            .to_rust_expr(&vt_mixed)
            .is_err());
        let mut bad_req_ret = sample_padding_contract();
        bad_req_ret.requires.push(NamedClause::new(
            "req_uses_ret",
            Expr::Binary(BinOp::Gt, Box::new(Expr::Var("ret".into())), Box::new(Expr::Int(0))),
        ));
        let bad_req_rt = emit_runtime_checks(&bad_req_ret).expect("emit req ret");
        assert!(bad_req_rt
            .unchecked_clauses
            .contains(&("req_uses_ret".into(), "not_lowered".into())));
        let mixed_wide = Expr::Binary(
            BinOp::Eq,
            Box::new(Expr::Binary(
                BinOp::Add,
                Box::new(Expr::Math(Box::new(Expr::Var("a".into())))),
                Box::new(Expr::Int(1)),
            )),
            Box::new(Expr::Int(256)),
        );
        assert!(mixed_wide.to_rust_expr(&vt).is_err());
        let u128_ty = IntTy { bits: 128, signed: false, pointer_sized: false };
        let u128_contract = FnContract {
            fn_path: "id_u128".into(),
            params: vec![ParamSpec { name: "x".into(), ty: u128_ty, power_of_two_guard: false }],
            return_ty: u128_ty,
            requires: vec![],
            ensures: vec![
                NamedClause::new(
                    "ens_u128_math",
                    Expr::Math(Box::new(Expr::Binary(
                        BinOp::Le,
                        Box::new(Expr::Var("ret".into())),
                        Box::new(Expr::Int(100)),
                    ))),
                ),
                NamedClause::new(
                    "ens_u128_narrow",
                    Expr::Binary(
                        BinOp::Ge,
                        Box::new(Expr::Binary(
                            BinOp::Add,
                            Box::new(Expr::Var("x".into())),
                            Box::new(Expr::Var("x".into())),
                        )),
                        Box::new(Expr::Var("x".into())),
                    ),
                ),
            ],
        };
        let u128_rt = emit_runtime_checks(&u128_contract).expect("u128 emit");
        assert!(u128_rt.checked_clauses.is_empty());
        assert!(u128_rt
            .unchecked_clauses
            .contains(&("ens_u128_math".into(), "not_lowered".into())));
        assert!(u128_rt
            .unchecked_clauses
            .contains(&("ens_u128_narrow".into(), "not_lowered".into())));

        let narrow_add =
            Expr::Binary(BinOp::Add, Box::new(Expr::Int(1)), Box::new(Expr::Var("a".into())))
                .to_rust_expr(&vt)
                .expect("lower narrow add");
        let probe = format!(
            "\
fn main() {{
    let a: u8 = 200;
    let b: u8 = 56;
    let flag: bool = true;
    assert!({lowered});
    assert_eq!({narrow_add}, 201u8);
}}
"
        );
        let _ = run_rustc_snippet("expr_parity", &probe, &["-C", "overflow-checks=no"]);

        // Untyped narrow comparisons fail in both eval and lowering (constants
        // belong inside Expr::Math), and Math(WrappingAdd(U8, i128::MAX, 1))
        // matches Rust's wrapping cast without i128 overflow.
        let untyped_cmp =
            Expr::Binary(BinOp::Lt, Box::new(Expr::Int(0)), Box::new(Expr::Int(3_000_000_000)));
        assert!(untyped_cmp.to_rust_expr(&vt).is_err());
        assert!(untyped_cmp.eval(&ok_mixed, &vt).is_err());
        assert_eq!(Expr::Math(Box::new(untyped_cmp)).eval(&ok_mixed, &vt), Ok(Val::Bool(true)));
        let wrap_max = Expr::Math(Box::new(Expr::Binary(
            BinOp::WrappingAdd(IntTy::U8),
            Box::new(Expr::Int(i128::MAX)),
            Box::new(Expr::Int(1)),
        )));
        assert_eq!(wrap_max.eval(&ok_mixed, &vt), Ok(Val::Int(0)));
        // Negative literals in WrappingAdd compile and match eval (parentheses
        // around casts beat Rust's unary-minus/`as` precedence).
        let wrap_neg_u8 = Expr::Math(Box::new(Expr::Binary(
            BinOp::WrappingAdd(IntTy::U8),
            Box::new(Expr::Int(-1)),
            Box::new(Expr::Int(1)),
        )));
        let wrap_min_i8_math = Expr::Math(Box::new(Expr::Binary(
            BinOp::WrappingAdd(IntTy::I8),
            Box::new(Expr::Int(i128::MIN)),
            Box::new(Expr::Int(1)),
        )));
        let wrap_min_i8_narrow = Expr::Binary(
            BinOp::WrappingAdd(IntTy::I8),
            Box::new(Expr::Int(-128)),
            Box::new(Expr::Int(1)),
        );
        let wrap_u32_max = Expr::Binary(
            BinOp::WrappingAdd(IntTy::U32),
            Box::new(Expr::Int(u32::MAX as i128)),
            Box::new(Expr::Int(1)),
        );
        let wrap_u64_max = Expr::Binary(
            BinOp::WrappingAdd(IntTy::U64),
            Box::new(Expr::Int(u64::MAX as i128)),
            Box::new(Expr::Int(1)),
        );
        let i64_ty = IntTy { bits: 64, signed: true, pointer_sized: false };
        let wrap_i64_min = Expr::Binary(
            BinOp::WrappingAdd(i64_ty),
            Box::new(Expr::Int(i64::MIN as i128)),
            Box::new(Expr::Int(-1)),
        );
        assert_eq!(wrap_neg_u8.eval(&ok_mixed, &vt), Ok(Val::Int(0)));
        assert_eq!(wrap_min_i8_math.eval(&ok_mixed, &vt), Ok(Val::Int(1)));
        assert_eq!(wrap_min_i8_narrow.eval(&ok_mixed, &vt), Ok(Val::Int(-127)));
        assert_eq!(wrap_u32_max.eval(&ok_mixed, &vt), Ok(Val::Int(0)));
        assert_eq!(wrap_u64_max.eval(&ok_mixed, &vt), Ok(Val::Int(0)));
        assert_eq!(wrap_i64_min.eval(&ok_mixed, &vt), Ok(Val::Int(i64::MAX as i128)));
        let wrap_probe = format!(
            "\
fn main() {{
    assert_eq!({}, 0_i128);
    assert_eq!({}, 1_i128);
    assert_eq!({}, -127_i8);
    assert_eq!({}, 0_u32);
    assert_eq!({}, 0_u64);
    assert_eq!({}, i64::MAX);
}}
",
            wrap_neg_u8.to_rust_expr(&vt).expect("wrap neg u8"),
            wrap_min_i8_math.to_rust_expr(&vt).expect("wrap min i8 math"),
            wrap_min_i8_narrow.to_rust_expr(&vt).expect("wrap min i8 narrow"),
            wrap_u32_max.to_rust_expr(&vt).expect("wrap u32 max"),
            wrap_u64_max.to_rust_expr(&vt).expect("wrap u64 max"),
            wrap_i64_min.to_rust_expr(&vt).expect("wrap i64 min"),
        );
        let _ = run_rustc_snippet("wrapping_add_neg_parity", &wrap_probe, &[]);
        // Runtime env checks reject out-of-range narrow values & wrong Val tag.
        let oob_env = BTreeMap::from([("a".into(), Val::Int(300))]);
        assert!(Expr::Var("a".into()).eval(&oob_env, &vt).is_err());
        let bad_tag_env = BTreeMap::from([("a".into(), Val::Bool(true))]);
        assert!(Expr::Var("a".into()).eval(&bad_tag_env, &vt).is_err());
        // eval enforces the same narrow literal/type checks as to_rust_expr.
        let bad_lit_mul =
            Expr::Binary(BinOp::Mul, Box::new(Expr::Var("a".into())), Box::new(Expr::Int(1000)));
        assert!(bad_lit_mul.eval(&ok_mixed, &vt).is_err());
        let bad_mixed_eq = Expr::Binary(
            BinOp::Eq,
            Box::new(Expr::Var("a".into())),
            Box::new(Expr::Var("x".into())),
        );
        assert!(bad_mixed_eq.eval(&ok_mixed, &vt).is_err());

        // IntTy pointer-width digest sensitivity: 32-bit vs 64-bit usize.
        let usize32 = IntTy { bits: 32, signed: false, pointer_sized: true };
        let usize64 = IntTy { bits: 64, signed: false, pointer_sized: true };
        let c64 = sample_padding_contract();
        let mut c32 = c64.clone();
        c32.return_ty = usize32;
        assert_ne!(c64.spec_closure_sha256(), c32.spec_closure_sha256());
        assert_ne!(
            Expr::Binary(
                BinOp::WrappingAdd(usize32),
                Box::new(Expr::Int(1)),
                Box::new(Expr::Int(1))
            )
            .canonical_repr(),
            Expr::Binary(
                BinOp::WrappingAdd(usize64),
                Box::new(Expr::Int(1)),
                Box::new(Expr::Int(1))
            )
            .canonical_repr()
        );
        assert_ne!(Expr::Var("true".into()).canonical_repr(), Expr::Bool(true).canonical_repr());
        assert_ne!(
            Expr::Var("math(x)".into()).canonical_repr(),
            Expr::Math(Box::new(Expr::Var("x".into()))).canonical_repr()
        );
    }

    #[test]
    fn emitters_validate_idents_lower_real_code_and_isolate_mutants() {
        let contract = sample_padding_contract();
        let rt = emit_runtime_checks(&contract).expect("runtime checks");
        assert_eq!(rt.spec_digest, contract.spec_closure_sha256());
        assert!(rt.files[0].1.contains("assert!((align).is_power_of_two()"));
        assert!(rt
            .unchecked_clauses
            .contains(&("ens_fin_quant".into(), "finitely_quantified_clause".into())));
        assert!(rt
            .unchecked_clauses
            .contains(&("ens_ghost_nonexec".into(), "non_executable_clause".into())));

        let pt = emit_proptest_harness(&contract, 256).expect("proptest");
        assert!(pt.files[0].1.contains("1usize << k"));
        assert!(pt.files[0].1.contains("prop_assume!((align).is_power_of_two());"));
        assert_eq!(pt.assumed_clauses, vec!["req_pow2".to_string()]);
        assert_eq!(pt.checked_clauses, vec!["ens_lt_align".to_string()]);

        // Requires-only contract yields empty checked_clauses in proptest/Kani.
        let mut req_only = contract.clone();
        req_only.ensures.clear();
        let pt_req = emit_proptest_harness(&req_only, 16).expect("pt req only");
        let kani_req = emit_kani_contract(&req_only, None).expect("kani req only");
        assert!(pt_req.checked_clauses.is_empty() && pt_req.assumed_clauses == ["req_pow2"]);
        assert!(kani_req.checked_clauses.is_empty() && kani_req.assumed_clauses == ["req_pow2"]);
        let rt_req = emit_runtime_checks(&req_only).expect("rt req only");
        assert_eq!(rt_req.checked_clauses, vec!["req_pow2".to_string()]);

        let kani = emit_kani_contract(&contract, None).expect("kani");
        let (_, kani_shim) = emit_kani_playback_shim();
        let pad_slug = fn_contract_slug("padding_needed_for");
        assert_eq!(kani.files[0].0, format!("kani_contract_{pad_slug}.rs"));
        assert!(kani.files[0]
            .1
            .contains(&format!("pub fn contract_{pad_slug}(len: usize, align: usize) -> usize")));
        assert!(kani.files[0].1.contains(&format!(
            "#[cfg_attr(kani, kani::proof_for_contract(contract_{pad_slug}))]"
        )));

        // Two distinct contracts coexist cleanly in one crate with unique
        // filenames, unique statics, and one shared playback shim.
        let small_contract = FnContract {
            fn_path: "add_u8_u32".into(),
            params: vec![
                ParamSpec { name: "x".into(), ty: IntTy::U8, power_of_two_guard: false },
                ParamSpec { name: "y".into(), ty: IntTy::U32, power_of_two_guard: false },
            ],
            return_ty: IntTy::U32,
            requires: vec![],
            ensures: vec![NamedClause::new(
                "ens_ge_y",
                Expr::Binary(
                    BinOp::Ge,
                    Box::new(Expr::Var("ret".into())),
                    Box::new(Expr::Var("y".into())),
                ),
            )],
        };
        let add_slug = fn_contract_slug("add_u8_u32");
        let kani_small = emit_kani_contract(&small_contract, None).expect("kani u8/u32");
        let rt_small = emit_runtime_checks(&small_contract).expect("rt small");
        assert_ne!(rt.files[0].0, rt_small.files[0].0);
        assert_ne!(kani.files[0].0, kani_small.files[0].0);
        // Slug mangling is injective across `::` vs `_` and ASCII case.
        assert_ne!(fn_contract_slug("a::b_c"), fn_contract_slug("a_b::c"));
        assert_ne!(
            fn_contract_slug("foo").to_ascii_uppercase(),
            fn_contract_slug("Foo").to_ascii_uppercase()
        );
        let combined_kani_probe = format!(
            "\
pub fn padding_needed_for(len: usize, align: usize) -> usize {{
    len.wrapping_neg() & (align - 1)
}}
pub fn add_u8_u32(x: u8, y: u32) -> u32 {{
    y.wrapping_add(x as u32)
}}
{kani_shim}
{kani_pad}
{kani_add}
#[test]
fn run_both_playbacks() {{
    kani::concrete_playback_run(
        vec![0usize.to_le_bytes().to_vec(), 4usize.to_le_bytes().to_vec()],
        verify_{pad_slug},
    );
    kani::concrete_playback_run(
        vec![vec![5u8], 10u32.to_le_bytes().to_vec()],
        verify_{add_slug},
    );
}}
",
            kani_pad = kani.files[0].1,
            kani_add = kani_small.files[0].1,
        );
        let _ = run_rustc_snippet("kani_coexist_playback", &combined_kani_probe, &["--test"]);
        let combined_rt_probe = format!(
            "\
pub fn padding_needed_for(len: usize, align: usize) -> usize {{
    len.wrapping_neg() & (align - 1)
}}
pub fn add_u8_u32(x: u8, y: u32) -> u32 {{
    y.wrapping_add(x as u32)
}}
{rt_pad}
{rt_add}
fn main() {{
    assert_eq!(checked_{pad_slug}(3, 8), 5);
    assert_eq!(checked_{add_slug}(5, 10), 15);
}}
",
            rt_pad = rt.files[0].1,
            rt_add = rt_small.files[0].1,
        );
        let _ = run_rustc_snippet(
            "runtime_coexist_compile",
            &combined_rt_probe,
            &["--cfg", "anneal_checks"],
        );

        let mut bad_ident = contract.clone();
        bad_ident.params[0].name = "len; panic!()".to_string();
        assert!(emit_runtime_checks(&bad_ident).is_err());
        assert!(emit_proptest_harness(&bad_ident, 8).is_err());
        assert!(emit_kani_contract(&bad_ident, None).is_err());
        let mut bad_ret = contract.clone();
        bad_ret.params[0].name = "ret".to_string();
        assert!(emit_kani_contract(&bad_ret, None).is_err());
        // Duplicate param names, invalid IntTy widths, keywords, and `_` fail.
        let mut dup_param = contract.clone();
        dup_param.params[1].name = "len".to_string();
        dup_param.params[1].power_of_two_guard = false;
        assert!(emit_runtime_checks(&dup_param).is_err());
        let mut bad_width = contract.clone();
        bad_width.return_ty = IntTy { bits: 24, signed: false, pointer_sized: false };
        assert!(emit_runtime_checks(&bad_width).is_err());
        let bad_ptr8 = IntTy { bits: 8, signed: false, pointer_sized: true };
        assert!(bad_ptr8.wrap_value(1).is_err());
        assert!(crate::spec_core::validate_ident("_").is_err());
        assert!(crate::spec_core::validate_ident("_1").is_err());
        assert!(crate::spec_core::validate_ident("match").is_err());
        assert!(crate::spec_core::validate_ident("Some").is_err());
        assert!(crate::spec_core::validate_ident("None").is_err());
        assert!(crate::spec_core::validate_ident("Ok").is_err());
        assert!(crate::spec_core::validate_ident("Err").is_err());
        // Conflicting pointer widths fail closed; consistent usize emits
        // compile-time `usize::BITS` assertion in all 3 FnContract emitters.
        assert!(rt.files[0].1.contains("assert!(usize::BITS == 64);"));
        assert!(pt.files[0].1.contains("assert!(usize::BITS == 64);"));
        assert!(kani.files[0].1.contains("assert!(usize::BITS == 64);"));
        let mut mixed_ptr = contract.clone();
        mixed_ptr.return_ty = IntTy { bits: 32, signed: false, pointer_sized: true };
        assert!(emit_runtime_checks(&mixed_ptr).is_err());
        assert!(emit_proptest_harness(&mixed_ptr, 8).is_err());
        assert!(emit_kani_contract(&mixed_ptr, None).is_err());
        assert!(crate::spec_core::validate_rust_path("super::extend").is_ok());
        assert!(crate::spec_core::validate_rust_path("self::super::extend").is_ok());
        assert!(crate::spec_core::validate_rust_path("foo::super").is_err());
        assert!(crate::spec_core::validate_rust_path("foo::crate::bar").is_err());
        assert!(crate::spec_core::validate_rust_path("crate::super::bar").is_err());
        // Callee shadowing, cases == 0, TLA+ keywords/WF_, {name}Model param,
        // and action-arg collisions with module globals fail closed.
        let mut shadow_fn = contract.clone();
        shadow_fn.params[0].name = "padding_needed_for".to_string();
        assert!(emit_runtime_checks(&shadow_fn).is_err());
        assert!(emit_proptest_harness(&contract, 0).is_err());
        let mut tla_kw = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        tla_kw.invariants[0].name = "DOMAIN".to_string();
        assert!(emit_tlc_module(&tla_kw).is_err());
        let mut prove_kw = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        prove_kw.invariants[0].name = "PROVE".to_string();
        assert!(emit_tlc_module(&prove_kw).is_err());
        let mut dup_clause = contract.clone();
        dup_clause.ensures.push(NamedClause::new("req_pow2", Expr::Bool(true)));
        assert!(emit_runtime_checks(&dup_clause).is_err());
        assert!(emit_proptest_harness(&dup_clause, 8).is_err());
        assert!(emit_kani_contract(&dup_clause, None).is_err());
        let mut cfg_kw = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        cfg_kw.invariants[0].name = "INVARIANT".to_string();
        assert!(emit_tlc_module(&cfg_kw).is_err());
        let mut wf_act = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        wf_act.actions[0].name = "WF_Extend".to_string();
        assert!(emit_tlc_module(&wf_act).is_err());
        let mut model_param = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        model_param.params.insert("DstLayoutModel".into(), 1);
        assert!(emit_stateright_model(&model_param).is_err());
        let mut arg_global = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        arg_global.actions[0].args[0].name = "align".to_string();
        assert!(emit_tlc_module(&arg_global).is_err());
        // Contractless Kani bundle falls back to `kani::proof` (not
        // `proof_for_contract`).
        let mut empty_c = contract.clone();
        empty_c.params[1].power_of_two_guard = false;
        empty_c.requires.clear();
        empty_c.ensures.clear();
        let kani_empty = emit_kani_contract(&empty_c, None).expect("empty kani");
        assert!(kani_empty.files[0].1.contains("#[cfg_attr(kani, kani::proof)]\n"));
        assert!(!kani_empty.files[0].1.contains("proof_for_contract"));
        // Protocol reserved/shadowing/duplicate identifiers fail closed.
        let mut shadow_arg = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        shadow_arg.actions[0].args[0].name = "next".to_string();
        assert!(emit_stateright_model(&shadow_arg).is_err());
        let mut dup_field = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        dup_field.state_fields.push(dup_field.state_fields[0].clone());
        assert!(emit_stateright_model(&dup_field).is_err());
        let mut res_inv = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        res_inv.invariants[0].name = "View".to_string();
        assert!(emit_tlc_module(&res_inv).is_err());
        // Typed Stateright domain slices allow method calls on action args.
        let mut method_guard = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        method_guard.actions[0].rust_guard = Some(
            "!state.finalized && fa.is_power_of_two() && (state.fields as i64) < MaxFields".into(),
        );
        let sr_mg = emit_stateright_model(&method_guard).expect("method guard");
        assert!(sr_mg.files[0].1.contains("let __dom: &[usize] = &[1, 2, 4]"));
        // power_of_two_guard without a matching IsPowerOfTwo requires clause is
        // rejected uniformly across all FnContract emitters.
        let mut guard_no_req = contract.clone();
        guard_no_req.requires.clear();
        assert!(emit_runtime_checks(&guard_no_req).is_err());
        assert!(emit_proptest_harness(&guard_no_req, 8).is_err());
        assert!(emit_kani_contract(&guard_no_req, None).is_err());
        let mut weird = contract.clone();
        weird.ensures[0].name = "a\" { } \\ b".to_string();
        assert!(emit_runtime_checks(&weird).expect("quote").files[0]
            .1
            .contains("\"ensures clause `a\\\" { } \\\\ b` failed\""));

        for mode in [
            StateBridgeMode::InCrateView,
            StateBridgeMode::ModelViewTrait,
            StateBridgeMode::ShadowWrapper,
        ] {
            let sr = emit_stateright_model(&sample_dst_layout_protocol(mode)).expect("sr");
            assert!(sr.files[0].1.contains("pub const MaxFields: i64 = 2;"));
            assert!(sr.files[0].1.contains("super::extend(&mut next, fa);"));
            assert!(sr.files[0]
                .1
                .contains("next.last_action = ::core::option::Option::Some(\"Extend\");"));
            assert!(!sr.files[0].1.contains("Some(state.clone())"));
            if mode == StateBridgeMode::ShadowWrapper {
                assert!(!sr.checked_clauses.contains(&"inv:FinalAligned".to_string()));
                assert!(sr
                    .unchecked_clauses
                    .contains(&("inv:FinalAligned".into(), "partial_field_observability".into())));
                let tlc_sw = emit_tlc_module(&sample_dst_layout_protocol(mode)).expect("tlc sw");
                assert!(!tlc_sw.checked_clauses.contains(&"inv:FinalAligned".to_string()));
                assert!(tlc_sw
                    .unchecked_clauses
                    .contains(&("inv:FinalAligned".into(), "partial_field_observability".into())));
            } else {
                assert!(sr.checked_clauses.contains(&"inv:FinalAligned".to_string()));
                assert!(sr
                    .unchecked_clauses
                    .contains(&("inv:TlaOnlyGhost".into(), "not_lowered".into())));
            }
            if mode == StateBridgeMode::InCrateView {
                assert!(sr.files[0].1.contains("#[cfg(all(test, anneal_model_view))]\n#[allow(missing_docs, unreachable_pub)]\npub mod dstlayout_model {"));
            }
        }

        // Changing ProtocolSpec.params alters both Stateright and TLC outputs.
        let mut p3 = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        p3.params.insert("MaxFields".into(), 3);
        let sr3 = emit_stateright_model(&p3).expect("sr p3");
        let tlc3 = emit_tlc_module(&p3).expect("tlc p3");
        assert!(sr3.files[0].1.contains("pub const MaxFields: i64 = 3;"));
        assert!(tlc3.files[1].1.contains("CONSTANT MaxFields = 3\n"));

        // NonExecutable TLC action (even with empty finite_values) is omitted
        // from Next and demotes invariants.
        let mut nonexec_proto = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        nonexec_proto.actions[0].clause_class = ClauseClass::NonExecutable;
        nonexec_proto.actions[0].args[0].finite_values.clear();
        let tlc_ne = emit_tlc_module(&nonexec_proto).expect("tlc nonexec");
        assert!(!tlc_ne.files[0].1.contains("Extend(fa) =="));
        assert!(tlc_ne
            .unchecked_clauses
            .contains(&("action:Extend".into(), "non_executable_clause".into())));
        assert!(!tlc_ne.checked_clauses.contains(&"inv:FinalAligned".to_string()));
        assert!(tlc_ne
            .unchecked_clauses
            .contains(&("inv:FinalAligned".into(), "partial_action_coverage".into())));

        // Compile-and-run emitted Stateright model against a mock rlib.
        let sr_bundle =
            emit_stateright_model(&sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait))
                .expect("sr");
        let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
        if Command::new(&rustc).arg("--version").output().is_ok() {
            let td = ScopedTempDir::new("stateright_crate");
            let (lib_rs, rlib) = (td.0.join("stateright.rs"), td.0.join("libstateright.rlib"));
            let mock_stateright = r#"
pub trait Model: Sized {
    type State: Clone;
    type Action;
    fn init_states(&self) -> Vec<Self::State>;
    fn actions(&self, s: &Self::State, a: &mut Vec<Self::Action>);
    fn next_state(&self, s: &Self::State, a: Self::Action) -> Option<Self::State>;
    fn properties(&self) -> Vec<Property<Self>>;
}
pub struct Property<M: Model> {
    pub is_always: bool,
    pub check: Box<dyn Fn(&M, &M::State) -> bool>,
}
impl<M: Model> Property<M> {
    pub fn always(_: &'static str, f: impl Fn(&M, &M::State) -> bool + 'static) -> Self {
        Self { is_always: true, check: Box::new(f) }
    }
    pub fn sometimes(_: &'static str, f: impl Fn(&M, &M::State) -> bool + 'static) -> Self {
        Self { is_always: false, check: Box::new(f) }
    }
}
"#;
            std::fs::write(&lib_rs, mock_stateright).expect("write mock stateright");
            assert!(Command::new(&rustc)
                .args(["--edition=2021", "--crate-type=lib", "--crate-name=stateright"])
                .arg(&lib_rs)
                .arg("-o")
                .arg(&rlib)
                .status()
                .expect("rustc")
                .success());
            let sr_probe = format!(
                "\
{sr_src}
pub fn extend(s: &mut dstlayout_model::DstLayoutState, fa: usize) {{
    if fa > s.align {{
        s.align = fa;
    }}
    s.size += ((fa - (s.size % fa)) % fa) + fa;
    s.fields += 1;
}}
pub fn pad_to_align(s: &mut dstlayout_model::DstLayoutState) {{
    s.size += (s.align - (s.size % s.align)) % s.align;
    s.finalized = true;
}}
fn main() {{
    use stateright::Model;
    let m = dstlayout_model::DstLayoutModel;
    let mut q = m.init_states();
    let mut seen = std::collections::HashSet::new();
    let mut states = Vec::new();
    while let Some(st) = q.pop() {{
        if !seen.insert(st.clone()) {{
            continue;
        }}
        let mut a = Vec::new();
        m.actions(&st, &mut a);
        for act in a {{
            if let Some(n) = m.next_state(&st, act) {{
                q.push(n);
            }}
        }}
        states.push(st);
    }}
    assert!(states.len() > 10);
    for p in m.properties() {{
        if p.is_always {{
            assert!(states.iter().all(|s| (p.check)(&m, s)));
        }} else {{
            assert!(states.iter().any(|s| (p.check)(&m, s)));
        }}
    }}
}}
",
                sr_src = sr_bundle.files[0].1
            );
            let ext = format!("stateright={}", rlib.display());
            assert!(run_rustc_snippet("stateright_model_compile", &sr_probe, &["--extern", &ext]));
        }

        let mut unguarded = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        unguarded.actions[0].rust_guard = None;
        unguarded.actions[1].rust_guard = None;
        let sr_un = emit_stateright_model(&unguarded).expect("unguarded");
        assert!(sr_un.checked_clauses.is_empty());
        assert!(sr_un
            .unchecked_clauses
            .contains(&("inv:FinalAligned".into(), "no_lowered_actions".into())));

        // Partial action lowering moves invariants to partial_action_coverage.
        let mut partial_sr_proto = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        partial_sr_proto.actions[1].rust_handler = None;
        let sr_part = emit_stateright_model(&partial_sr_proto).expect("partial sr");
        assert!(!sr_part.checked_clauses.contains(&"inv:FinalAligned".to_string()));
        assert!(sr_part
            .unchecked_clauses
            .contains(&("inv:FinalAligned".into(), "partial_action_coverage".into())));

        let mut multi = sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait);
        multi.actions[0].args.push(ActionArg {
            name: "sz".into(),
            rust_ty: "usize".into(),
            finite_values: vec![1, 4],
        });
        multi.actions[0].bug_effect_tla = Some("(align' = align) /\\ (size' = size) /\\ (fields' = fields + 1) /\\ (finalized' = FALSE)".into());
        let sr_multi = emit_stateright_model(&multi).expect("sr multi");
        assert!(sr_multi.files[0].1.contains("Extend(usize, usize)"));
        assert!(sr_multi.files[0].1.contains("DstLayoutAction::Extend(fa, sz)"));
        let tlc_multi = emit_tlc_module(&multi).expect("tlc multi");
        assert_eq!(tlc_multi.files.len(), 4);
        assert_eq!(tlc_multi.files[1].0, "DstLayout.cfg");
        assert_eq!(tlc_multi.files[2].0, "DstLayoutExtendBugControl.cfg");
        assert_eq!(tlc_multi.files[3].0, "DstLayoutPadToAlignBugControl.cfg");
        assert!(tlc_multi.files[0].1.contains("NextExtendBugControl =="));
        assert!(tlc_multi.files[0].1.contains("NextPadToAlignBugControl =="));
        assert!(!tlc_multi.files[0].1.contains("NextBugControl =="));
        assert!(tlc_multi.files[1].1.contains("INIT Init\nNEXT Next\nVIEW View\n"));
        assert!(tlc_multi.files[1].1.contains("INVARIANT FinalAligned\n"));
        assert!(tlc_multi.files[2].1.contains("NEXT NextExtendBugControl\nVIEW View\n"));
        assert!(tlc_multi.files[3].1.contains("NEXT NextPadToAlignBugControl\nVIEW View\n"));
        let dst_tlc = emit_tlc_module(&sample_dst_layout_protocol(StateBridgeMode::ModelViewTrait))
            .expect("dst tlc");
        assert_eq!(dst_tlc.files[0].1, include_str!("../fixtures/DstLayout.golden.tla"));
    }
}
