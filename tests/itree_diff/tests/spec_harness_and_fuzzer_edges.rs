// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `spec`, `fuzzer`, and `corpus::sources` in
//! `anneal-itree-diff`.

#![forbid(unsafe_code)]

use std::{env, fs};

use anneal_itree_diff::{
    corpus::curated_corpus,
    fuzzer::{
        DeterministicRng, FuzzArithOp, FuzzProgram, FuzzStep, MutatorKind, generate_fuzz_batch,
    },
    outcome::{IntKind, SpineCompareMode, TerminalOutcome},
    rustc_runner::{
        RustcRunner, build_rustc_compile_invocation_with_env, build_rustc_run_invocation_with_env,
        run_supervised_with_prefix,
    },
    spec::{
        CaseCategory, ExpectedCaseClass, LeanProgramSpec, ReturnShape, TraceTestCase,
        parse_pre_abort_stdout, render_standalone_rust_harness,
        render_standalone_rust_harness_with_relations,
    },
    trace_observer::{EnvAction, EnvSchedule, PRE_ABORT_JSON_PREFIX},
};

fn splitmix_step(seed: u64, steps: usize) -> u64 {
    let mut state = seed ^ 0x9E37_79B9_7F4A_7C15;
    let mut out = 0;
    for _ in 0..steps {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        out = z ^ (z >> 31);
    }
    out
}

fn minimal_case(spec: LeanProgramSpec) -> TraceTestCase {
    TraceTestCase {
        id: "edge_probe".to_string(),
        category: CaseCategory::ScalarBitwise,
        pure_rust_source: "#![no_std]\npub fn f(x: u32) -> u32 { x + 1 }".to_string(),
        traced_rust_source: None,
        entry_fn: "f".to_string(),
        rust_arg_exprs: vec!["5u32".to_string()],
        lean_args: Vec::new(),
        ret_shape: ReturnShape::Scalar { kind: IntKind::U32 },
        lean_program_spec: spec,
        metamorphic_inlined_twin: None,
        env_schedule: EnvSchedule::default(),
        fuel: 64,
        spine_mode: SpineCompareMode::OutcomeOnly,
        expected_class: ExpectedCaseClass::Agree,
        expected_ub: None,
        expected_conservative: None,
        disclosed_gap: None,
    }
}

#[test]
fn return_shape_render_edges() {
    use IntKind::{I8, I16, I32, I64, I128, Isize, U8, U16, U32, U64, U128, Usize};
    for (kind, bits) in [
        (U8, "ret as u128"),
        (U16, "ret as u128"),
        (U32, "ret as u128"),
        (U64, "ret as u128"),
        (U128, "ret"),
        (Usize, "ret as u128"),
        (I8, "(ret as u8) as u128"),
        (I16, "(ret as u16) as u128"),
        (I32, "(ret as u32) as u128"),
        (I64, "(ret as u64) as u128"),
        (I128, "ret as u128"),
        (Isize, "(ret as usize) as u128"),
    ] {
        let shape = ReturnShape::Scalar { kind };
        let exp = format!("anneal_rt::json_scalar(\"{}\", {bits})", kind.rust_name());
        assert_eq!(shape.render_rust_to_json_expr("ret"), exp);
        assert_eq!(shape.render_rust_ret_bytes_expr("ret"), "anneal_rt::capture_value_bytes(&ret)");
    }

    let pad = ReturnShape::PaddedStruct { type_name: "PaddedHeader".to_string() };
    for (shape, var, exp_j) in [
        (ReturnShape::Bool, "rv", "anneal_rt::json_bool(rv)"),
        (ReturnShape::Char, "ch", "anneal_rt::json_char(ch)"),
        (ReturnShape::Ordering, "ord", "anneal_rt::json_ordering(ord)"),
        (ReturnShape::Unit, "u", "{ let () = u; anneal_rt::json_unit() }"),
        (pad, "hdr", "anneal_rt::json_padded(\"PaddedHeader\", &hdr)"),
    ] {
        assert_eq!(shape.render_rust_to_json_expr(var), exp_j);
        assert_eq!(
            shape.render_rust_ret_bytes_expr(var),
            format!("anneal_rt::capture_value_bytes(&{var})")
        );
    }
    assert_eq!(
        ReturnShape::OpaquePtr.render_rust_to_json_expr("p"),
        "anneal_rt::json_scalar(\"usize\", (p as usize != 0) as u128)"
    );
    assert_eq!(
        ReturnShape::OpaquePtr.render_rust_ret_bytes_expr("p"),
        "anneal_rt::capture_value_bytes(&((p as usize != 0) as usize))"
    );
}

#[test]
fn harness_pre_abort_and_refusal_edges() {
    let mut case = minimal_case(LeanProgramSpec::CapturedRust {
        crate_name: "c".into(),
        select_fn: "f".into(),
    });
    let plain = render_standalone_rust_harness(&case);
    let rel_empty = render_standalone_rust_harness_with_relations(&case, &[]);
    assert!(plain.contains("mod anneal_rt") && plain.contains("mod subject"));
    assert!(!plain.contains("compare_single_opt_peer") && !rel_empty.contains("compare_single"));
    assert!(rel_empty.contains("anneal_rt::reset_schedules();"));

    for rel in ["called_rustc_o0_vs_o2", "inlined_rustc_o0_vs_o2"] {
        let rendered = render_standalone_rust_harness_with_relations(&case, &[rel.to_string()]);
        assert!(rendered.contains("compare_single_opt_peer") && rendered.contains("--compare-opt"));
        assert!(rendered.contains("ANNEAL_COMPARE_OPT_BIN"));
    }

    let common = "\"caller_locals_preserved\":true,\"untouched_alloc_bytes_preserved\":true,\
                  \"padding_mask_respected\":true,\"violations\":[],\"events\":[]}";
    let trace_line = format!(
        "ANNEAL_ITREE_TRACE_JSON:{{\"outcome_kind\":\"returned\",\
         \"ret\":{{\"val_kind\":\"unit\"}},\"detail\":\"\",\"boundary_slots\":[],{common}"
    );
    let abort_payload = format!(
        "{{\"outcome_kind\":\"aborted\",\"ret\":null,\"detail\":\"h\",\
         \"boundary_slots\":[[48]],{common}"
    );
    let dual = format!("{trace_line}\n{PRE_ABORT_JSON_PREFIX}{abort_payload}");
    assert!(parse_pre_abort_stdout("rustc-O0", &dual, "", 1).unwrap_err().contains("both"));

    let non_abort = format!(
        "{PRE_ABORT_JSON_PREFIX}{{\"outcome_kind\":\"unwound\",\"ret\":null,\"detail\":\"p\",\
         \"boundary_slots\":[[32]],{common}"
    );
    let err_non = parse_pre_abort_stdout("rustc-O0", &non_abort, "", 1).unwrap_err();
    assert!(err_non.contains("non-aborted outcome"), "{err_non}");
    assert!(parse_pre_abort_stdout("rustc-O0", "noise only\n", "", 1).is_err());

    let valid_pre = format!("banner\n{PRE_ABORT_JSON_PREFIX}{abort_payload}\n");
    let parsed = parse_pre_abort_stdout("rustc-O0", &valid_pre, "", 4).expect("valid pre_abort");
    assert!(matches!(parsed.outcome, TerminalOutcome::Aborted { .. }), "{:?}", parsed.outcome);
    assert!(parsed.caller_frame_law.is_satisfied());

    assert!(!case.requires_strict_refusal() && !case.lean_program_spec.requires_strict_refusal());
    let mc_clean = LeanProgramSpec::MultiCallWithCapturedCallees {
        crate_name: "c".to_string(),
        captured_callees: vec!["h".to_string()],
        caller_identity: "f".to_string(),
        caller_lean_body: "body".to_string(),
        external_callees: Vec::new(),
    };
    assert!(!mc_clean.requires_strict_refusal());
    let mc_ext = LeanProgramSpec::MultiCallWithCapturedCallees {
        crate_name: "c".to_string(),
        captured_callees: Vec::new(),
        caller_identity: "f".to_string(),
        caller_lean_body: "body".to_string(),
        external_callees: vec!["ext".to_string()],
    };
    assert!(mc_ext.requires_strict_refusal());

    for marker in [
        "unwind := .cleanup",
        "UnwindAction.cleanup",
        "x .coreCall y",
        "TerminatorKind.coreCall",
        "x .unwindResume",
        "TerminatorKind.unwindResume",
    ] {
        let spec = LeanProgramSpec::SyntheticMirAst {
            program_lean_expr: marker.to_string(),
            external_callees: Vec::new(),
        };
        assert!(spec.requires_strict_refusal(), "expected true for {marker}");
    }
    for bad in [
        "TerminatorKind.cleanup",
        "UnwindAction.cleanupExtra",
        "mycoreCall",
        "unwindResume2",
        "plainReturn",
    ] {
        let spec = LeanProgramSpec::SyntheticMirAst {
            program_lean_expr: bad.to_string(),
            external_callees: Vec::new(),
        };
        assert!(!spec.requires_strict_refusal(), "expected false for {bad}");
    }

    case.expected_class = ExpectedCaseClass::Unwind;
    assert!(case.requires_strict_refusal());
    case.expected_class = ExpectedCaseClass::Agree;
    case.env_schedule.push_global(EnvAction::Unwind { message: "boom".to_string() });
    assert!(case.requires_strict_refusal());
    case.env_schedule = EnvSchedule::default();
    case.lean_program_spec = mc_ext;
    assert!(case.requires_strict_refusal());
}

#[test]
fn fuzzer_rng_mutator_and_program_edges() {
    let mut rng0 = DeterministicRng::new(0);
    assert_eq!(rng0.next_u64(), splitmix_step(0, 1));
    assert_eq!(rng0.next_u64(), splitmix_step(0, 2));
    assert_eq!(rng0.next_u32(), (splitmix_step(0, 3) >> 32) as u32);
    assert_eq!((rng0.gen_range(0), rng0.gen_range(1)), (0, 0));
    assert!((0..16).all(|_| rng0.gen_range(7) < 7));
    let bools: Vec<bool> = (0..16).map(|_| rng0.gen_bool()).collect();
    assert!(bools.contains(&true) && bools.contains(&false));

    let (mut r_a, mut r_b) = (DeterministicRng::new(0x1234), DeterministicRng::new(0x1234));
    let (p_a, p_b) =
        (FuzzProgram::generate(0x1234, 3, &mut r_a), FuzzProgram::generate(0x1234, 3, &mut r_b));
    assert_eq!(p_a, p_b);
    assert!(p_a.validate().is_ok());

    let batch = generate_fuzz_batch(77, 12);
    assert_eq!(batch.len(), 12);
    for prog in &batch {
        assert!(prog.validate().is_ok());
        let tc = prog.to_trace_test_case();
        let traced = tc.traced_rust_source.as_deref().unwrap_or("");
        assert!(traced.contains(&tc.entry_fn) && !tc.rust_arg_exprs.is_empty());
    }

    let count_bl = |p: &FuzzProgram| {
        p.steps
            .iter()
            .filter(|s| matches!(s, FuzzStep::BranchMix { .. } | FuzzStep::BoundedLoop { .. }))
            .count()
    };
    let count_pad = |p: &FuzzProgram| {
        p.steps.iter().filter(|s| matches!(s, FuzzStep::PaddedRoundTrip { .. })).count()
    };
    for mutator in MutatorKind::ALL {
        let mut mrng = DeterministicRng::new(9001);
        let mut prog = FuzzProgram::generate(9001, 2, &mut mrng);
        let (bl_before, pad_before) = (count_bl(&prog), count_pad(&prog));
        prog.apply_mutator(mutator, &mut mrng);
        assert!(prog.validate().is_ok(), "mutator {mutator:?} failed validate");
        match mutator {
            MutatorKind::CallBoundaryOutliner | MutatorKind::MultiCallChainMutator => {
                assert!(prog.has_helper_calls(), "{mutator:?}");
            }
            MutatorKind::UnwindCleanupInjector => {
                assert!(prog.has_triggering_unwind());
                assert_eq!(prog.to_trace_test_case().expected_class, ExpectedCaseClass::Unwind);
            }
            MutatorKind::BranchLoopWeaver => assert!(count_bl(&prog) > bl_before),
            MutatorKind::PaddingPerturber => {
                assert!(count_pad(&prog) > pad_before);
                let traced = prog.to_trace_test_case().traced_rust_source.unwrap_or_default();
                assert!(traced.contains("carrier_"), "missing padded carrier in traced source");
            }
        }
    }

    use FuzzArithOp::{Add, BitAndMask, BitOr, Sub, Xor};
    let mut custom = FuzzProgram::generate(42, 0, &mut DeterministicRng::new(42));
    custom.steps = vec![
        FuzzStep::ArithImm { op: Add, imm: 1 },
        FuzzStep::ArithImm { op: Sub, imm: 2 },
        FuzzStep::ArithImm { op: Xor, imm: 3 },
        FuzzStep::ArithImm { op: BitOr, imm: 4 },
        FuzzStep::ArithImm { op: BitAndMask, imm: 7 },
        FuzzStep::BoundedLoop { iters: 1, step_imm: 2 },
        FuzzStep::BoundedLoop { iters: 4, step_imm: 3 },
        FuzzStep::HelperCall { callee_idx: 2, bias: 1 },
    ];
    assert!(custom.validate().is_ok());
    let tc = custom.to_trace_test_case();
    let traced = tc.traced_rust_source.as_deref().unwrap_or("");
    assert!(traced.contains("acc.wrapping_add(1u32)") && traced.contains("acc.wrapping_sub(2u32)"));
    assert!(traced.contains("(acc ^ 3u32)"));
    assert!(traced.contains("(acc | 4u32)"));
    assert!(traced.contains("((acc & 0xFFFFu32).wrapping_add(7u32))"));

    for step in [
        FuzzStep::BoundedLoop { iters: 0, step_imm: 1 },
        FuzzStep::BoundedLoop { iters: 5, step_imm: 1 },
        FuzzStep::HelperCall { callee_idx: 3, bias: 1 },
    ] {
        let mut bad = custom.clone();
        bad.steps = vec![step];
        assert!(bad.validate().is_err());
    }
    let mut over = custom.clone();
    over.steps = vec![FuzzStep::ArithImm { op: Add, imm: 1 }; 33];
    assert!(over.validate().is_err());
    custom.applied_mutators = vec![MutatorKind::PaddingPerturber; 33];
    assert!(custom.validate().is_err());
}

#[test]
fn corpus_sources_direct_execution_and_metamorphic_parity() {
    let corpus = curated_corpus();
    let find_case = |id: &str| -> TraceTestCase {
        corpus.iter().find(|c| c.id == id).unwrap_or_else(|| panic!("missing {id}")).clone()
    };
    let cat1 = find_case("cat1_clamp_u32_range").pure_rust_source.replace("#![no_std]", "");
    let cat2_e = find_case("cat2_c_like_enum_dispatch").pure_rust_source.replace("#![no_std]", "");
    let cat2_p = find_case("cat2_repr_c_padded_header").pure_rust_source.replace("#![no_std]", "");
    let cat5 = find_case("cat5_pipeline_two_helpers");
    let cat5_tr = cat5.traced_rust_source.as_ref().expect("cat5 traced");
    let cat5_in =
        cat5.metamorphic_inlined_twin.as_ref().unwrap().pure_rust_source.replace("#![no_std]", "");

    let driver = [
        &format!("pub mod cat1 {{ {cat1} }}"),
        &format!("pub mod cat2_enum {{ {cat2_e} }}"),
        &format!("pub mod cat2_padded {{ {cat2_p} }}"),
        &format!(
            "pub mod cat5_traced {{\n  pub mod anneal_rt {{\n\
                pub fn capture_value_bytes<T>(_: &T) -> Vec<Option<u8>> {{ Vec::new() }}\n\
                pub fn handle_scheduled_call<F: FnOnce() -> u32>(\
                _: &str, _: Vec<Vec<Option<u8>>>, _: Vec<String>, f: F) -> u32 {{ f() }}\n\
             }}\n  {cat5_tr}\n}}"
        ),
        &format!("pub mod cat5_inlined {{ {cat5_in} }}"),
        r#"fn main() {
    use cat1::{bitfield_extract as bf, checked_affine_step as cas,
        clamp_u32_range as cl, rotate_xor_mix as rx, signed_abs_diff as sad};
    use cat2_enum::{DispatchMode as Dm, c_like_enum_dispatch as dis};
    use cat2_padded::{nested_padded_pair_sum as nps,
        option_u32_map_or as optm, repr_c_padded_header as rph};
    use cat5_inlined as ci;
    use cat5_traced as ct;
    assert_eq!((cl(5, 10, 30), cl(10, 10, 30), cl(20, 10, 30), cl(30, 10, 30)), (10, 10, 20, 30));
    assert_eq!(cl(42, 10, 30), 30);
    assert_eq!(rx(0x1234_5678, 0x9ABC_DEF0, 8), 0x1234_5678 ^ 0x9ABC_DEF0);
    assert_eq!(rx(0x8000_0001, 0, 3), 0x0000_000C);
    assert_eq!((cas(100, 7, 55), cas(u32::MAX, 1, 0), cas(u32::MAX - 10, 1, 10)),
        (755, u32::MAX, u32::MAX));
    assert_eq!((sad(-15, 27), sad(27, -15), sad(-7, -7)), (42, 42, 0));
    assert_eq!((bf(0xABCD_1234, 4, 0x0FFF), bf(0xABCD_1234, 16, 0xFFFF)), (0x123, 0x1234));
    assert_eq!((dis(Dm::Add, 10, 25), dis(Dm::Sub, 25, 10), dis(Dm::Sub, 10, 25)), (35, 15, 15));
    assert_eq!((dis(Dm::Xor, 0xF0F0, 0x0FF0), dis(Dm::SelectLeft, 77, 99)), (0xFF00, 77));
    let (h1, h2) = (rph(1, 100, 23), rph(2, 0xFF, 0x0F));
    assert_eq!((h1.tag, h1.len, h2.tag, h2.len), (1, 123, 2, 0xF0));
    assert_eq!((nps(1, 7, 13, 3), nps(0, 7, 13, 3)), (60, 20));
    assert_eq!((optm(true, 40, 99, 2), optm(false, 40, 99, 2)), (42, 99));
    for (x, y) in [(19, 77), (0, 0), (244, 511), (1024, 3)] {
        assert_eq!(ct::pipeline_two_helpers(x, y), ci::pipeline_two_helpers_inlined(x, y));
        assert_eq!(ct::diamond_helper_dag(x), ci::diamond_helper_dag_inlined(x));
        for f in [0, 1] {
            assert_eq!(ct::conditional_helper_dispatch(f, x, y),
                ci::conditional_helper_dispatch_inlined(f, x, y));
        }
    }
}"#,
    ]
    .join("\n");

    let runner = RustcRunner::discover(None).expect("discover rustc");
    let tmp = tempfile::Builder::new().prefix("itree-corpus-direct-").tempdir().unwrap();
    let src = tmp.path().join("driver.rs");
    fs::write(&src, driver).unwrap();
    let path = env::var_os("PATH");
    for opt in [0u8, 2u8] {
        let bin = tmp.path().join(format!("driver_o{opt}"));
        let c_inv = build_rustc_compile_invocation_with_env(
            &runner.rustc_bin,
            &runner.host_target,
            opt,
            &src,
            &bin,
            runner.sysroot.as_deref(),
            path.as_deref(),
            Some(tmp.path()),
            |k| env::var_os(k),
        );
        let c_out = run_supervised_with_prefix("compile", &c_inv, Some(tmp.path()), 60).unwrap();
        assert!(
            matches!(c_out.termination, anneal_testkit::Termination::Exited(s) if s.success()),
            "O{opt} compile failed: {}",
            String::from_utf8_lossy(&c_out.stderr)
        );
        let r_inv = build_rustc_run_invocation_with_env(
            &bin,
            runner.sysroot.as_deref(),
            path.as_deref(),
            Some(tmp.path()),
            |k| env::var_os(k),
        );
        let r_out = run_supervised_with_prefix("run", &r_inv, Some(tmp.path()), 30).unwrap();
        assert!(
            matches!(r_out.termination, anneal_testkit::Termination::Exited(s) if s.success()),
            "O{opt} run failed: {}",
            String::from_utf8_lossy(&r_out.stderr)
        );
    }
}
