// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` (Profile v2 AND Profile v3 Tree Borrows)
//! differential probes for indirect function-pointer calls (`T2-18d`):
//!
//! 1. Reified direct call, branch selection, array dispatch table, struct
//!    field, `Option<fn(...)>`, higher-order `apply`, generic function
//!    reification, `&fn(...)` reference load, `UnsafeFnPointer` widening,
//!    pure `const F: fn(...) = local_fn;`, and `&mut u32` indirect callee
//!    arguments agree across Miri, Lean v2, and Lean v3 TB.
//! 2. Deliberate-UB probes (calling a forged integer `fn`, calling through a
//!    wrong-signature transmuted `fn`, and calling through a wrong-arity
//!    transmuted `fn`) fault as UB in Miri, Lean v2, and Lean v3 TB.

#![forbid(unsafe_code)]

use std::fs;

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const BATCH_TB_PREAMBLE: &str = "\
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics.Step
import Trusted.MirSemantics.Boundary
import Entries

open Trusted.MirAst Trusted.MirSemantics

private noncomputable def execProgTb :
    Nat → Program → StateTb → Option (StepResult StateTb TerminalOut)
  | 0, _, _ => none
  | n + 1, p, s =>
    match evalStepTbWith p { bodyMeta := [] } 0 s with
    | .step s' => execProgTb n p s'
    | other => some other

private noncomputable def runCaseTb (p : Program) (q : Query) :
    Option (StepResult StateTb TerminalOut) :=
  match initStateTbWith p { bodyMeta := [] } q with
  | .error k => some (.fault k)
  | .ok s0 => execProgTb 256 p s0

private noncomputable def isScalarTb (w : IntWidth) (bits : Nat) :
    Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.returned out)) =>
    match out.ret with
    | .scalar sv => IntWidth.beq sv.width w && !sv.signed && (sv.bits == BitVec.ofNat 128 bits)
    | _ => false
  | _ => false

private noncomputable def isUbTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .undefined) => true
  | _ => false
";

const FNPTR_INDIRECT_FNS: &str = r#"
fn inc(x: u32) -> u32 { x.wrapping_add(1) }
fn dbl(x: u32) -> u32 { x.wrapping_mul(2) }
fn id_gen<T>(x: T) -> T { x }
fn bump_mut(r: &mut u32) -> u32 {
    *r = r.wrapping_add(10);
    *r
}

pub const CONST_INC: fn(u32) -> u32 = inc;

#[derive(Clone, Copy)]
pub struct OpBox {
    pub f: fn(u32) -> u32,
}

fn apply_hof(f: fn(u32) -> u32, x: u32) -> u32 {
    f(x)
}

pub fn indirect_reify_direct(x: u32) -> u32 {
    let f: fn(u32) -> u32 = inc;
    f(x)
}

pub fn indirect_branch_choice(flag: u32, x: u32) -> u32 {
    let f: fn(u32) -> u32 = if flag != 0 { inc } else { dbl };
    f(x)
}

pub fn indirect_dispatch_table(idx: u32, x: u32) -> u32 {
    let tbl: [fn(u32) -> u32; 2] = [inc, dbl];
    let f = tbl[(idx & 1) as usize];
    f(x)
}

pub fn indirect_struct_field(x: u32) -> u32 {
    let b = OpBox { f: dbl };
    (b.f)(x)
}

pub fn indirect_option_fn(flag: u32, x: u32) -> u32 {
    let opt: Option<fn(u32) -> u32> = if flag != 0 { Some(inc) } else { None };
    match opt {
        Some(f) => f(x),
        None => 99,
    }
}

pub fn indirect_hof_apply(x: u32) -> u32 {
    apply_hof(dbl, x)
}

pub fn indirect_generic_reify(x: u32) -> u32 {
    let f: fn(u32) -> u32 = id_gen::<u32>;
    f(x)
}

pub fn indirect_ref_load(x: u32) -> u32 {
    let f: fn(u32) -> u32 = inc;
    let rf: &fn(u32) -> u32 = &f;
    (*rf)(x)
}

pub fn indirect_unsafe_coercion(x: u32) -> u32 {
    let f: fn(u32) -> u32 = dbl;
    let uf: unsafe fn(u32) -> u32 = f;
    unsafe { uf(x) }
}

pub fn indirect_const_fnptr(x: u32) -> u32 {
    CONST_INC(x)
}

pub fn indirect_mut_ref_arg(x: u32) -> u32 {
    let mut v = x;
    let f: fn(&mut u32) -> u32 = bump_mut;
    let r = f(&mut v);
    r.wrapping_add(v)
}

pub fn indirect_forged_int_ub() -> u32 {
    let f: fn(u32) -> u32 = unsafe { core::mem::transmute(0x1000usize) };
    f(1)
}

pub fn indirect_wrong_sig_ub() -> u64 {
    let f: fn(u32) -> u32 = inc;
    let bad: fn(u64) -> u64 = unsafe { core::mem::transmute(f) };
    bad(1)
}

pub fn indirect_wrong_arity_ub() -> u32 {
    let f: fn(u32) -> u32 = inc;
    let bad: fn(u32, u32) -> u32 = unsafe { core::mem::transmute(f) };
    bad(1, 2)
}
"#;

#[test]
fn fnptr_indirect_call_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-fnptr-indirect-")
        .tempdir()
        .expect("create fnptr indirect differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("fnptr_indirect_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("fnptr_indirect_v2.rs");
    fs::write(&src_path, FNPTR_INDIRECT_FNS).expect("write fnptr_indirect_v2.rs");
    let selected = [
        "indirect_reify_direct",
        "indirect_branch_choice",
        "indirect_dispatch_table",
        "indirect_struct_field",
        "indirect_option_fn",
        "indirect_hof_apply",
        "indirect_generic_reify",
        "indirect_ref_load",
        "indirect_unsafe_coercion",
        "indirect_const_fnptr",
        "indirect_mut_ref_arg",
        "indirect_forged_int_ub",
        "indirect_wrong_sig_ub",
        "indirect_wrong_arity_ub",
    ];
    let compiled = env.capture_and_compile_v2(&cap_dir, "fnptr_indirect_v2", &src_path, &selected);
    let cap_doc: serde_json::Value =
        serde_json::from_slice(&fs::read(&compiled.capture_json).expect("read capture.json"))
            .expect("parse capture.json");
    fn has_kind(v: &serde_json::Value, kind: &str) -> bool {
        match v {
            serde_json::Value::Object(m) => {
                m.get("kind").and_then(|k| k.as_str()) == Some(kind)
                    || m.values().any(|x| has_kind(x, kind))
            }
            serde_json::Value::Array(xs) => xs.iter().any(|x| has_kind(x, kind)),
            _ => false,
        }
    }
    for kind in ["reify_fn_ptr", "call_indirect", "fn_ptr"] {
        assert!(has_kind(&cap_doc, kind), "capture.json must carry `{kind}` nodes");
    }

    // Positive probes: (id, fn_name, u32 args, expected u32 return).
    let pass_probes: [(&str, &str, &[u128], u128); 15] = [
        ("reify_direct", "indirect_reify_direct", &[41], 42),
        ("branch_inc", "indirect_branch_choice", &[1, 10], 11),
        ("branch_dbl", "indirect_branch_choice", &[0, 10], 20),
        ("table_0", "indirect_dispatch_table", &[0, 7], 8),
        ("table_1", "indirect_dispatch_table", &[1, 7], 14),
        ("struct_field", "indirect_struct_field", &[9], 18),
        ("opt_some", "indirect_option_fn", &[1, 5], 6),
        ("opt_none", "indirect_option_fn", &[0, 5], 99),
        ("hof_apply", "indirect_hof_apply", &[12], 24),
        ("generic_reify", "indirect_generic_reify", &[77], 77),
        ("ref_load", "indirect_ref_load", &[19], 20),
        ("unsafe_coerce", "indirect_unsafe_coercion", &[6], 12),
        ("const_fnptr", "indirect_const_fnptr", &[33], 34),
        ("mut_ref_arg", "indirect_mut_ref_arg", &[5], 30),
        ("mut_ref_zero", "indirect_mut_ref_arg", &[0], 20),
    ];

    // Deliberate-UB probes: (id, fn_name, rust_ret_ty).
    let ub_probes: [(&str, &str, &str); 3] = [
        ("forged_int_ub", "indirect_forged_int_ub", "u32"),
        ("wrong_sig_ub", "indirect_wrong_sig_ub", "u64"),
        ("wrong_arity_ub", "indirect_wrong_arity_ub", "u32"),
    ];

    let query_of = |args: &[u128]| LeanQuery {
        args: args.iter().map(|&bits| scalar_val(LeanIntWidth::I32, bits)).collect(),
        caller_mem: vec![],
    };

    // Check Profile v2 Lean kernel.
    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n");
    for (id, func, args, ret) in &pass_probes {
        let q_lit = render_lean_query_literal(&query_of(args));
        batch_lean.push_str(&format!(
            "theorem case_{id} : isScalar {} {ret} (runCase prog_{func} {q_lit}) = true := by \
             decide +kernel\n",
            width_str(LeanIntWidth::I32).0
        ));
    }
    for (id, func, _) in &ub_probes {
        let q_lit = render_lean_query_literal(&query_of(&[]));
        batch_lean.push_str(&format!(
            "theorem case_{id} : isUb (runCase prog_{func} {q_lit}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "FnPtrIndirectV2Matrix.lean", &batch_lean);

    // Check Profile v3 Tree Borrows capture + Lean kernel on the same probes.
    let cap_dir_tb = work_dir.join("fnptr_indirect_cap_tb");
    fs::create_dir_all(&cap_dir_tb).expect("create TB capture subdir");
    let src_path_tb = cap_dir_tb.join("fnptr_indirect_v3_tb.rs");
    fs::write(&src_path_tb, FNPTR_INDIRECT_FNS).expect("write fnptr_indirect_v3_tb.rs");
    let compiled_tb =
        env.capture_and_compile_v3_tb(&cap_dir_tb, "fnptr_indirect_v3_tb", &src_path_tb, &selected);
    let mut batch_tb = format!("{BATCH_TB_PREAMBLE}\n");
    for (id, func, args, ret) in &pass_probes {
        let q_lit = render_lean_query_literal(&query_of(args));
        batch_tb.push_str(&format!(
            "theorem case_tb_{id} : isScalarTb {} {ret} (runCaseTb prog_{func} {q_lit}) = true := \
             by decide +kernel\n",
            width_str(LeanIntWidth::I32).0
        ));
    }
    for (id, func, _) in &ub_probes {
        let q_lit = render_lean_query_literal(&query_of(&[]));
        batch_tb.push_str(&format!(
            "theorem case_tb_{id} : isUbTb (runCaseTb prog_{func} {q_lit}) = true := by \
             decide +kernel\n"
        ));
    }
    env.check_lean_file(
        &cap_dir_tb,
        &compiled_tb.lean_path,
        "FnPtrIndirectTbMatrix.lean",
        &batch_tb,
    );

    // Execute live Miri and run 3-way classification.
    let mut miri_src = String::from(FNPTR_INDIRECT_FNS);
    for (id, func, args, _) in &pass_probes {
        let call_args = args
            .iter()
            .map(|bits| format!("core::hint::black_box({bits}_u32)"))
            .collect::<Vec<_>>()
            .join(", ");
        miri_src.push_str(&format!("\npub fn miri_{id}() -> u32 {{ {func}({call_args}) }}\n"));
    }
    for (id, func, ret_ty) in &ub_probes {
        miri_src.push_str(&format!("\npub fn miri_{id}() -> {ret_ty} {{ {func}() }}\n"));
    }
    let miri_src_path = work_dir.join("fnptr_indirect_miri.rs");
    fs::write(&miri_src_path, miri_src).expect("write Miri source");

    let mut miri_cases: Vec<_> = pass_probes
        .iter()
        .map(|(id, _, _, ret)| {
            mk_miri_case(
                id,
                &miri_src_path,
                &format!("miri_{id}"),
                Expectation::Pass,
                Some(MirValue::Int { int_kind: IntKind::U32, bits: *ret }),
            )
        })
        .collect();
    for (id, _, _) in &ub_probes {
        miri_cases.push(mk_miri_case(
            id,
            &miri_src_path,
            &format!("miri_{id}"),
            Expectation::Ub,
            None,
        ));
    }
    let miri_outcomes = env
        .miri_session
        .run_cases(&miri_cases)
        .expect("execute live Miri batch for fnptr indirect probes");

    for (id, func, args, ret) in &pass_probes {
        let lean_leg = LegOutcome::Ok(canonical_mir_value(&MirValue::Int {
            int_kind: IntKind::U32,
            bits: *ret,
        }));
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let body_id = compiled.body_ids_by_fn[*func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &query_of(args))
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "{id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
    for (id, func, _) in &ub_probes {
        let lean_leg = LegOutcome::Ub("lean_undefined".into());
        let miri_leg = observed_to_leg(&miri_outcomes[*id]);
        let body_id = compiled.body_ids_by_fn[*func];
        let mirror_leg = env
            .run_mir_eval_query(&cap_dir, &compiled.capture_json, body_id, &query_of(&[]))
            .unwrap_or_else(|| LegOutcome::Unsupported("mir_eval_not_opted_in".into()));
        let v = classify_three_way(&miri_leg, &lean_leg, &mirror_leg, true, false);
        assert!(
            !v.blocks_merge,
            "three-way gate blocked on UB probe {id}: miri={miri_leg:?} lean={lean_leg:?} \
             mirror={mirror_leg:?} verdict={v:?}"
        );
        assert!(
            matches!(v.disposition, ThreeWayDisposition::Pass3Way | ThreeWayDisposition::MirrorLag),
            "UB probe {id}: miri={miri_leg:?} lean={lean_leg:?} mirror={mirror_leg:?}"
        );
    }
}
