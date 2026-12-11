// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Live Miri + Lean `decide +kernel` (Profile v2 AND Profile v3 Tree Borrows)
//! differential probes for non-Rust FFI ABI call boundaries (`T2-22a`):
//!
//! 1. Direct intra-crate `extern "C"` and `extern "system"` calls (scalars,
//!    `#[repr(C)]` struct by value, `&u32`, `&mut u32`, `unsafe extern "C"`,
//!    generic monomorphized `extern "C"`).
//! 2. Indirect `extern "C" fn(...)` and `extern "system" fn(...)` calls
//!    (branch-selected reification, `&mut u32` args, `UnsafeFnPointer`
//!    widening, pure `const` function pointers, higher-order dispatch).
//! 3. Non-unwinding FFI boundary panic abort (`extern "C"` panicking under
//!    `-Cpanic=abort` terminates as `.aborted` in Lean v2/v3 TB and aborts
//!    in live Miri).
//! 4. Deliberate-UB ABI mismatch probes (`extern "C" fn` <-> `fn`,
//!    `extern "system" fn` <-> `fn`, forged integer `extern "C" fn`, and
//!    wrong-signature `extern "C" fn`) fault `.undefined` in Lean v2 and Lean
//!    v3 TB and report Undefined Behavior in live Miri.
//! 5. Cross-foreign `extern "C" fn` called as `extern "system" fn` fails closed
//!    conservatively as `.unsupported` in Lean (never falsely claiming UB on
//!    Linux x86-64 where Miri treats `system` as aliasing `C`).

#![forbid(unsafe_code)]

use std::{fs, path::PathBuf};

use anneal_differential_tests::{
    lean_v2_kernel::{
        LeanIntWidth, LeanQuery, LegOutcome, ThreeWayDisposition, classify_three_way,
    },
    verdict::{Expectation, IntKind, MirValue, ObservedOutcome},
};

use super::prov_scalar_and_ptr_splice_probes::{
    BATCH_LEAN_PREAMBLE, LiveV2Env, canonical_mir_value, mk_miri_case, observed_to_leg,
    render_lean_query_literal, scalar_val, width_str,
};

const EXTRA_V2_HELPERS: &str = "\
private noncomputable def isAborted : Option (StepResult State TerminalOut) → Bool
  | some (.done (.aborted _)) => true
  | _ => false

private noncomputable def isUnsupported : Option (StepResult State TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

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

private noncomputable def isAbortedTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.done (.aborted _)) => true
  | _ => false

private noncomputable def isUnsupportedTb : Option (StepResult StateTb TerminalOut) → Bool
  | some (.fault .unsupported) => true
  | _ => false
";

const FFI_ABI_PROBE_FNS: &str = r#"
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Pair {
    pub a: u32,
    pub b: u32,
}

fn rust_inc(x: u32) -> u32 { x.wrapping_add(1) }
extern "C" fn c_inc(x: u32) -> u32 { x.wrapping_add(1) }
extern "C" fn c_dbl(x: u32) -> u32 { x.wrapping_mul(2) }
extern "system" fn sys_inc(x: u32) -> u32 { x.wrapping_add(1) }
extern "system" fn sys_dbl(x: u32) -> u32 { x.wrapping_mul(2) }

extern "C" fn c_sum_pair(p: Pair) -> u32 {
    p.a.wrapping_add(p.b.wrapping_mul(3))
}

#[allow(improper_ctypes_definitions)]
extern "C" fn c_read_ref(r: &u32, delta: u32) -> u32 {
    (*r).wrapping_add(delta)
}

#[allow(improper_ctypes_definitions)]
extern "C" fn c_bump_mut(r: &mut u32) -> u32 {
    *r = (*r).wrapping_add(10);
    *r
}

#[allow(improper_ctypes_definitions)]
extern "system" fn sys_bump_mut(r: &mut u32) -> u32 {
    *r = (*r).wrapping_add(20);
    *r
}

unsafe extern "C" fn c_unsafe_add(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

extern "C" fn c_id<T>(x: T) -> T { x }

extern "C" fn c_may_panic(x: u32) -> u32 {
    if x == 0 {
        panic!("ffi nounwind abort");
    }
    x
}

pub const CONST_C_INC: extern "C" fn(u32) -> u32 = c_inc;
pub const CONST_SYS_DBL: extern "system" fn(u32) -> u32 = sys_dbl;

fn apply_c_hof(f: extern "C" fn(u32) -> u32, x: u32) -> u32 {
    f(x)
}

pub fn direct_extern_c_scalar(x: u32) -> u32 {
    c_inc(x)
}

pub fn direct_extern_system_scalar(x: u32) -> u32 {
    sys_dbl(x)
}

pub fn direct_extern_c_struct(a: u32, b: u32) -> u32 {
    c_sum_pair(Pair { a, b })
}

pub fn direct_extern_c_ref(x: u32, delta: u32) -> u32 {
    c_read_ref(&x, delta)
}

pub fn direct_extern_c_mut_ref(x: u32) -> u32 {
    let mut v = x;
    let r = c_bump_mut(&mut v);
    r.wrapping_add(v)
}

pub fn direct_extern_system_mut_ref(x: u32) -> u32 {
    let mut v = x;
    let r = sys_bump_mut(&mut v);
    r.wrapping_add(v)
}

pub fn direct_unsafe_extern_c(a: u32, b: u32) -> u32 {
    unsafe { c_unsafe_add(a, b) }
}

pub fn direct_generic_extern_c(x: u32) -> u32 {
    c_id::<u32>(x)
}

pub fn indirect_extern_c_branch(flag: u32, x: u32) -> u32 {
    let f: extern "C" fn(u32) -> u32 = if flag != 0 { c_inc } else { c_dbl };
    f(x)
}

pub fn indirect_extern_system_branch(flag: u32, x: u32) -> u32 {
    let f: extern "system" fn(u32) -> u32 = if flag != 0 { sys_inc } else { sys_dbl };
    f(x)
}

pub fn indirect_extern_c_mut_ref(x: u32) -> u32 {
    let mut v = x;
    let f: extern "C" fn(&mut u32) -> u32 = c_bump_mut;
    let r = f(&mut v);
    r.wrapping_add(v)
}

pub fn indirect_extern_c_unsafe_coerce(x: u32) -> u32 {
    let f: extern "C" fn(u32) -> u32 = c_dbl;
    let uf: unsafe extern "C" fn(u32) -> u32 = f;
    unsafe { uf(x) }
}

pub fn indirect_extern_system_unsafe_coerce(x: u32) -> u32 {
    let f: extern "system" fn(u32) -> u32 = sys_inc;
    let uf: unsafe extern "system" fn(u32) -> u32 = f;
    unsafe { uf(x) }
}

pub fn indirect_const_extern_c(x: u32) -> u32 {
    CONST_C_INC(x)
}

pub fn indirect_const_extern_system(x: u32) -> u32 {
    CONST_SYS_DBL(x)
}

pub fn indirect_hof_extern_c(x: u32) -> u32 {
    apply_c_hof(c_dbl, x)
}

pub fn direct_extern_c_may_panic(x: u32) -> u32 {
    c_may_panic(x)
}

pub fn ub_extern_c_called_as_rust() -> u32 {
    let f: extern "C" fn(u32) -> u32 = c_inc;
    let bad: fn(u32) -> u32 = unsafe { core::mem::transmute(f) };
    bad(41)
}

pub fn ub_rust_called_as_extern_c() -> u32 {
    let f: fn(u32) -> u32 = rust_inc;
    let bad: extern "C" fn(u32) -> u32 = unsafe { core::mem::transmute(f) };
    bad(41)
}

pub fn ub_extern_system_called_as_rust() -> u32 {
    let f: extern "system" fn(u32) -> u32 = sys_inc;
    let bad: fn(u32) -> u32 = unsafe { core::mem::transmute(f) };
    bad(41)
}

pub fn ub_rust_called_as_extern_system() -> u32 {
    let f: fn(u32) -> u32 = rust_inc;
    let bad: extern "system" fn(u32) -> u32 = unsafe { core::mem::transmute(f) };
    bad(41)
}

pub fn ub_extern_c_forged_int() -> u32 {
    let f: extern "C" fn(u32) -> u32 = unsafe { core::mem::transmute(0x1000usize) };
    f(1)
}

pub fn ub_extern_c_wrong_sig() -> u64 {
    let f: extern "C" fn(u32) -> u32 = c_inc;
    let bad: extern "C" fn(u64) -> u64 = unsafe { core::mem::transmute(f) };
    bad(1)
}

pub fn conservative_c_called_as_system(x: u32) -> u32 {
    let f: extern "C" fn(u32) -> u32 = c_inc;
    let aliased: extern "system" fn(u32) -> u32 = unsafe { core::mem::transmute(f) };
    aliased(x)
}
"#;

#[test]
fn ffi_abi_call_differential_probes_pass_live() {
    let env = LiveV2Env::prepare();
    let work = tempfile::Builder::new()
        .prefix("anneal-diff-ffi-abi-")
        .tempdir()
        .expect("create ffi abi differential tempdir");
    let work_dir = fs::canonicalize(work.path()).expect("canonicalize tempdir");
    let cap_dir = work_dir.join("ffi_abi_cap");
    fs::create_dir_all(&cap_dir).expect("create capture subdir");

    let src_path = cap_dir.join("ffi_abi_v2.rs");
    fs::write(&src_path, FFI_ABI_PROBE_FNS).expect("write ffi_abi_v2.rs");
    let selected = [
        "direct_extern_c_scalar",
        "direct_extern_system_scalar",
        "direct_extern_c_struct",
        "direct_extern_c_ref",
        "direct_extern_c_mut_ref",
        "direct_extern_system_mut_ref",
        "direct_unsafe_extern_c",
        "direct_generic_extern_c",
        "indirect_extern_c_branch",
        "indirect_extern_system_branch",
        "indirect_extern_c_mut_ref",
        "indirect_extern_c_unsafe_coerce",
        "indirect_extern_system_unsafe_coerce",
        "indirect_const_extern_c",
        "indirect_const_extern_system",
        "indirect_hof_extern_c",
        "direct_extern_c_may_panic",
        "ub_extern_c_called_as_rust",
        "ub_rust_called_as_extern_c",
        "ub_extern_system_called_as_rust",
        "ub_rust_called_as_extern_system",
        "ub_extern_c_forged_int",
        "ub_extern_c_wrong_sig",
        "conservative_c_called_as_system",
    ];
    let compiled = env.capture_and_compile_with_profile(
        &cap_dir,
        "ffi_abi_v2",
        &src_path,
        &selected,
        2,
        &["--allow-foreign-exports"],
    );

    // Verify captured Lean explicitly pins both `AbiKind.c false` and
    // `AbiKind.system false` on `callIndirect` and foreign bodies.
    let out_dir = compiled.capture_json.parent().expect("capture_json parent");
    let mut captured_lean =
        fs::read_to_string(out_dir.join("Captured.lean")).expect("read Captured.lean");
    let shard_dir = out_dir.join("Captured");
    if shard_dir.is_dir() {
        let mut shards: Vec<PathBuf> = fs::read_dir(&shard_dir)
            .expect("read Captured shard dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("lean"))
            .collect();
        shards.sort();
        for shard in shards {
            captured_lean.push_str(&fs::read_to_string(&shard).expect("read Captured shard"));
        }
    }
    assert!(captured_lean.contains("abi := (Trusted.MirAst.AbiKind.c false)"));
    assert!(captured_lean.contains("abi := (Trusted.MirAst.AbiKind.system false)"));
    assert!(captured_lean.contains("Trusted.MirAst.TerminatorKind.callIndirect"));

    // Positive scalar probes: (id, fn_name, u32 args, expected u32 return).
    let pass_probes: [(&str, &str, &[u128], u128); 19] = [
        ("direct_c_scalar", "direct_extern_c_scalar", &[41], 42),
        ("direct_sys_scalar", "direct_extern_system_scalar", &[21], 42),
        ("direct_c_struct", "direct_extern_c_struct", &[10, 7], 31),
        ("direct_c_ref", "direct_extern_c_ref", &[15, 4], 19),
        ("direct_c_mut_ref", "direct_extern_c_mut_ref", &[5], 30),
        ("direct_sys_mut_ref", "direct_extern_system_mut_ref", &[5], 50),
        ("direct_unsafe_c", "direct_unsafe_extern_c", &[12, 30], 42),
        ("direct_generic_c", "direct_generic_extern_c", &[77], 77),
        ("indirect_c_inc", "indirect_extern_c_branch", &[1, 10], 11),
        ("indirect_c_dbl", "indirect_extern_c_branch", &[0, 10], 20),
        ("indirect_sys_inc", "indirect_extern_system_branch", &[1, 10], 11),
        ("indirect_sys_dbl", "indirect_extern_system_branch", &[0, 10], 20),
        ("indirect_c_mut_ref", "indirect_extern_c_mut_ref", &[3], 26),
        ("indirect_c_unsafe", "indirect_extern_c_unsafe_coerce", &[9], 18),
        ("indirect_sys_unsafe", "indirect_extern_system_unsafe_coerce", &[9], 10),
        ("indirect_const_c", "indirect_const_extern_c", &[33], 34),
        ("indirect_const_sys", "indirect_const_extern_system", &[17], 34),
        ("indirect_hof_c", "indirect_hof_extern_c", &[12], 24),
        ("direct_c_no_panic", "direct_extern_c_may_panic", &[7], 7),
    ];

    // Deliberate-UB ABI mismatch and forged/wrong-sig probes:
    // (id, fn_name, rust_ret_ty).
    let ub_probes: [(&str, &str, &str); 6] = [
        ("ub_c_as_rust", "ub_extern_c_called_as_rust", "u32"),
        ("ub_rust_as_c", "ub_rust_called_as_extern_c", "u32"),
        ("ub_sys_as_rust", "ub_extern_system_called_as_rust", "u32"),
        ("ub_rust_as_sys", "ub_rust_called_as_extern_system", "u32"),
        ("ub_c_forged", "ub_extern_c_forged_int", "u32"),
        ("ub_c_wrong_sig", "ub_extern_c_wrong_sig", "u64"),
    ];

    let query_of = |args: &[u128]| LeanQuery {
        args: args.iter().map(|&bits| scalar_val(LeanIntWidth::I32, bits)).collect(),
        caller_mem: vec![],
    };

    // Check Profile v2 Lean kernel (`decide +kernel`).
    let mut batch_lean = format!("{BATCH_LEAN_PREAMBLE}\n{EXTRA_V2_HELPERS}\n");
    for (id, func, args, ret) in &pass_probes {
        let q_lit = render_lean_query_literal(&query_of(args));
        batch_lean.push_str(&format!(
            "theorem case_{id} : isScalar {} {ret} (runCase prog_{func} {q_lit}) = true := by \
             decide +kernel\n",
            width_str(LeanIntWidth::I32).0
        ));
    }
    let q_zero = render_lean_query_literal(&query_of(&[0]));
    batch_lean.push_str(&format!(
        "theorem case_c_panic_aborts : isAborted (runCase prog_direct_extern_c_may_panic {q_zero}) \
         = true := by decide +kernel\n"
    ));
    let q_41 = render_lean_query_literal(&query_of(&[41]));
    batch_lean.push_str(&format!(
        "theorem case_conservative_c_as_sys : isUnsupported (runCase \
         prog_conservative_c_called_as_system {q_41}) = true := by decide +kernel\n"
    ));
    for (id, func, _) in &ub_probes {
        let q_lit = render_lean_query_literal(&query_of(&[]));
        batch_lean.push_str(&format!(
            "theorem case_{id} : isUb (runCase prog_{func} {q_lit}) = true := by decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir, &compiled.lean_path, "FfiAbiV2Matrix.lean", &batch_lean);

    // Check Profile v3 Tree Borrows capture + Lean kernel (`decide +kernel`).
    let cap_dir_tb = work_dir.join("ffi_abi_cap_tb");
    fs::create_dir_all(&cap_dir_tb).expect("create TB capture subdir");
    let src_path_tb = cap_dir_tb.join("ffi_abi_v3_tb.rs");
    fs::write(&src_path_tb, FFI_ABI_PROBE_FNS).expect("write ffi_abi_v3_tb.rs");
    let compiled_tb = env.capture_and_compile_with_profile(
        &cap_dir_tb,
        "ffi_abi_v3_tb",
        &src_path_tb,
        &selected,
        3,
        &["--experimental-tree-borrows", "--allow-foreign-exports"],
    );
    let mut batch_tb = format!("{BATCH_TB_PREAMBLE}\n");
    for (id, func, args, ret) in &pass_probes {
        let q_lit = render_lean_query_literal(&query_of(args));
        batch_tb.push_str(&format!(
            "theorem case_tb_{id} : isScalarTb {} {ret} (runCaseTb prog_{func} {q_lit}) = true := \
             by decide +kernel\n",
            width_str(LeanIntWidth::I32).0
        ));
    }
    batch_tb.push_str(&format!(
        "theorem case_tb_c_panic_aborts : isAbortedTb (runCaseTb prog_direct_extern_c_may_panic \
         {q_zero}) = true := by decide +kernel\n"
    ));
    batch_tb.push_str(&format!(
        "theorem case_tb_conservative_c_as_sys : isUnsupportedTb (runCaseTb \
         prog_conservative_c_called_as_system {q_41}) = true := by decide +kernel\n"
    ));
    for (id, func, _) in &ub_probes {
        let q_lit = render_lean_query_literal(&query_of(&[]));
        batch_tb.push_str(&format!(
            "theorem case_tb_{id} : isUbTb (runCaseTb prog_{func} {q_lit}) = true := by \
             decide +kernel\n"
        ));
    }
    env.check_lean_file(&cap_dir_tb, &compiled_tb.lean_path, "FfiAbiTbMatrix.lean", &batch_tb);

    // Execute live Miri and run 3-way classification.
    let mut miri_src = String::from(FFI_ABI_PROBE_FNS);
    for (id, func, args, _) in &pass_probes {
        let call_args = args
            .iter()
            .map(|bits| format!("core::hint::black_box({bits}_u32)"))
            .collect::<Vec<_>>()
            .join(", ");
        miri_src.push_str(&format!("\npub fn miri_{id}() -> u32 {{ {func}({call_args}) }}\n"));
    }
    miri_src.push_str(
        "\npub fn miri_c_panic_aborts() -> u32 { direct_extern_c_may_panic(core::hint::black_box(0_u32)) }\n",
    );
    miri_src.push_str(
        "\npub fn miri_conservative_c_as_sys() -> u32 { conservative_c_called_as_system(core::hint::black_box(41_u32)) }\n",
    );
    for (id, func, ret_ty) in &ub_probes {
        miri_src.push_str(&format!("\npub fn miri_{id}() -> {ret_ty} {{ {func}() }}\n"));
    }
    let miri_src_path = work_dir.join("ffi_abi_miri.rs");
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
    miri_cases.push(mk_miri_case(
        "c_panic_aborts",
        &miri_src_path,
        "miri_c_panic_aborts",
        Expectation::UnsupportedControl,
        None,
    ));
    miri_cases.push(mk_miri_case(
        "conservative_c_as_sys",
        &miri_src_path,
        "miri_conservative_c_as_sys",
        Expectation::Pass,
        Some(MirValue::Int { int_kind: IntKind::U32, bits: 42 }),
    ));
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
        .expect("execute live Miri batch for FFI ABI probes");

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

    // Non-unwinding `extern "C"` panic aborts in Miri (never unwinds across the
    // FFI boundary) and returns `.done (.aborted _)` in Lean v2 and Lean v3 TB.
    assert!(
        matches!(
            miri_outcomes["c_panic_aborts"],
            ObservedOutcome::AbnormalAbort { .. } | ObservedOutcome::Panic { .. }
        ),
        "c_panic_aborts: expected Miri abort/panic, got {:?}",
        miri_outcomes["c_panic_aborts"]
    );

    // Cross-foreign `C` <-> `system` passes in Miri on Linux x86-64 and fails
    // closed conservatively as `.unsupported` in Lean (not false UB).
    let c_as_sys_miri = observed_to_leg(&miri_outcomes["conservative_c_as_sys"]);
    assert_eq!(
        c_as_sys_miri,
        LegOutcome::Ok(canonical_mir_value(&MirValue::Int { int_kind: IntKind::U32, bits: 42 })),
        "conservative_c_as_sys: expected Miri Linux alias pass"
    );
    let c_as_sys_v = classify_three_way(
        &c_as_sys_miri,
        &LegOutcome::Unsupported("lean_kernel_unsupported".into()),
        &LegOutcome::Unsupported("refusal".into()),
        false,
        false,
    );
    assert!(!c_as_sys_v.blocks_merge, "conservative_c_as_sys: verdict={c_as_sys_v:?}");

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
