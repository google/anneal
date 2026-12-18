// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! CLI entry point for real-crate differential checks, Lean `ShadowTb` parity,
//! and quarantined reproducer bundle export.

use std::{
    env,
    path::{Path, PathBuf},
    process::{self, Command},
};

use anneal_itree_real_crate::{
    classify::{
        LegOutcome, MultiOracleSnapshot, ReconcileVerdict, UbFaultClassV2, classify_ub_diagnostic,
        miri_outcome_to_leg, reconcile_multi_oracle, rustc_outcome_hash,
    },
    ingest::{
        HarnessMode, TargetCompileOpts, ToolchainPaths, build_anneal_rt_rlib, compile_target_rlib,
        parse_cargo_toml_meta, run_build_script, run_miri_driver, run_rustc_driver,
        stage_crate_with_mode,
    },
    json_mini::OwnedTempDir,
    shadow_tb::{LeanShadowEnv, ShadowMutant, ShadowTbVerdict},
    shrink::{
        BoundaryTopology, RealCrateShrinkSig, ReducibleWitness, ShrinkStatement,
        write_quarantined_repro_bundle,
    },
    tb_recorder::{AccessKind, FreezeRange, RefKind, ShadowTbScope, TbEvent},
    telemetry::{RealCrateDetailTelemetry, SemanticDetailTelemetry},
};

fn usage() -> ! {
    eprintln!(
        "usage:\n  \
         itree-real-crate probe-shadow-tb <anneal_root> <olean_dir>\n  \
         itree-real-crate probe-zerocopy <zerocopy_crate_dir> [--quarantine-dir <dir>]"
    );
    process::exit(2);
}

fn run_shadow_tb_probe(anneal_root: &Path, olean_dir: &Path) -> Result<(), String> {
    let slug_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lean_env = LeanShadowEnv::discover(&slug_dir, anneal_root, olean_dir)?;
    let fr = || vec![FreezeRange { rel_off: 0, len: 4, is_frozen: true }];
    let acc = |tag, raw_handle_id| TbEvent::Access {
        alloc_id: 1,
        tag,
        raw_handle_id,
        kind: AccessKind::Write,
        off: 0,
        size: 4,
    };
    let a1_events = vec![
        TbEvent::Alloc { alloc_id: 1, size: 4, is_shared: false, root_tag: 10 },
        TbEvent::BeginFrame { frame_id: 1 },
        TbEvent::FnEntry {
            frame_id: 1,
            alloc_id: 1,
            new_tag: 11,
            parent_tag: 10,
            ref_kind: RefKind::Mutable,
            freeze_ranges: fr(),
            implicit_writes: false,
            off: 0,
            size: 4,
        },
        TbEvent::RawInherit {
            alloc_id: 1,
            raw_handle_id: 12,
            new_tag: 12,
            parent_tag: 11,
            off: 0,
            size: 4,
        },
        acc(11, Some(12)),
        TbEvent::Reborrow {
            alloc_id: 1,
            new_tag: 13,
            parent_tag: 11,
            ref_kind: RefKind::Mutable,
            freeze_ranges: fr(),
            two_phase: false,
            off: 0,
            size: 4,
        },
        acc(13, None),
        acc(11, Some(12)),
        TbEvent::ExitFrame { frame_id: 1 },
    ];
    let normal =
        lean_env.replay_events(&a1_events, ShadowTbScope::FullBodyInstrumented, ShadowMutant::None);
    let mutant = lean_env.replay_events(
        &a1_events,
        ShadowTbScope::FullBodyInstrumented,
        ShadowMutant::RawNewTag,
    );
    println!("raw_rewrite_after_child normal={normal:?} raw_new_tag_mutant={mutant:?}");
    match (&normal, &mutant) {
        (ShadowTbVerdict::Ok { .. }, ShadowTbVerdict::Ub { .. }) => Ok(()),
        _ => Err("ShadowTb raw_rewrite_after_child probe parity check failed".to_string()),
    }
}

/// Inspect git metadata of `crate_dir` without self-attesting
/// `verified_at_head`. Unauthenticated local CLI runs emit `stale` (`0`),
/// `timed_out` (`124`), or `failed_or_oom` (`1`) per provenance policy.
fn inspect_git_metadata(crate_dir: &Path) -> (String, String, i64) {
    let git_out = |args: &[&str]| -> Option<String> {
        let out = Command::new("git").arg("-C").arg(crate_dir).args(args).output().ok()?;
        if out.status.success() {
            Some(String::from_utf8_lossy(&out.stdout).trim().to_string())
        } else {
            None
        }
    };
    let sha = git_out(&["rev-parse", "HEAD"])
        .filter(|s| s.len() == 40 && s.chars().all(|c| c.is_ascii_hexdigit()))
        .unwrap_or_else(|| "0".repeat(40));
    let branch =
        git_out(&["rev-parse", "--abbrev-ref", "HEAD"]).unwrap_or_else(|| "detached".to_string());
    let ts =
        git_out(&["log", "-1", "--format=%ct"]).and_then(|s| s.parse::<i64>().ok()).unwrap_or(0);
    (sha, branch, ts)
}

#[derive(Default)]
struct ProbeCounters {
    agree: usize,
    unsound_missed: usize,
    value_mismatch: usize,
    sound_conservative: usize,
    undeclared_ub: usize,
    degraded: usize,
    tool_error: usize,
    panic_agreed: usize,
    expectation_mismatch: usize,
    recval_deltas: usize,
    borrow_deltas: usize,
    latent_layout_ub: usize,
    layout_val_div: usize,
}

fn accumulate_verdict(
    counters: &mut ProbeCounters,
    verdict: &ReconcileVerdict,
    expect_pass_match: bool,
    infra_err: bool,
    is_panic_expected: bool,
) {
    if !expect_pass_match {
        counters.expectation_mismatch += 1;
    }
    match verdict {
        ReconcileVerdict::RecursiveValidationDelta => counters.recval_deltas += 1,
        ReconcileVerdict::BorrowDialectDelta { .. } => counters.borrow_deltas += 1,
        ReconcileVerdict::LatentLayoutDependentUb => counters.latent_layout_ub += 1,
        ReconcileVerdict::LayoutDependentValueDivergence => counters.layout_val_div += 1,
        _ => {}
    }
    if infra_err {
        counters.tool_error += 1;
        return;
    }
    match verdict {
        ReconcileVerdict::Agree if expect_pass_match => counters.agree += 1,
        ReconcileVerdict::Agree => counters.value_mismatch += 1,
        ReconcileVerdict::ExpectedPreconditionUbAgreed if expect_pass_match => {
            counters.agree += 1;
            if is_panic_expected {
                counters.panic_agreed += 1;
            }
        }
        ReconcileVerdict::ExpectedPreconditionUbAgreed | ReconcileVerdict::UnsoundAccept { .. } => {
            counters.unsound_missed += 1
        }
        ReconcileVerdict::P0MissingUbExploitedByCompiler { .. }
        | ReconcileVerdict::LayoutDependentValueDivergence => counters.value_mismatch += 1,
        ReconcileVerdict::BorrowDialectDelta { .. }
        | ReconcileVerdict::RecursiveValidationDelta
        | ReconcileVerdict::ConservativeOverApprox { .. } => counters.sound_conservative += 1,
        ReconcileVerdict::LatentLayoutDependentUb => counters.undeclared_ub += 1,
        ReconcileVerdict::DegradedNoLean { .. } => counters.degraded += 1,
        ReconcileVerdict::ToolError { .. } => counters.tool_error += 1,
    }
}

fn run_zerocopy_probe(crate_dir: &Path, quarantine_dir: Option<&Path>) -> Result<(), String> {
    let tools = ToolchainPaths::discover()?;
    let meta = parse_cargo_toml_meta(&crate_dir.join("Cargo.toml"), &[])?;
    let (commit_sha, branch, commit_unix_ts) = inspect_git_metadata(crate_dir);
    let seam = r#"
#[inline(never)]
pub unsafe fn harness_ptr_inner_split(slice: &[u8], mid: usize) -> (usize, usize) {
    let ptr = super::PtrInner::from_ref(slice);
    // SAFETY: Caller supplies mid <= slice.len() in the defined probe case.
    let meta = unsafe { crate::util::MetadataOf::new_unchecked(mid) };
    let (l, r) = unsafe { ptr.split_at_unchecked(meta) };
    (l.meta().get(), r.meta().get())
}
"#;
    let mode_seam = HarnessMode::ChildModuleSeam {
        target_module_rel: "src/pointer/inner.rs".to_string(),
        seam_code: seam.to_string(),
        reexports: vec![(
            "src/pointer/mod.rs".to_string(),
            "inner::__anneal_harness as __anneal_ptr_inner_harness".to_string(),
        )],
    };
    let (_tmp, staged) = stage_crate_with_mode(crate_dir, &mode_seam)?;
    let work = OwnedTempDir::new("anneal-zc-work").map_err(|e| format!("workdir: {e}"))?;
    let dirs = run_build_script(&tools, &staged, &meta, work.path())?;
    let rlib_o0 = work.path().join("libzerocopy_o0.rlib");
    let rlib_o3 = work.path().join("libzerocopy_o3.rlib");
    let rlib_miri = work.path().join("libzerocopy_miri.rlib");
    for (out, opt_level, for_miri, label) in [
        (&rlib_o0, "0", false, "rustc O0"),
        (&rlib_o3, "3", false, "rustc O3"),
        (&rlib_miri, "0", true, "miri"),
    ] {
        compile_target_rlib(
            &tools,
            &staged,
            &meta,
            &dirs,
            out,
            TargetCompileOpts { opt_level, ub_checks: false, with_seam_cfg: true, for_miri },
        )?
        .map_err(|e| format!("{label} zerocopy failed: {e}"))?;
    }
    let _rt = build_anneal_rt_rlib(&tools, work.path(), false)?;

    let drv = work.path().join("drv.rs");
    std::fs::write(
        &drv,
        "extern crate zerocopy;\nfn main() {\n  let b = [10u8, 20, 30, 40];\n  let (l, r) = unsafe { zerocopy::pointer::__anneal_ptr_inner_harness::harness_ptr_inner_split(&b, 2) };\n  println!(\"{l}:{r}\");\n}\n",
    )
    .map_err(|e| format!("write drv: {e}"))?;

    let o0 =
        run_rustc_driver(&tools, &drv, work.path(), &[("zerocopy", &rlib_o0)], "0", false, None)?;
    let o3 =
        run_rustc_driver(&tools, &drv, work.path(), &[("zerocopy", &rlib_o3)], "3", false, None)?;
    let m_tb = run_miri_driver(
        &tools,
        &drv,
        &[("zerocopy", &rlib_miri)],
        &["-Zmiri-tree-borrows", "-Zmiri-symbolic-alignment-check"],
        None,
    )?;
    let m_sb = run_miri_driver(
        &tools,
        &drv,
        &[("zerocopy", &rlib_miri)],
        &["-Zmiri-symbolic-alignment-check"],
        None,
    )?;
    let defined_ok = [
        o0.compile_ok && o0.exit_code == 0 && o0.stdout.trim() == "2:2",
        o3.compile_ok && o3.exit_code == 0 && o3.stdout.trim() == "2:2",
        m_tb.compile_ok && m_tb.exit_code == 0 && m_tb.stdout.trim() == "2:2",
        m_sb.compile_ok && m_sb.exit_code == 0 && m_sb.stdout.trim() == "2:2",
    ]
    .into_iter()
    .all(|ok| ok);

    let drv_bad = work.path().join("drv_bad.rs");
    std::fs::write(
        &drv_bad,
        "extern crate zerocopy;\nfn main() {\n  let b = [10u8, 20, 30, 40];\n  let _ = unsafe { zerocopy::pointer::__anneal_ptr_inner_harness::harness_ptr_inner_split(&b, 5) };\n}\n",
    )
    .map_err(|e| format!("write drv_bad: {e}"))?;
    let m_bad = run_miri_driver(
        &tools,
        &drv_bad,
        &[("zerocopy", &rlib_miri)],
        &["-Zmiri-tree-borrows", "-Zmiri-symbolic-alignment-check"],
        None,
    )?;
    let bad_class = classify_ub_diagnostic(&m_bad.stderr, false);
    let ub_band_ok = m_bad.compile_ok
        && m_bad.exit_code != 0
        && matches!(bad_class, UbFaultClassV2::SpatialPointerUb);

    let o0_hash = rustc_outcome_hash(&o0);
    let o3_hash = rustc_outcome_hash(&o3);
    let defined_snap = MultiOracleSnapshot {
        expected_precondition_ub: false,
        o0_hash,
        o3_hash,
        o3_ubchecks: LegOutcome::NotRun,
        miri_tb: miri_outcome_to_leg(&m_tb, false),
        miri_sb: miri_outcome_to_leg(&m_sb, false),
        miri_recval: LegOutcome::NotRun,
        shadow_tb: LegOutcome::NotRun,
        lean_v2: LegOutcome::NotRun,
        lean_at_entry_or_retag: false,
        layout_seed_miri_ub: false,
        layout_seed_value_changed: false,
        infra_error: None,
    };
    let defined_verdict = reconcile_multi_oracle(&defined_snap);
    let ub_snap = MultiOracleSnapshot {
        expected_precondition_ub: true,
        o0_hash: None,
        o3_hash: None,
        miri_tb: miri_outcome_to_leg(&m_bad, false),
        miri_sb: LegOutcome::NotRun,
        ..defined_snap.clone()
    };
    let ub_verdict = reconcile_multi_oracle(&ub_snap);

    let mut counters = ProbeCounters::default();
    let any_timeout =
        o0.timed_out || o3.timed_out || m_tb.timed_out || m_sb.timed_out || m_bad.timed_out;
    let defined_infra_err = !o0.compile_ok
        || !o3.compile_ok
        || !m_tb.compile_ok
        || m_tb.miri_unsupported
        || !m_sb.compile_ok
        || m_sb.miri_unsupported
        || o0.timed_out
        || o3.timed_out
        || m_tb.timed_out
        || m_sb.timed_out;
    let ub_infra_err = !m_bad.compile_ok || m_bad.miri_unsupported || m_bad.timed_out;
    accumulate_verdict(&mut counters, &defined_verdict, defined_ok, defined_infra_err, false);
    accumulate_verdict(&mut counters, &ub_verdict, ub_band_ok, ub_infra_err, true);

    let (build_freshness, build_exit_code) = if any_timeout {
        ("timed_out", 124)
    } else if counters.tool_error > 0 {
        ("failed_or_oom", 1)
    } else {
        ("stale", 0)
    };
    let overall_status = if counters.expectation_mismatch > 0
        || counters.tool_error > 0
        || counters.unsound_missed > 0
        || counters.value_mismatch > 0
        || counters.undeclared_ub > 0
    {
        "FAIL"
    } else {
        "UNVERIFIED"
    };

    if defined_ok
        && ub_band_ok
        && matches!(defined_verdict, ReconcileVerdict::DegradedNoLean { .. })
        && matches!(ub_verdict, ReconcileVerdict::DegradedNoLean { .. })
    {
        println!(
            "zerocopy child-module seam PtrInner::split_at_unchecked (sha={}): defined=OK (o0/o3/tb/sb=2:2), expected_ub={}",
            &commit_sha[..8],
            bad_class.as_str(),
        );
    }

    if let Some(qdir) = quarantine_dir {
        let witness = ReducibleWitness {
            keep_noinline_boundary: true,
            keep_raw_before_reborrow_order: false,
            keep_two_phase_site: false,
            statements: vec![ShrinkStatement {
                code: std::fs::read_to_string(&drv_bad).unwrap_or_default(),
                pinned_noinline_boundary: true,
                pinned_raw_order: false,
                pinned_two_phase_site: false,
            }],
            payload_len: 4,
        };
        let sig = RealCrateShrinkSig {
            target_id: "zerocopy::PtrInner::split_at_unchecked".into(),
            harness_mode: mode_seam.telemetry_label().into(),
            boundary_topology: BoundaryTopology::SeparateCrateNoinline,
            verdict_class: bad_class.as_str().into(),
            o0_o3_diverged: o0.stdout.trim() != o3.stdout.trim(),
            miri_tb_ub_class: Some(bad_class.as_str().into()),
            miri_sb_ub_class: None,
            shadow_tb_outcome: None,
            expected_precondition_ub: true,
        };
        let _ = write_quarantined_repro_bundle(qdir, &witness, &sig, "")?;
    }

    let sem = SemanticDetailTelemetry {
        repo: "google/zerocopy".to_string(),
        branch,
        commit_sha,
        commit_unix_ts,
        mir_dialect: "mir_v2_tree_borrows".to_string(),
        environment_profile: "local_real_crate".to_string(),
        build_freshness: build_freshness.to_string(),
        build_exit_code,
        overall_status: overall_status.to_string(),
        source_url: "https://github.com/google/zerocopy".to_string(),
        suite: "itree_real_crate_zerocopy".to_string(),
        legs: vec![
            "rustc_o0".into(),
            "rustc_o3".into(),
            "miri_tree_borrows".into(),
            "miri_sb".into(),
        ],
        compared_count: 2,
        agree_count: counters.agree,
        unsound_missed_fault_count: counters.unsound_missed,
        value_mismatch_count: counters.value_mismatch,
        kernel_checked_count: 0,
        sound_conservative_abstraction_count: counters.sound_conservative,
        undeclared_ub_fault_count: counters.undeclared_ub,
        disclosed_gap_count: 0,
        degraded_count: counters.degraded,
        tool_error_count: counters.tool_error,
        panic_agreed_count: counters.panic_agreed,
        expectation_mismatch_count: counters.expectation_mismatch,
    };
    let rc = RealCrateDetailTelemetry {
        target_id: "zerocopy::PtrInner::split_at_unchecked".to_string(),
        harness_mode: mode_seam.telemetry_label().into(),
        shadow_tb_scope: "not_executed".to_string(),
        mir_eval_status: "unavailable_profile_v2_calls_adts".to_string(),
        gated_legs: vec![
            "ctfe_nonconst".into(),
            "shadow_tb_not_executed".into(),
            "lean_v2_not_executed".into(),
        ],
        recursive_validation_delta_count: counters.recval_deltas,
        borrow_dialect_delta_count: counters.borrow_deltas,
        latent_layout_dependent_ub_count: counters.latent_layout_ub,
        layout_dependent_value_divergence_count: counters.layout_val_div,
    };
    println!("{}", sem.to_json_line()?);
    println!("{}", rc.to_json_line());
    if !defined_ok {
        return Err(format!(
            "zerocopy defined-band mismatch: o0={o0:?} o3={o3:?} tb={m_tb:?} sb={m_sb:?}"
        ));
    }
    if !ub_band_ok {
        return Err(format!(
            "expected SpatialPointerUb on out-of-bounds input, got {bad_class:?}: {}",
            m_bad.stderr
        ));
    }
    if !matches!(defined_verdict, ReconcileVerdict::DegradedNoLean { .. }) {
        return Err(format!("defined-band reconcile verdict mismatch: {defined_verdict:?}"));
    }
    if !matches!(ub_verdict, ReconcileVerdict::DegradedNoLean { .. }) {
        return Err(format!("expected-UB reconcile verdict mismatch: {ub_verdict:?}"));
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    let res = match args.first().map(String::as_str) {
        Some("probe-shadow-tb") if args.len() == 3 => {
            run_shadow_tb_probe(Path::new(&args[1]), Path::new(&args[2]))
        }
        Some("probe-zerocopy") if args.len() == 2 => run_zerocopy_probe(Path::new(&args[1]), None),
        Some("probe-zerocopy") if args.len() == 4 && args[2] == "--quarantine-dir" => {
            run_zerocopy_probe(Path::new(&args[1]), Some(Path::new(&args[3])))
        }
        _ => usage(),
    };
    if let Err(err) = res {
        eprintln!("ERROR: {err}");
        process::exit(1);
    }
}
