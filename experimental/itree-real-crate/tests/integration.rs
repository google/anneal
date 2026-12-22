// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    env, fs,
    path::{Path, PathBuf},
};

use anneal_itree_real_crate::{
    classify::{
        LegOutcome, MirFaultSite, MultiOracleSnapshot, ReconcileVerdict, UbFaultClassV2,
        check_deref_and_ptr_arith_spatial_bounds, classify_ub_diagnostic, miri_outcome_to_leg,
        reconcile_multi_oracle, rustc_outcome_hash, shadow_verdict_to_leg, ubchecks_outcome_to_leg,
    },
    ingest::{
        ExecOutcome, HarnessMode, TargetCompileOpts, ToolchainPaths, build_anneal_rt_rlib,
        compile_target_rlib, parse_cargo_toml_meta, run_build_script, run_miri_driver,
        run_rustc_driver, stage_crate_with_mode,
    },
    json_mini::{OwnedTempDir, run_command_with_timeout},
    shadow_tb::{LeanShadowEnv, ShadowMutant, ShadowTbVerdict},
    shrink::{
        BoundaryTopology, RealCrateShrinkSig, ReducibleWitness, ShrinkStatement, shrink_witness,
        write_quarantined_repro_bundle,
    },
    tb_recorder::{AccessKind, FreezeRange, RefKind, ShadowTbScope, TbEvent},
    telemetry::{
        ALPHA_BANNER_DEFAULT, RealCrateDetailTelemetry, SemanticDetailTelemetry, TRUST_TIER_DEFAULT,
    },
};

fn slug_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn anneal_root() -> PathBuf {
    slug_dir().parent().and_then(Path::parent).expect("repo root").to_path_buf()
}

fn require_env(var: &str) -> Option<String> {
    if let Ok(v) = env::var(var) {
        return Some(v);
    }
    assert!(env::var("ANNEAL_EXP_REQUIRE_LOCAL_ORACLES").is_err(), "{var} required");
    eprintln!("SKIPPED: set {var}");
    None
}

fn lean_env_if_available() -> Option<LeanShadowEnv> {
    let olean = PathBuf::from(require_env("ANNEAL_SHADOW_TB_OLEAN_DIR")?);
    assert!(
        olean.join("Anneal/MiriTreeBorrows/Retag.olean").is_file(),
        "missing prebuilt Retag.olean in {}",
        olean.display()
    );
    Some(LeanShadowEnv::discover(&slug_dir(), &anneal_root(), &olean).expect("LeanShadowEnv"))
}

#[test]
fn classifier_precedence_spatial_bounds_and_disambiguation() {
    use UbFaultClassV2 as F;
    let chk_cls = |d: &str, h: bool, e: F| assert_eq!(classify_ub_diagnostic(d, h), e, "diag={d}");
    let c = |d: &str, e: F| chk_cls(d, false, e);
    c(
        "error: Undefined Behavior: write access is foreign to the protected tag <12>",
        F::TreeBorrowsProtector,
    );
    chk_cls(
        "error: Undefined Behavior: reborrow through <9> is forbidden (initial state Reserved)",
        true,
        F::TwoPhaseConflict,
    );
    c(
        "error: Undefined Behavior: reborrow through <9> is forbidden (initial state Reserved)",
        F::TreeBorrowsDisabled,
    );
    c(
        "error: Undefined Behavior: only grants SharedReadOnly permission on the borrow stack",
        F::StackedBorrowsTag,
    );
    c(
        "thread 'main' panicked at library/core/src/ptr/mod.rs:531:5:\nunsafe precondition(s) violated: copy_nonoverlapping",
        F::LibraryPreconditionUb,
    );
    c(
        "thread 'main' panicked at /tmp/user_crate/src/main.rs:4:22:\nmisaligned pointer dereference: address must be a multiple of 0x4",
        F::LibraryPreconditionUb,
    );
    c(
        "thread 'main' panicked at /tmp/user_crate/src/main.rs:7:19:\nnull pointer dereference occurred",
        F::LibraryPreconditionUb,
    );
    c(
        "error: Undefined Behavior: constructing invalid value of type &[u8]: dangling reference",
        F::SpatialPointerUb,
    );
    c(
        "error: Undefined Behavior: constructing invalid value of type &u8: encountered a dangling reference (0x100[noalloc] has no provenance)",
        F::SpatialPointerUb,
    );
    c(
        "error: Undefined Behavior: `copy_nonoverlapping` called on overlapping ranges",
        F::SpatialPointerUb,
    );
    c(
        "error: Undefined Behavior: constructing invalid value: encountered 0x01, expected TriRepr",
        F::ValidityOrUninitUb,
    );
    c(
        "thread 'main' panicked at /tmp/user_crate/src/main.rs:5:9:\nunsafe precondition(s) violated: is foreign to the protected tag <9>",
        F::LibraryPreconditionUb,
    );
    c(
        "error: Undefined Behavior: tree borrows disabled reserved state conflict",
        F::TreeBorrowsDisabled,
    );
    c(
        "error: Undefined Behavior: `ptr_offset_from` called on pointers into different allocations",
        F::SpatialPointerUb,
    );
    c("error: Undefined Behavior: `assume` called with `false`", F::UnreachableOrNoUnwind);
    c(
        "help: the accessed tag <1> is foreign to the protected tag <2>\nerror: Undefined Behavior: write access through <3> is forbidden\nerror: Undefined Behavior: constructing invalid value at .0\n --> /src/immutable_dangling_test.rs:4:5\n = note: inside `_protector::bad`\n",
        F::ValidityOrUninitUb,
    );
    assert!(matches!(
        classify_ub_diagnostic(
            "thread 'main' panicked at /tmp/_protector_dangling/foo.rs:10:5:\nexplicit panic mentioning protected tag <1> and dangling",
            false
        ),
        UbFaultClassV2::Unclassified { .. }
    ));

    let oob_ptr = MirFaultSite::PtrArithCoreCall {
        alloc_live: true,
        alloc_len: 2,
        base_offset: Some(0),
        byte_delta: 4,
    };
    assert_eq!(
        check_deref_and_ptr_arith_spatial_bounds(&oob_ptr),
        UbFaultClassV2::SpatialPointerUb
    );
    let tri_repr = MirFaultSite::DerefLoad {
        alloc_live: true,
        alloc_len: 1,
        alloc_align: 1,
        offset: Some(0),
        pointee_size: 1,
        pointee_align: 1,
        has_bit_validity_invariant: true,
        contains_uninit_byte: false,
    };
    assert_eq!(
        check_deref_and_ptr_arith_spatial_bounds(&tri_repr),
        UbFaultClassV2::ValidityOrUninitUb
    );

    let base_ok = MultiOracleSnapshot {
        expected_precondition_ub: false,
        o0_hash: Some(1),
        o3_hash: Some(1),
        o3_ubchecks: LegOutcome::Ok,
        miri_tb: LegOutcome::Ok,
        miri_sb: LegOutcome::Ok,
        miri_recval: LegOutcome::Ok,
        shadow_tb: LegOutcome::Ok,
        lean_v2: LegOutcome::Ok,
        lean_at_entry_or_retag: false,
        layout_seed_miri_ub: false,
        layout_seed_value_changed: false,
        infra_error: None,
    };
    let all_not_run = MultiOracleSnapshot {
        o0_hash: None,
        o3_hash: None,
        o3_ubchecks: LegOutcome::NotRun,
        miri_tb: LegOutcome::NotRun,
        miri_sb: LegOutcome::NotRun,
        miri_recval: LegOutcome::NotRun,
        shadow_tb: LegOutcome::NotRun,
        lean_v2: LegOutcome::NotRun,
        ..base_ok.clone()
    };
    let mk = |f: fn(&mut MultiOracleSnapshot)| {
        let mut s = base_ok.clone();
        f(&mut s);
        s
    };
    let mk_nr = |f: fn(&mut MultiOracleSnapshot)| {
        let mut s = all_not_run.clone();
        f(&mut s);
        s
    };
    let outcome =
        |compile_ok, miri_unsupported, exit_code, stdout: &str, stderr: &str| ExecOutcome {
            compile_ok,
            miri_unsupported,
            timed_out: false,
            exit_code,
            stdout: stdout.into(),
            stderr: stderr.into(),
        };

    assert_eq!(
        reconcile_multi_oracle(&mk(|s| {
            s.miri_recval = LegOutcome::Ub(UbFaultClassV2::ValidityOrUninitUb);
            s.lean_v2 = LegOutcome::Ub(UbFaultClassV2::ValidityOrUninitUb);
            s.lean_at_entry_or_retag = true;
        })),
        ReconcileVerdict::RecursiveValidationDelta
    );
    let mut s = base_ok.clone();
    s.layout_seed_miri_ub = true;
    s.layout_seed_value_changed = true;
    assert_eq!(reconcile_multi_oracle(&s), ReconcileVerdict::LatentLayoutDependentUb);
    assert_eq!(
        shadow_verdict_to_leg(&ShadowTbVerdict::Ub { reason: "deadAlloc:1".into() }),
        LegOutcome::Ub(UbFaultClassV2::SpatialPointerUb)
    );
    assert!(matches!(
        shadow_verdict_to_leg(&ShadowTbVerdict::ToolError {
            detail: "TRACE_ERR:missingTag:99".into()
        }),
        LegOutcome::ToolError(_)
    ));

    assert_eq!(reconcile_multi_oracle(&base_ok), ReconcileVerdict::Agree);
    assert_eq!(
        reconcile_multi_oracle(&mk(|s| {
            s.miri_tb = LegOutcome::Ub(UbFaultClassV2::TreeBorrowsDisabled);
            s.shadow_tb = LegOutcome::Ub(UbFaultClassV2::TreeBorrowsDisabled);
            s.lean_v2 = LegOutcome::Ub(UbFaultClassV2::TreeBorrowsDisabled);
        })),
        ReconcileVerdict::Agree
    );
    // Verify `-Zub-checks=yes` preconditions against compatible UB classes.
    for cls in [F::SpatialPointerUb, F::ValidityOrUninitUb, F::UnreachableOrNoUnwind] {
        let s = MultiOracleSnapshot {
            expected_precondition_ub: true,
            miri_tb: LegOutcome::Ub(cls.clone()),
            o3_ubchecks: LegOutcome::Ub(F::LibraryPreconditionUb),
            lean_v2: LegOutcome::Ub(cls),
            ..base_ok.clone()
        };
        assert_eq!(reconcile_multi_oracle(&s), ReconcileVerdict::ExpectedPreconditionUbAgreed);
    }
    // Expected-UB and default UB handling agree cleanly on DegradedNoLean.
    for (exp_ub, lean_state) in [
        (true, LegOutcome::NotRun),
        (true, LegOutcome::Unsupported("v2_adt".into())),
        (false, LegOutcome::NotRun),
        (false, LegOutcome::Unsupported("v2_adt".into())),
    ] {
        let s = MultiOracleSnapshot {
            expected_precondition_ub: exp_ub,
            miri_tb: LegOutcome::Ub(F::SpatialPointerUb),
            shadow_tb: LegOutcome::NotRun,
            lean_v2: lean_state,
            ..base_ok.clone()
        };
        assert!(matches!(reconcile_multi_oracle(&s), ReconcileVerdict::DegradedNoLean { .. }));
    }
    assert!(matches!(
        reconcile_multi_oracle(&mk(|s| s.lean_v2 = LegOutcome::NotRun)),
        ReconcileVerdict::DegradedNoLean { .. }
    ));

    for f in [
        (|s| s.miri_tb = LegOutcome::Ub(F::TreeBorrowsDisabled)) as fn(&mut MultiOracleSnapshot),
        |s| {
            s.miri_tb = LegOutcome::Ub(F::SpatialPointerUb);
            s.shadow_tb = LegOutcome::Ub(F::TreeBorrowsDisabled);
        },
        |s| {
            s.miri_tb = LegOutcome::Ub(F::TreeBorrowsDisabled);
            s.shadow_tb = LegOutcome::Ub(F::SpatialPointerUb);
            s.lean_v2 = LegOutcome::NotRun;
        },
        |s| {
            s.miri_sb = LegOutcome::Ub(F::StackedBorrowsTag);
            s.miri_recval = LegOutcome::Ub(F::ValidityOrUninitUb);
        },
        |s| {
            s.expected_precondition_ub = true;
            s.miri_recval = LegOutcome::Ub(F::ValidityOrUninitUb);
            s.lean_v2 = LegOutcome::Ub(F::ValidityOrUninitUb);
            s.lean_at_entry_or_retag = true;
        },
        |s| {
            s.expected_precondition_ub = true;
            s.miri_tb = LegOutcome::Ub(F::TreeBorrowsDisabled);
            s.lean_v2 = LegOutcome::NotRun;
        },
        |s| {
            s.miri_tb = LegOutcome::Ub(F::SpatialPointerUb);
            s.shadow_tb = LegOutcome::Ub(F::TreeBorrowsDisabled);
            s.lean_v2 = LegOutcome::Ub(F::SpatialPointerUb);
        },
    ] {
        assert!(matches!(reconcile_multi_oracle(&mk(f)), ReconcileVerdict::UnsoundAccept { .. }));
    }

    assert!(matches!(reconcile_multi_oracle(&all_not_run), ReconcileVerdict::ToolError { .. }));
    for snap in [
        mk_nr(|s| s.lean_v2 = LegOutcome::Ub(UbFaultClassV2::ValidityOrUninitUb)),
        mk_nr(|s| s.miri_tb = LegOutcome::Ok),
        mk(|s| {
            s.miri_tb = LegOutcome::Unsupported("not_built".into());
            s.shadow_tb = LegOutcome::Ub(UbFaultClassV2::TreeBorrowsDisabled);
        }),
        mk(|s| {
            s.miri_tb = LegOutcome::Ub(UbFaultClassV2::TreeBorrowsDisabled);
            s.shadow_tb = LegOutcome::ToolError("TRACE_ERR:missingTag:99".into());
        }),
        mk(|s| s.miri_sb = LegOutcome::Ub(UbFaultClassV2::Unclassified { token: "unk".into() })),
        mk(|s| {
            s.o3_ubchecks = LegOutcome::Ub(UbFaultClassV2::Unclassified { token: "unk".into() });
            s.miri_sb = LegOutcome::Ub(UbFaultClassV2::StackedBorrowsTag);
        }),
        mk(|s| {
            s.miri_tb = LegOutcome::Ub(UbFaultClassV2::SpatialPointerUb);
            s.lean_v2 = LegOutcome::Ub(UbFaultClassV2::Unclassified { token: "unk".into() });
        }),
        mk(|s| {
            s.expected_precondition_ub = true;
            s.miri_tb = LegOutcome::Ub(UbFaultClassV2::Unclassified { token: "unknown".into() });
        }),
    ] {
        assert!(matches!(reconcile_multi_oracle(&snap), ReconcileVerdict::ToolError { .. }));
    }

    // Compiler O0 vs O3 divergence (value delta and O3 abnormal exit/trap)
    // beats dialect and conservative deltas.
    let o0_ok = outcome(true, false, 0, "2:2\n", "");
    let o3_trap = outcome(true, false, 132, "", "");
    let o3_flush_abort = outcome(true, false, 134, "2:2\n", "");
    assert_eq!(rustc_outcome_hash(&outcome(false, false, 1, "", "")), None);
    assert_eq!(rustc_outcome_hash(&ExecOutcome { timed_out: true, ..o0_ok.clone() }), None);
    for snap in [
        mk(|s| {
            s.o0_hash = Some(109);
            s.o3_hash = Some(20);
            s.miri_sb = LegOutcome::Ub(UbFaultClassV2::StackedBorrowsTag);
        }),
        mk(|s| {
            s.o0_hash = Some(1);
            s.o3_hash = Some(2);
            s.lean_v2 = LegOutcome::Ub(UbFaultClassV2::ValidityOrUninitUb);
        }),
        MultiOracleSnapshot {
            o0_hash: rustc_outcome_hash(&o0_ok),
            o3_hash: rustc_outcome_hash(&o3_trap),
            ..base_ok.clone()
        },
        MultiOracleSnapshot {
            o0_hash: rustc_outcome_hash(&o0_ok),
            o3_hash: rustc_outcome_hash(&o3_flush_abort),
            ..base_ok.clone()
        },
    ] {
        assert!(matches!(
            reconcile_multi_oracle(&snap),
            ReconcileVerdict::P0MissingUbExploitedByCompiler { .. }
        ));
    }

    assert!(matches!(
        reconcile_multi_oracle(&mk(|s| {
            s.shadow_tb = LegOutcome::Ub(UbFaultClassV2::TreeBorrowsDisabled);
        })),
        ReconcileVerdict::ConservativeOverApprox { .. }
    ));
    assert!(matches!(
        reconcile_multi_oracle(&mk(|s| {
            s.miri_recval = LegOutcome::Ub(UbFaultClassV2::ValidityOrUninitUb);
            s.lean_v2 = LegOutcome::NotRun;
        })),
        ReconcileVerdict::ConservativeOverApprox { .. }
    ));
    assert!(matches!(
        reconcile_multi_oracle(&mk(|s| {
            s.miri_sb = LegOutcome::Ub(UbFaultClassV2::StackedBorrowsTag);
            s.lean_v2 = LegOutcome::NotRun;
        })),
        ReconcileVerdict::BorrowDialectDelta { .. }
    ));

    assert!(matches!(
        miri_outcome_to_leg(&outcome(false, false, 1, "", "error[E0425]: x"), false),
        LegOutcome::ToolError(_)
    ));
    assert!(matches!(
        miri_outcome_to_leg(
            &outcome(true, true, 1, "", "error: unsupported operation: asm"),
            false
        ),
        LegOutcome::Unsupported(_)
    ));
    assert!(matches!(
        miri_outcome_to_leg(
            &outcome(
                true,
                false,
                101,
                "",
                "thread 'main' panicked at x.rs:1:1:\nunsafe precondition(s) violated: fake"
            ),
            false
        ),
        LegOutcome::ToolError(_)
    ));
    assert_eq!(
        ubchecks_outcome_to_leg(&outcome(
            true,
            false,
            134,
            "",
            "thread 'main' panicked at foo.rs:2:5:\nunsafe precondition(s) violated: align\n",
        )),
        LegOutcome::Ub(UbFaultClassV2::LibraryPreconditionUb)
    );
}

#[test]
fn shrinker_locks_noinline_boundary_and_quarantines_repro() {
    let stmt = |code: &str, pin: bool| ShrinkStatement {
        code: code.into(),
        pinned_noinline_boundary: pin,
        pinned_raw_order: pin,
        pinned_two_phase_site: false,
    };
    let witness = ReducibleWitness {
        keep_noinline_boundary: true,
        keep_raw_before_reborrow_order: true,
        keep_two_phase_site: true,
        statements: vec![
            stmt("let dead_buf = [0u8; 8];", false),
            stmt(
                "#[inline(never)] fn callee(x: &mut i32, p: *mut i32) -> i32 { *x = 1; unsafe { *p = 2 }; *x }",
                true,
            ),
            stmt("let unused_var = 7usize;", false),
        ],
        payload_len: 16,
    };
    let locked = RealCrateShrinkSig {
        target_id: "synthetic::noinline_alias".into(),
        harness_mode: "external_public_api".into(),
        boundary_topology: BoundaryTopology::SingleFileNoinline,
        verdict_class: "BorrowAliasingUb".into(),
        o0_o3_diverged: true,
        miri_tb_ub_class: Some("BorrowAliasingUb(TreeBorrowsDisabled)".into()),
        miri_sb_ub_class: Some("BorrowAliasingUb(StackedBorrowsTag)".into()),
        shadow_tb_outcome: Some("UB:childAccessForbidden".into()),
        expected_precondition_ub: false,
    };
    let (shrunk, stats) = shrink_witness(&witness, &locked, 32, |cand| {
        if cand.statements.iter().any(|s| s.pinned_noinline_boundary) {
            Some(locked.clone())
        } else {
            None
        }
    });
    assert_eq!(shrunk.statements.len(), 1);
    assert_eq!(shrunk.payload_len, 0);
    assert!(stats.accepted_reductions >= 2);

    let qdir = OwnedTempDir::new("anneal-quarantine-test").expect("tempdir");
    let hash =
        write_quarantined_repro_bundle(qdir.path(), &shrunk, &locked, "{}\n").expect("bundle");
    let bundle_dir = qdir.path().join(format!("repro_{hash}"));
    assert!(bundle_dir.join("manifest.json").is_file());

    // Negative quarantine checks: symlink dir, permissive mode, owner uid,
    // symlink bundle dir, and symlink manifest file.
    #[cfg(unix)]
    {
        use std::os::unix::fs::{MetadataExt, PermissionsExt, symlink};
        assert_eq!(
            fs::symlink_metadata(&bundle_dir).unwrap().uid(),
            fs::symlink_metadata(qdir.path()).unwrap().uid()
        );
        let write_q = |p: &Path| write_quarantined_repro_bundle(p, &shrunk, &locked, "{}\n");
        let real_target = qdir.path().join("real_q");
        fs::create_dir(&real_target).expect("mkdir");
        fs::set_permissions(&real_target, fs::Permissions::from_mode(0o700)).expect("chmod");
        let sym_qdir = qdir.path().join("sym_q");
        symlink(&real_target, &sym_qdir).expect("symlink qdir");
        assert!(write_q(&sym_qdir).is_err());

        let perm_qdir = qdir.path().join("perm_q");
        fs::create_dir(&perm_qdir).expect("mkdir");
        fs::set_permissions(&perm_qdir, fs::Permissions::from_mode(0o755)).expect("chmod 755");
        assert!(write_q(&perm_qdir).is_err());

        let sym_bundle_root = OwnedTempDir::new("anneal-q-symbundle").expect("tempdir");
        let pre_bundle = sym_bundle_root.path().join(format!("repro_{hash}"));
        symlink(&real_target, &pre_bundle).expect("symlink bundle");
        assert!(write_q(sym_bundle_root.path()).is_err());

        let sym_file_root = OwnedTempDir::new("anneal-q-symfile").expect("tempdir");
        let file_bundle = sym_file_root.path().join(format!("repro_{hash}"));
        fs::create_dir(&file_bundle).expect("mkdir");
        fs::set_permissions(&file_bundle, fs::Permissions::from_mode(0o700)).expect("chmod");
        symlink("/etc/hosts", file_bundle.join("manifest.json")).expect("symlink manifest");
        assert!(write_q(sym_file_root.path()).is_err());
    }
}

#[test]
fn telemetry_enforces_alpha_honesty_invariants() {
    let sem = SemanticDetailTelemetry {
        repo: "google/zerocopy".into(),
        branch: "main".into(),
        commit_sha: "6059484d9b6f83637309c36c963a872c5fe1bfe3".into(),
        commit_unix_ts: 1_764_800_000,
        mir_dialect: "mir_v2_tree_borrows".into(),
        environment_profile: "local_real_crate".into(),
        build_freshness: "verified_at_head".into(),
        build_exit_code: 0,
        overall_status: "PASS".into(),
        source_url: "https://github.com/google/zerocopy".into(),
        suite: "itree_real_crate".into(),
        legs: vec![
            "rustc_o0".into(),
            "miri_tree_borrows".into(),
            "lean_compositional_itree".into(),
        ],
        compared_count: 2,
        agree_count: 2,
        unsound_missed_fault_count: 0,
        value_mismatch_count: 0,
        kernel_checked_count: 0,
        sound_conservative_abstraction_count: 0,
        undeclared_ub_fault_count: 0,
        disclosed_gap_count: 0,
        degraded_count: 0,
        tool_error_count: 0,
        panic_agreed_count: 1,
        expectation_mismatch_count: 0,
    };
    let json_line = sem.to_json_line().expect("valid");
    assert!(json_line.contains(ALPHA_BANNER_DEFAULT));
    assert!(json_line.contains(TRUST_TIER_DEFAULT));
    assert!(json_line.contains("\"kernel_checked_count\":0"));
    assert!(json_line.contains("\"panic_agreed_count\":1"));

    // Hard failure counters require FAIL rather than UNVERIFIED or PASS.
    let valid_fail = SemanticDetailTelemetry {
        overall_status: "FAIL".into(),
        agree_count: 1,
        unsound_missed_fault_count: 1,
        ..sem.clone()
    };
    assert!(valid_fail.to_json_line().is_ok());

    let chk_bad = |f: fn(&mut SemanticDetailTelemetry)| {
        let mut bad = sem.clone();
        f(&mut bad);
        assert!(bad.to_json_line().is_err(), "expected validation error for {bad:?}");
    };
    chk_bad(|s| s.mir_dialect = "profile_v2".into());
    chk_bad(|s| s.unsound_missed_fault_count = 1);
    chk_bad(|s| {
        s.overall_status = "UNVERIFIED".into();
        s.agree_count = 1;
        s.unsound_missed_fault_count = 1;
    });
    chk_bad(|s| {
        s.agree_count = 3;
        s.compared_count = 2;
    });
    chk_bad(|s| s.panic_agreed_count = 3);
    chk_bad(|s| s.legs = vec!["rustc_o0".into(), "miri_tree_borrows".into()]);
    chk_bad(|s| s.legs = vec!["rustc_o0".into(), "lean_compositional_itree".into()]);
    chk_bad(|s| {
        s.build_freshness = "dirty_or_untracked".into();
        s.overall_status = "UNVERIFIED".into();
    });
    chk_bad(|s| s.build_freshness = "stale".into());
    chk_bad(|s| {
        s.build_freshness = "failed_or_oom".into();
        s.overall_status = "UNVERIFIED".into();
    });
    chk_bad(|s| {
        s.agree_count = 0;
        s.panic_agreed_count = 0;
        s.compared_count = 0;
    });

    let rc = RealCrateDetailTelemetry {
        target_id: "zerocopy::PtrInner::split_at_unchecked".into(),
        harness_mode: "child_module_seam".into(),
        shadow_tb_scope: "boundary_only_opaque_callee".into(),
        mir_eval_status: "unavailable_profile_v2_calls_adts".into(),
        gated_legs: vec!["ctfe_nonconst".into()],
        recursive_validation_delta_count: 1,
        borrow_dialect_delta_count: 0,
        latent_layout_dependent_ub_count: 0,
        layout_dependent_value_divergence_count: 0,
    };
    assert!(rc.to_json_line().contains("unavailable_profile_v2_calls_adts"));
}

#[test]
fn shadow_tb_programmatic_parity_and_planted_negative_controls() {
    let Some(lean_env) = lean_env_if_available() else {
        return;
    };
    let tools = ToolchainPaths::discover().expect("pinned rustc+miri toolchain");

    let work = OwnedTempDir::new("anneal-tb-programmatic").expect("workdir");
    let rt_rlib = build_anneal_rt_rlib(&tools, work.path(), false).expect("build anneal_rt");
    let rt_miri = build_anneal_rt_rlib(&tools, work.path(), true).expect("build anneal_rt miri");
    let run_o0 = |drv: &Path| {
        run_rustc_driver(&tools, drv, work.path(), &[("anneal_rt", &rt_rlib)], "0", false, None)
            .expect("rustc o0")
    };
    let run_miri = |drv: &Path| {
        run_miri_driver(&tools, drv, &[("anneal_rt", &rt_miri)], &["-Zmiri-tree-borrows"], None)
            .expect("miri tb")
    };

    let w_drv = |name: &str, body: &str| {
        let p = work.path().join(name);
        fs::write(&p, body).expect("write drv");
        p
    };

    // 1. Raw-pointer parent-tag inheritance across child rewrites: Miri TB &
    // ShadowTb accept, while planted raw_new_tag mutant rejects.
    let a1_drv = w_drv(
        "a1_driver.rs",
        r#"extern crate anneal_rt;
#[inline(never)]
fn test_raw_rewrite(r: &mut u32) -> u32 {
    let alloc = 1usize;
    let root = anneal_rt::tb_alloc(alloc, 4, false);
    let f = anneal_rt::tb_begin_frame();
    let t_arg = anneal_rt::tb_fn_entry(f, alloc, root, true, true, false, 0, 4);
    let raw = r as *mut u32;
    let h_raw = anneal_rt::tb_raw_inherit(alloc, t_arg, 0, 4);
    anneal_rt::tb_access_raw(alloc, t_arg, h_raw, true, 0, 4);
    unsafe { *raw = 1; }
    {
        let child = unsafe { &mut *raw };
        let t_c = anneal_rt::tb_reborrow(alloc, t_arg, true, true, false, 0, 4);
        anneal_rt::tb_access(alloc, t_c, true, 0, 4);
        *child = 2;
    }
    anneal_rt::tb_access_raw(alloc, t_arg, h_raw, true, 0, 4);
    unsafe { *raw = 42; }
    anneal_rt::tb_exit_frame(f);
    unsafe { *raw }
}
fn main() {
    let mut val = 10u32;
    assert_eq!(test_raw_rewrite(&mut val), 42);
    anneal_rt::snapshot_bytes(|b, truncated| {
        assert!(!truncated, "trace buffer overflowed");
        print!("{}", core::str::from_utf8(b).unwrap());
    });
}
"#,
    );
    let o0_a1 = run_o0(&a1_drv);
    assert_eq!(o0_a1.exit_code, 0, "{}", o0_a1.stderr);
    assert!(o0_a1.stdout.lines().all(|l| l.contains("\"v\":\"TbTrace.v1\"")));
    let m_a1 = run_miri(&a1_drv);
    assert_eq!(m_a1.exit_code, 0, "Miri TB should accept raw inheritance: {}", m_a1.stderr);
    assert!(matches!(
        lean_env.replay_jsonl(&o0_a1.stdout, ShadowMutant::None),
        ShadowTbVerdict::Ok { .. }
    ));
    assert!(matches!(
        lean_env.replay_jsonl(&o0_a1.stdout, ShadowMutant::RawNewTag),
        ShadowTbVerdict::Ub { .. }
    ));

    // 2. Protector UB executed identically under rustc O0 (JSONL -> ShadowTb)
    // and Miri TB, plus planted drop_protector negative control.
    let a2_drv = w_drv(
        "a2_driver.rs",
        r#"extern crate anneal_rt;
#[inline(never)]
unsafe fn callee(a: &mut u32, p: *mut u32, alloc: usize, root: usize, f: usize, t_a: usize) {
    anneal_rt::tb_access(alloc, t_a, true, 0, 4);
    *a = 1;
    anneal_rt::tb_access(alloc, root, true, 0, 4);
    unsafe { *p = 2; }
    anneal_rt::tb_exit_frame(f);
}
fn main() {
    let mut x = 10u32;
    let p = core::ptr::addr_of_mut!(x);
    let root = anneal_rt::tb_alloc(1, 4, false);
    let f = anneal_rt::tb_begin_frame();
    let t_a = anneal_rt::tb_fn_entry(f, 1, root, true, true, false, 0, 4);
    unsafe { callee(&mut *p, p, 1, root, f, t_a); }
    anneal_rt::snapshot_bytes(|b, truncated| { assert!(!truncated); print!("{}", core::str::from_utf8(b).unwrap()); });
}
"#,
    );
    let o0_a2 = run_o0(&a2_drv);
    assert_eq!(o0_a2.exit_code, 0, "{}", o0_a2.stderr);
    let m_a2 = run_miri(&a2_drv);
    assert!(m_a2.compile_ok && m_a2.exit_code != 0);
    assert_eq!(classify_ub_diagnostic(&m_a2.stderr, false), UbFaultClassV2::TreeBorrowsProtector);
    let s_a2_norm = lean_env.replay_jsonl(&o0_a2.stdout, ShadowMutant::None);
    assert!(
        matches!(s_a2_norm, ShadowTbVerdict::Ub { ref reason } if reason.contains("protectedDisabled")),
        "{s_a2_norm:?}"
    );
    assert!(matches!(
        lean_env.replay_jsonl(&o0_a2.stdout, ShadowMutant::DropProtector),
        ShadowTbVerdict::Ok { .. }
    ));

    // 3. Explicit `&mut` reborrow foreign-write conflict under O0 + Miri TB.
    let a3_drv = w_drv(
        "a3_driver.rs",
        r#"extern crate anneal_rt;
trait Bump { fn bump(&mut self, alloc: usize, t_two: usize, _v: u32); }
impl Bump for u32 {
    fn bump(&mut self, alloc: usize, t_two: usize, _v: u32) {
        anneal_rt::tb_access(alloc, t_two, true, 0, 4);
        *self += 1;
    }
}
fn main() {
    let mut x = 1u32;
    let p = core::ptr::addr_of_mut!(x);
    let root = anneal_rt::tb_alloc(1, 4, false);
    let f = anneal_rt::tb_begin_frame();
    let t_two = anneal_rt::tb_reborrow(1, root, true, true, true, 0, 4);
    unsafe { &mut *p }.bump(1, t_two, { anneal_rt::tb_access(1, root, true, 0, 4); unsafe { *p = 9; } 0 });
    anneal_rt::tb_exit_frame(f);
    anneal_rt::snapshot_bytes(|b, truncated| { assert!(!truncated); print!("{}", core::str::from_utf8(b).unwrap()); });
}
"#,
    );
    let o0_a3 = run_o0(&a3_drv);
    assert_eq!(o0_a3.exit_code, 0, "{}", o0_a3.stderr);
    let m_a3 = run_miri(&a3_drv);
    assert_ne!(m_a3.exit_code, 0);
    assert!(classify_ub_diagnostic(&m_a3.stderr, true).is_borrow_aliasing());
    assert!(matches!(
        lean_env.replay_jsonl(&o0_a3.stdout, ShadowMutant::None),
        ShadowTbVerdict::Ub { .. }
    ));

    // 4. Dealloc traps, error separation, mixed freeze, and multi-root gates.
    let alloc = |id, rt| TbEvent::Alloc { alloc_id: id, size: 4, is_shared: false, root_tag: rt };
    let mut_fr = vec![FreezeRange { rel_off: 0, len: 4, is_frozen: true }];
    let reb = |nt, pt, rk, frs| TbEvent::Reborrow {
        alloc_id: 1,
        new_tag: nt,
        parent_tag: pt,
        ref_kind: rk,
        freeze_ranges: frs,
        two_phase: false,
        off: 0,
        size: 4,
    };
    let fn_e = |fid, rk, sz, frs| TbEvent::FnEntry {
        frame_id: fid,
        alloc_id: 1,
        new_tag: 2,
        parent_tag: 1,
        ref_kind: rk,
        freeze_ranges: frs,
        implicit_writes: false,
        off: 0,
        size: sz,
    };
    let acc = |aid, tag, kind| TbEvent::Access {
        alloc_id: aid,
        tag,
        raw_handle_id: None,
        kind,
        off: 0,
        size: 4,
    };
    let replay = |ev: &[TbEvent]| {
        lean_env.replay_events(ev, ShadowTbScope::FullBodyInstrumented, ShadowMutant::None)
    };

    assert!(
        matches!(replay(&[alloc(1, 1), TbEvent::BeginFrame { frame_id: 7 }, fn_e(7, RefKind::Mutable, 4, mut_fr.clone()), TbEvent::Dealloc { alloc_id: 1, tag: 1 }]), ShadowTbVerdict::Ub { ref reason } if reason.contains("protectedDisabled"))
    );
    for ev in [
        vec![
            alloc(1, 1),
            reb(2, 1, RefKind::Shared, mut_fr.clone()),
            TbEvent::Dealloc { alloc_id: 1, tag: 2 },
        ],
        vec![
            alloc(1, 1),
            reb(2, 1, RefKind::Mutable, mut_fr.clone()),
            acc(1, 2, AccessKind::Write),
            acc(1, 1, AccessKind::Write),
            TbEvent::Dealloc { alloc_id: 1, tag: 2 },
        ],
    ] {
        assert!(matches!(replay(&ev), ShadowTbVerdict::Ub { .. }));
    }
    assert!(
        matches!(replay(&[alloc(1, 1), TbEvent::Dealloc { alloc_id: 1, tag: 1 }, TbEvent::Dealloc { alloc_id: 1, tag: 1 }]), ShadowTbVerdict::Ub { ref reason } if reason.contains("deadAlloc"))
    );
    assert!(
        matches!(replay(&[alloc(1, 1), TbEvent::Dealloc { alloc_id: 1, tag: 1 }, acc(1, 1, AccessKind::Read)]), ShadowTbVerdict::Ub { ref reason } if reason.contains("deadAlloc"))
    );
    assert!(
        matches!(replay(&[acc(99, 1, AccessKind::Read)]), ShadowTbVerdict::ToolError { ref detail } if detail.contains("TRACE_ERR:missingAlloc"))
    );
    assert!(
        matches!(lean_env.replay_jsonl("{\"v\":\"TbTrace.v0\",\"op\":\"begin_frame\",\"frame_id\":1}\n", ShadowMutant::None), ShadowTbVerdict::ToolError { ref detail } if detail.contains("BAD_TRACE:bad_version"))
    );
    assert!(
        matches!(replay(&[alloc(1, 1), acc(1, 999, AccessKind::Read)]), ShadowTbVerdict::ToolError { ref detail } if detail.contains("TRACE_ERR:missingTag"))
    );
    assert!(matches!(
        lean_env.replay_jsonl("   \n", ShadowMutant::None),
        ShadowTbVerdict::ToolError { .. }
    ));

    let fr_s = |segs: &[(usize, usize, bool)]| {
        segs.iter()
            .map(|&(rel_off, len, is_frozen)| FreezeRange { rel_off, len, is_frozen })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        replay(&[alloc(1, 1), reb(2, 1, RefKind::Shared, fr_s(&[(0, 1, true), (2, 3, true)]))]),
        ShadowTbVerdict::Unsupported { reason: "unsupported_mixed_freeze_map".into() }
    );
    assert_eq!(
        replay(&[
            TbEvent::Alloc { alloc_id: 1, size: 2, is_shared: false, root_tag: 1 },
            TbEvent::BeginFrame { frame_id: 1 },
            fn_e(1, RefKind::Shared, 2, fr_s(&[(0, 1, true), (1, 1, false)]))
        ]),
        ShadowTbVerdict::Unsupported { reason: "unsupported_mixed_freeze_map".into() }
    );
    for multi_ev in [
        vec![alloc(1, 1), alloc(2, 2), acc(1, 1, AccessKind::Read)],
        vec![alloc(1, 1), alloc(2, 2), reb(3, 1, RefKind::Shared, mut_fr.clone())],
        vec![alloc(1, 1), alloc(2, 2), TbEvent::Dealloc { alloc_id: 1, tag: 1 }],
    ] {
        assert_eq!(
            replay(&multi_ev),
            ShadowTbVerdict::Unsupported { reason: "unsupported_multi_root".into() }
        );
    }
    let multi_pfx = concat!(
        "{\"v\":\"TbTrace.v1\",\"op\":\"alloc\",\"alloc_id\":1,\"size\":4,\"is_shared\":false,\"root_tag\":1}\n",
        "{\"v\":\"TbTrace.v1\",\"op\":\"alloc\",\"alloc_id\":2,\"size\":4,\"is_shared\":false,\"root_tag\":2}\n",
    );
    for tail in [
        "{\"v\":\"TbTrace.v1\",\"op\":\"access\",\"alloc_id\":1,\"tag\":1,\"access_kind\":\"read\",\"off\":0,\"size\":4}\n",
        "{\"v\":\"TbTrace.v1\",\"op\":\"dealloc\",\"alloc_id\":1,\"tag\":1}\n",
    ] {
        let raw = format!("{multi_pfx}{tail}");
        assert_eq!(
            lean_env.replay_jsonl(&raw, ShadowMutant::None),
            ShadowTbVerdict::Unsupported { reason: "unsupported_multi_root".into() }
        );
    }

    // 5. Overflow test: prove `truncated == true`, in-band `truncated`
    // marker, and post-overflow drops replayed fail-closed in Lean.
    assert_eq!(
        lean_env.replay_jsonl(
            "{\"v\":\"TbTrace.v1\",\"op\":\"alloc\",\"alloc_id\":1,\"size\":4,\"is_shared\":false,\"root_tag\":1}\n{\"v\":\"TbTrace.v1\",\"op\":\"truncated\"}\n",
            ShadowMutant::None,
        ),
        ShadowTbVerdict::Unsupported { reason: "trace_truncated".into() }
    );
    let over_drv = w_drv(
        "overflow_trace.rs",
        r#"extern crate anneal_rt;
fn main() {
    for _ in 0..750 { anneal_rt::tb_fn_entry(1, 1, 1, true, true, false, 0, 4); }
    anneal_rt::tb_exit_frame(999999);
    anneal_rt::snapshot_bytes(|b, truncated| {
        assert!(truncated, "expected truncated=true on >32KiB trace overflow");
        let s = core::str::from_utf8(b).unwrap();
        assert!(!s.contains("999999"), "appended after overflow");
        assert!(s.ends_with("{\"v\":\"TbTrace.v1\",\"op\":\"truncated\"}\n"));
    });
}
"#,
    );
    assert_eq!(run_o0(&over_drv).exit_code, 0);
}

fn build_zc_pair(
    tools: &ToolchainPaths,
    zc_dir: &Path,
    meta: &anneal_itree_real_crate::ingest::CrateMeta,
    work: &Path,
    tag: &str,
    mode: &HarnessMode,
    ub_checks: bool,
) -> (OwnedTempDir, PathBuf, PathBuf) {
    let (_tmp, staged) = stage_crate_with_mode(zc_dir, mode).expect("stage");
    let dirs = run_build_script(tools, &staged, meta, work).expect("build.rs");
    let seam = !matches!(mode, HarnessMode::ExternalPublicApi);
    let opt = if seam { "3" } else { "0" };
    let r_bin = work.join(format!("libzc_{tag}_bin.rlib"));
    let r_miri = work.join(format!("libzc_{tag}_miri.rlib"));
    let compile_one = |out: &Path, opt_level, ub_checks, for_miri| {
        compile_target_rlib(
            tools,
            &staged,
            meta,
            &dirs,
            out,
            TargetCompileOpts { opt_level, ub_checks, with_seam_cfg: seam, for_miri },
        )
        .unwrap()
        .expect("rlib");
    };
    compile_one(&r_bin, opt, ub_checks, false);
    compile_one(&r_miri, "0", false, true);
    (_tmp, r_bin, r_miri)
}

#[test]
fn zerocopy_mode1_vs_mode2_real_crate_verification() {
    let Some(zc_dir_str) = require_env("ZEROCOPY_CRATE_DIR") else {
        return;
    };
    let zc_dir = PathBuf::from(zc_dir_str);
    assert!(zc_dir.join("Cargo.toml").is_file(), "ZEROCOPY_CRATE_DIR missing Cargo.toml");

    let tools = ToolchainPaths::discover().expect("pinned rustc+miri");
    let meta = parse_cargo_toml_meta(&zc_dir.join("Cargo.toml"), &[]).expect("parse Cargo.toml");
    let work = OwnedTempDir::new("anneal-zc-tests").expect("workdir");
    let write_drv = |name: &str, body: &str| {
        let p = work.path().join(name);
        fs::write(&p, body).expect("write drv");
        p
    };
    let zc_o = |drv: &Path, ext: &[(&str, &Path)], opt: &str, ubc: bool, seed: Option<u64>| {
        run_rustc_driver(&tools, drv, work.path(), ext, opt, ubc, seed).expect("rustc")
    };
    let zc_m = |drv: &Path, ext: &[(&str, &Path)], seed: Option<u64>| {
        run_miri_driver(&tools, drv, ext, &["-Zmiri-tree-borrows"], seed).expect("miri")
    };

    // External public-API E0624 negative control and public SplitByteSlice API.
    let (_t1, r_m1, r_m1_m) = build_zc_pair(
        &tools,
        &zc_dir,
        &meta,
        work.path(),
        "m1",
        &HarnessMode::ExternalPublicApi,
        false,
    );
    let m1_priv = write_drv(
        "m1_priv.rs",
        "extern crate zerocopy;\nfn main() {\n  let b = [1u8; 4];\n  let p = zerocopy::pointer::PtrInner::from_ref(&b[..]);\n  let m = unsafe { zerocopy::util::MetadataOf::new_unchecked(2) };\n  let _ = unsafe { p.split_at_unchecked(m) };\n}\n",
    );
    let m1_fail = zc_o(&m1_priv, &[("zerocopy", &r_m1)], "0", false, None);
    assert!(!m1_fail.compile_ok && m1_fail.stderr.contains("E0624"), "{}", m1_fail.stderr);

    let m1_pub = write_drv(
        "m1_pub.rs",
        "extern crate zerocopy;\nuse zerocopy::SplitByteSlice;\nfn main() {\n  let b = [1u8, 2, 3, 4];\n  let (l, r) = unsafe { <&[u8] as SplitByteSlice>::split_at_unchecked(&b[..], 2) };\n  assert_eq!(l, &[1, 2]); assert_eq!(r, &[3, 4]);\n}\n",
    );
    assert_eq!(zc_o(&m1_pub, &[("zerocopy", &r_m1)], "0", false, None).exit_code, 0);
    assert_eq!(zc_m(&m1_pub, &[("zerocopy", &r_m1_m)], None).exit_code, 0);

    // Child-module seam on `util::copy_unchecked`.
    let seam_copy = HarnessMode::ChildModuleSeam {
        target_module_rel: "src/util/mod.rs".into(),
        seam_code: "#[inline(never)]\npub unsafe fn harness_copy_unchecked(src: &[u8], dst: &mut [u8]) {\n    unsafe { super::copy_unchecked(src, dst); }\n}\n".into(),
        reexports: vec![("src/lib.rs".into(), "crate::util::__anneal_harness as __anneal_util_harness".into())],
    };
    let (_t2, r_m2_ub, r_m2_m) =
        build_zc_pair(&tools, &zc_dir, &meta, work.path(), "m2", &seam_copy, true);
    let copy_ok = write_drv(
        "copy_p.rs",
        "extern crate zerocopy;\nfn main() {\n  let src = [1u8, 2, 3, 4];\n  let mut dst = [0u8; 4];\n  unsafe { zerocopy::__anneal_util_harness::harness_copy_unchecked(&src, &mut dst); }\n  assert_eq!(dst, [1, 2, 3, 4]);\n}\n",
    );
    assert_eq!(zc_o(&copy_ok, &[("zerocopy", &r_m2_ub)], "3", true, None).exit_code, 0);

    let copy_ub = write_drv(
        "copy_a2.rs",
        "extern crate zerocopy;\nfn main() {\n  let src = Box::new([1u8, 2, 3, 4]);\n  let mut dst = Box::new([0u8; 2]);\n  unsafe { zerocopy::__anneal_util_harness::harness_copy_unchecked(&*src, &mut *dst); }\n}\n",
    );
    let copy_res = zc_m(&copy_ub, &[("zerocopy", &r_m2_m)], None);
    assert!(copy_res.compile_ok && copy_res.exit_code != 0);
    assert!(
        matches!(classify_ub_diagnostic(&copy_res.stderr, false), UbFaultClassV2::SpatialPointerUb),
        "{}",
        copy_res.stderr
    );

    // Live rustc -Zub-checks=yes and Miri overlap/dangling traps.
    let ub_pre = write_drv(
        "ub_precond.rs",
        "fn main() {\n  let mut buf = [1u8; 8];\n  let p = buf.as_mut_ptr();\n  unsafe { core::ptr::copy_nonoverlapping(std::hint::black_box(p), p.wrapping_add(1), 4); }\n  std::hint::black_box(&buf);\n}\n",
    );
    let ubchk_pre = zc_o(&ub_pre, &[], "3", true, None);
    assert!(
        ubchk_pre.exit_code != 0
            && ubchecks_outcome_to_leg(&ubchk_pre)
                == LegOutcome::Ub(UbFaultClassV2::LibraryPreconditionUb),
        "{}",
        ubchk_pre.stderr
    );
    let m_ov = zc_m(&ub_pre, &[], None);
    assert!(
        m_ov.compile_ok
            && m_ov.exit_code != 0
            && miri_outcome_to_leg(&m_ov, false)
                == LegOutcome::Ub(UbFaultClassV2::SpatialPointerUb),
        "{}",
        m_ov.stderr
    );

    let m_dang_drv = write_drv(
        "m_dang.rs",
        "fn main() { let r: &u8 = unsafe { &*(0x100usize as *const u8) }; println!(\"{}\", *r); }\n",
    );
    let m_dang = zc_m(&m_dang_drv, &[], None);
    assert!(
        m_dang.compile_ok
            && miri_outcome_to_leg(&m_dang, false)
                == LegOutcome::Ub(UbFaultClassV2::SpatialPointerUb)
    );

    let ub_align_drv = write_drv(
        "ub_align.rs",
        "fn main() {\n  let buf = [0u8; 8];\n  let p = buf.as_ptr().wrapping_add(1).cast::<u32>();\n  let v = unsafe { *std::hint::black_box(p) };\n  std::hint::black_box(v);\n}\n",
    );
    let ubchk_align = zc_o(&ub_align_drv, &[], "3", true, None);
    assert!(
        ubchk_align.exit_code != 0
            && classify_ub_diagnostic(&ubchk_align.stderr, false)
                == UbFaultClassV2::LibraryPreconditionUb,
        "{}",
        ubchk_align.stderr
    );

    // Child-module seam on private `layout::add_scaled_metadata`.
    let seam_layout = HarnessMode::ChildModuleSeam {
        target_module_rel: "src/layout.rs".into(),
        seam_code: "#[inline(never)]\npub unsafe fn harness_add_scaled_metadata(base: usize, meta: usize, mult: usize) -> usize {\n    unsafe { super::add_scaled_metadata(base, meta, mult) }\n}\n".into(),
        reexports: vec![("src/lib.rs".into(), "crate::layout::__anneal_harness as __anneal_layout_harness".into())],
    };
    let (_t3, r_m3_o3, r_m3_m) =
        build_zc_pair(&tools, &zc_dir, &meta, work.path(), "m3", &seam_layout, false);
    let layout_drv = write_drv(
        "layout_band_p.rs",
        "extern crate zerocopy;\nfn main() {\n  let v = unsafe { zerocopy::__anneal_layout_harness::harness_add_scaled_metadata(16, 4, 8) };\n  assert_eq!(v, 48);\n}\n",
    );
    assert_eq!(zc_o(&layout_drv, &[("zerocopy", &r_m3_o3)], "3", false, None).exit_code, 0);
    assert_eq!(zc_m(&layout_drv, &[("zerocopy", &r_m3_m)], None).exit_code, 0);

    // Live `-Zrandomize-layout` + `-Zmiri-tree-borrows` probe.
    let rand_drv = write_drv(
        "rand_layout.rs",
        "#[allow(dead_code)]\nstruct Hdr { a: u8, b: u32 }\nfn main() {\n  let _ = Hdr { a: 1, b: 0x11223344 };\n  println!(\"{}:{}\", std::mem::offset_of!(Hdr, a), std::mem::offset_of!(Hdr, b));\n}\n",
    );
    let s1 = zc_o(&rand_drv, &[], "0", false, Some(1));
    let s2 = zc_o(&rand_drv, &[], "0", false, Some(2));
    let sm = zc_m(&rand_drv, &[], Some(2));
    assert!(s1.exit_code == 0 && s2.exit_code == 0 && sm.exit_code == 0 && s2.stdout == sm.stdout);
}

#[test]
fn child_command_timeout_kills_and_recovers() {
    let mut sleepy = std::process::Command::new("sleep");
    sleepy.arg("5");
    let (_c1, _o1, _e1, t1) =
        run_command_with_timeout(&mut sleepy, std::time::Duration::from_millis(50))
            .expect("timeout helper");
    assert!(t1, "expected sleepy child to hit 50ms timeout");

    // Ensure an orphaned descendant holding pipes open does not hang timeout.
    let start = std::time::Instant::now();
    let mut holder = std::process::Command::new("sh");
    holder.args(["-c", "sleep 2 & sleep 5"]);
    let (_c2, _o2, _e2, t2) =
        run_command_with_timeout(&mut holder, std::time::Duration::from_millis(50))
            .expect("descendant timeout helper");
    assert!(t2, "expected shell wrapper to hit 50ms timeout");
    assert!(start.elapsed() < std::time::Duration::from_secs(2));
}
