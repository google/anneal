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
    process::Command,
};

use anneal_differential_tests::{
    default_manifest_path, find_anneal_root,
    miri_runner::parse_miri_output,
    resolve_cache_root,
    verdict::{
        DisclosedGapKind, Expectation, ExpectedMiriOutcome, IntKind, MirValue, ObservedOutcome,
        OracleAgreementClass, OrderingKind, RustcCheckStatus, SuiteMetrics, TerminalOutcome,
        Verdict, evaluate_case, evaluate_fuzz_case_with_rustc_leg,
    },
};

fn run_cache_child(mode: &str) {
    if mode == "bad_tmpdir" {
        let cwd = env::current_dir().unwrap();
        let err = resolve_cache_root(&cwd, None).unwrap_err();
        assert!(err.contains("TMPDIR"), "{err}");
        return;
    }
    let tmp = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(tmp.path()).unwrap();
    let root = base.join("repo");
    fs::create_dir_all(&root).unwrap();
    match mode {
        "explicit" => {
            let exp = base.join("explicit-cache");
            let (p, dir) = resolve_cache_root(&root, Some(&exp)).unwrap();
            assert!(dir.is_none() && p == exp);
        }
        "diff_env" => {
            let (p, dir) = resolve_cache_root(&root, None).unwrap();
            assert!(dir.is_none());
            assert_eq!(p, PathBuf::from(env::var_os("ANNEAL_DIFF_CACHE_DIR").unwrap()));
        }
        "target_env" => {
            let (p, dir) = resolve_cache_root(&root, None).unwrap();
            assert!(dir.is_none());
            assert_eq!(
                p,
                PathBuf::from(env::var_os("CARGO_TARGET_DIR").unwrap()).join("anneal-diff-cache")
            );
        }
        "repo_target" => {
            fs::create_dir_all(root.join("target")).unwrap();
            let (p, dir) = resolve_cache_root(&root, None).unwrap();
            assert!(dir.is_none() && p == root.join("target/anneal-diff-cache"));
        }
        "tmpdir_fallback" => {
            let (p, dir) = resolve_cache_root(&root, None).unwrap();
            let td = fs::canonicalize(env::var_os("TMPDIR").unwrap()).unwrap();
            assert!(dir.is_some() && p.starts_with(&td));
        }
        other => panic!("unexpected child mode: {other}"),
    }
}

#[test]
fn paths_and_cache_root_resolution_and_symlink_edges() {
    if let Ok(mode) = env::var("ANNEAL_DIFF_CACHE_TEST_CHILD") {
        run_cache_child(&mode);
        return;
    }

    let manifest = default_manifest_path().unwrap();
    assert!(manifest.ends_with("tests/corpora/differential/profile_v1/manifest.toml"));
    assert!(manifest.is_file());

    let repo_root = find_anneal_root(&manifest).unwrap();
    assert_eq!(
        find_anneal_root(Path::new("/nonexistent/does_not_exist/manifest.toml")).unwrap(),
        repo_root
    );
    assert!(repo_root.join("Cargo.toml").is_file());
    assert!(repo_root.join("trusted/lean/lean-toolchain").is_file());

    // Nested synthetic manifests override CARGO_MANIFEST_DIR.
    let tmp = tempfile::tempdir().unwrap();
    let synth = fs::canonicalize(tmp.path()).unwrap().join("synth");
    fs::create_dir_all(synth.join("trusted/lean")).unwrap();
    fs::create_dir_all(synth.join("sub")).unwrap();
    fs::write(synth.join("Cargo.toml"), b"[workspace]\n").unwrap();
    fs::write(synth.join("trusted/lean/lean-toolchain"), b"leanprover/lean4:v4.35.0\n").unwrap();
    let sub_manifest = synth.join("sub/manifest.toml");
    fs::write(&sub_manifest, b"").unwrap();
    assert_eq!(find_anneal_root(&sub_manifest).unwrap(), synth);

    #[cfg(unix)]
    {
        let target_dir = synth.join("real_target");
        fs::create_dir_all(&target_dir).unwrap();
        let sym_cache = synth.join("sym_cache");
        std::os::unix::fs::symlink(&target_dir, &sym_cache).unwrap();
        let err = resolve_cache_root(&synth, Some(&sym_cache.join("child"))).unwrap_err();
        assert!(err.contains("--cache-root must not be or traverse a symlink"), "{err}");
    }

    let exe = env::current_exe().unwrap();
    let env_root = fs::canonicalize(tmp.path()).unwrap().join("env_dirs");
    let [diff_dir, target_dir, tmp_dir] = ["diff", "target", "tmp"].map(|s| env_root.join(s));
    for d in [&diff_dir, &target_dir, &tmp_dir] {
        fs::create_dir_all(d).unwrap();
    }
    let spawn = |mode: &str, diff: &str, target: &str, tmpdir: &str| {
        let mut cmd = Command::new(&exe);
        cmd.args(["--exact", "paths_and_cache_root_resolution_and_symlink_edges", "--nocapture"])
            .env("ANNEAL_DIFF_CACHE_TEST_CHILD", mode);
        for (k, v) in
            [("ANNEAL_DIFF_CACHE_DIR", diff), ("CARGO_TARGET_DIR", target), ("TMPDIR", tmpdir)]
        {
            cmd.env_remove(k);
            if !v.is_empty() {
                cmd.env(k, v);
            }
        }
        let out = cmd.output().unwrap();
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            out.status.success() && stdout.contains("1 passed"),
            "child {mode} failed: stdout={stdout} stderr={}",
            String::from_utf8_lossy(&out.stderr)
        );
    };

    let d_str = diff_dir.to_str().unwrap();
    let t_str = target_dir.to_str().unwrap();
    let p_str = tmp_dir.to_str().unwrap();
    spawn("explicit", d_str, t_str, p_str);
    spawn("diff_env", d_str, t_str, p_str);
    spawn("target_env", "", t_str, p_str);
    spawn("repo_target", "", "", p_str);
    spawn("tmpdir_fallback", "", "", p_str);
    spawn("bad_tmpdir", "", "", env_root.join("missing_tmp").to_str().unwrap());
}

#[test]
fn int_kind_ordering_kind_and_mir_value_roundtrip_edges() {
    let specs = [
        (IntKind::U8, 8, false, "u8", ".i8"),
        (IntKind::U16, 16, false, "u16", ".i16"),
        (IntKind::U32, 32, false, "u32", ".i32"),
        (IntKind::U64, 64, false, "u64", ".i64"),
        (IntKind::U128, 128, false, "u128", ".i128"),
        (IntKind::Usize, 64, false, "usize", ".isize"),
        (IntKind::I8, 8, true, "i8", ".i8"),
        (IntKind::I16, 16, true, "i16", ".i16"),
        (IntKind::I32, 32, true, "i32", ".i32"),
        (IntKind::I64, 64, true, "i64", ".i64"),
        (IntKind::I128, 128, true, "i128", ".i128"),
        (IntKind::Isize, 64, true, "isize", ".isize"),
    ];
    for (kind, bits, signed, name, lean_w) in specs {
        assert_eq!(
            (kind.bits(), kind.is_signed(), kind.rust_name(), kind.lean_width()),
            (bits, signed, name, lean_w)
        );
        assert_eq!(IntKind::parse_rust_name(&format!(" {name} ")).unwrap(), kind);
        assert_eq!(IntKind::from_lean_parts(&lean_w[1..], signed).unwrap(), kind);
        let (min_s, max_s) = match (signed, bits) {
            (false, 128) => ("0".to_owned(), u128::MAX.to_string()),
            (false, b) => ("0".to_owned(), ((1u128 << b) - 1).to_string()),
            (true, 128) => (i128::MIN.to_string(), i128::MAX.to_string()),
            (true, b) => ((-(1i128 << (b - 1))).to_string(), ((1i128 << (b - 1)) - 1).to_string()),
        };
        let min_bits = kind.parse_decimal_bits(&min_s).unwrap();
        let max_bits = kind.parse_decimal_bits(&max_s).unwrap();
        assert_eq!(kind.format_decimal(min_bits), min_s);
        assert_eq!(kind.format_decimal(max_bits), max_s);
        assert!(kind.parse_decimal_bits("not_a_number").is_err());
        if signed {
            assert_eq!(kind.format_rust_literal(min_bits), format!("{name}::MIN"));
            assert_eq!(kind.format_rust_literal(max_bits), format!("({max_s}{name})"));
            if bits < 128 {
                let over = (1i128 << (bits - 1)).to_string();
                assert!(kind.parse_decimal_bits(&over).is_err());
            }
        } else {
            assert_eq!(kind.format_rust_literal(max_bits), format!("{max_s}{name}"));
            assert!(kind.parse_decimal_bits("-1").is_err());
            if bits < 128 {
                assert!(kind.parse_decimal_bits(&(1u128 << bits).to_string()).is_err());
            }
        }
    }
    assert_eq!(IntKind::U8.mask(), 0xff);
    assert_eq!(IntKind::U128.mask(), u128::MAX);
    assert_eq!(IntKind::U8.to_lean_scalar(0x105), "\u{27e8}.i8, false, BitVec.ofNat 128 5\u{27e9}");
    assert_eq!(IntKind::I8.to_mir_eval_arg(0x1ff), "i8:-1");
    assert!(IntKind::parse_rust_name("f64").unwrap_err().contains("unknown integer kind"));
    assert!(IntKind::from_lean_parts("u8", false).unwrap_err().contains("invalid Lean scalar"));
    assert!(IntKind::I8.parse_decimal_bits("-129").unwrap_err().contains("out of range"));

    for (kind, s, lv, re) in [
        (OrderingKind::Less, "less", ".ordering .less", "core::cmp::Ordering::Less"),
        (OrderingKind::Equal, "equal", ".ordering .equal", "core::cmp::Ordering::Equal"),
        (OrderingKind::Greater, "greater", ".ordering .greater", "core::cmp::Ordering::Greater"),
    ] {
        assert_eq!(OrderingKind::parse(&format!(" {} ", s.to_ascii_uppercase())).unwrap(), kind);
        assert_eq!((kind.as_str(), kind.to_lean_val(), kind.to_rust_expr()), (s, lv, re));
    }
    assert!(OrderingKind::parse("none").unwrap_err().contains("invalid Ordering"));

    // All 7 MirValue variants round-trip through JSON and Display.
    for (val, disp) in [
        (MirValue::Int { int_kind: IntKind::U128, bits: u128::MAX }, format!("u128:{}", u128::MAX)),
        (MirValue::Bool { value: true }, "bool:true".to_owned()),
        (MirValue::Char { scalar: 0x1F980 }, "char:U+1F980".to_owned()),
        (MirValue::Ordering { value: OrderingKind::Equal }, "ordering:equal".to_owned()),
        (MirValue::Unit, "unit:()".to_owned()),
        (
            MirValue::OverflowPair { int_kind: IntKind::I8, bits: 0x80, overflow: true },
            "(i8::MIN, true)".to_owned(),
        ),
        (
            MirValue::Enum { enum_type: "E".into(), variant: "V".into(), variant_index: 2 },
            "E::V#v2".into(),
        ),
    ] {
        assert_eq!(val.to_string(), disp);
        let json = serde_json::to_string(&val).unwrap();
        assert_eq!(serde_json::from_str::<MirValue>(&json).unwrap(), val);
    }
    let bad_u128 = "{\"kind\":\"int\",\"int_kind\":\"u128\",\"bits\":\"xyz\"}";
    assert!(serde_json::from_str::<MirValue>(bad_u128).is_err());
}

#[test]
fn verdict_evaluation_red_flags_and_fuzz_authority_edges() {
    let ret = ObservedOutcome::Returned { value: MirValue::Unit };
    let ub = ObservedOutcome::UndefinedBehavior { detail: "dangling ptr".to_owned() };
    let abort = ObservedOutcome::AbnormalAbort { detail: "abort".to_owned() };
    let panic_out = ObservedOutcome::Panic { detail: "boom".to_owned() };
    let unwound = ObservedOutcome::Unwound { detail: "unwound".to_owned() };
    let unsup = ObservedOutcome::Unsupported { detail: "step unsup".to_owned() };
    let init_unsup = ObservedOutcome::InitUnsupported { detail: "init unsup".to_owned() };
    let oof = ObservedOutcome::OutOfFuel { detail: "fuel".to_owned() };
    let tool_err = ObservedOutcome::ToolError { detail: "broken".to_owned() };

    let pins = [
        (ExpectedMiriOutcome::Returned, &ret),
        (ExpectedMiriOutcome::Ub, &ub),
        (ExpectedMiriOutcome::AbnormalAbort, &abort),
        (ExpectedMiriOutcome::Panic, &panic_out),
        (ExpectedMiriOutcome::Unsupported, &unsup),
    ];
    for (i, (pin, _)) in pins.iter().enumerate() {
        for (j, (_, out)) in pins.iter().enumerate() {
            assert_eq!(pin.matches_outcome(out), i == j);
        }
        assert!(!pin.matches_outcome(&tool_err));
    }

    // Primary failures beat Leg 3; InitUnsupported fails closed.
    let v_unsound = evaluate_case(Expectation::Ub, None, None, None, &ub, &ret, Some(&tool_err));
    assert_eq!(v_unsound.label(), "UnsoundMissedFault");
    assert!(!v_unsound.is_ok());

    let v_init =
        evaluate_case(Expectation::UnsupportedControl, None, None, None, &ret, &init_unsup, None);
    assert_eq!(v_init.label(), "LegDivergence");

    let v_ok_unsup = evaluate_case(
        Expectation::UnsupportedControl,
        None,
        None,
        Some(ExpectedMiriOutcome::Returned),
        &ret,
        &unsup,
        Some(&unsup),
    );
    assert!(v_ok_unsup.is_ok() && v_ok_unsup.label() == "SoundConservativeAbstraction");

    let v_leg3_div =
        evaluate_case(Expectation::Ub, None, Some("dangling"), None, &ub, &ub, Some(&ret));
    assert_eq!(v_leg3_div.label(), "LegDivergence");
    let v_ub_ok = evaluate_case(Expectation::Ub, None, Some("dangling"), None, &ub, &ub, Some(&ub));
    assert_eq!(v_ub_ok.label(), "AgreeUndefinedBehavior");

    // SuiteMetrics red flags enforce every anti-vacuity and failure invariant.
    let base = SuiteMetrics::from_outcomes([
        (&v_ok_unsup, false),
        (&Verdict::AgreeValue { value: MirValue::Unit }, true),
        (&v_ub_ok, true),
    ]);
    assert_eq!(base.check_red_flags().unwrap(), 7);
    let bad_checks: [(&str, fn(&mut SuiteMetrics)); 10] = [
        ("compared_count == 0", |s| s.compared_count = 0),
        ("pass_agreed_count == 0", |s| s.pass_agreed_count = 0),
        ("ub_agreed_count == 0", |s| s.ub_agreed_count = 0),
        ("conservative_unsupported_count == 0", |s| s.conservative_unsupported_count = 0),
        ("kernel_checked_pass_count == 0", |s| s.kernel_checked_pass_count = 0),
        ("kernel_checked_ub_count == 0", |s| s.kernel_checked_ub_count = 0),
        ("failing verdicts present", |s| s.unsound_missed_fault_count = 1),
        ("failing verdicts present", |s| s.value_mismatch_count = 1),
        ("failing verdicts present", |s| s.unexpected_conservative_count = 1),
        ("failing verdicts present", |s| s.leg_divergence_count = 1),
    ];
    for (needle, mutate) in bad_checks {
        let mut s = base.clone();
        mutate(&mut s);
        assert!(s.check_red_flags().unwrap_err().contains(needle), "missing {needle}");
    }

    for (src, exp) in [
        (&panic_out, TerminalOutcome::Unwound { detail: "boom".into() }),
        (&unwound, TerminalOutcome::Unwound { detail: "unwound".into() }),
        (&abort, TerminalOutcome::Aborted { detail: "abort".into() }),
        (&oof, TerminalOutcome::OutOfFuel { detail: "fuel".into() }),
    ] {
        assert_eq!(src.to_terminal_outcome().unwrap(), exp);
    }
    assert!(tool_err.to_terminal_outcome().unwrap_err().contains("broken"));

    let f_ub = evaluate_fuzz_case_with_rustc_leg(&ub, &ub, None, None, None, true);
    assert_eq!(f_ub.agreement, OracleAgreementClass::BiFaultEquivAgreement);
    assert_eq!(f_ub.rustc_status, RustcCheckStatus::IgnoredDueToMiriUb);
    assert!(!f_ub.is_shrinkable_failure());

    let f_cap =
        evaluate_fuzz_case_with_rustc_leg(&ret, &ret, Some(&ret), None, Some("unbridged"), true);
    assert_eq!(f_cap.agreement, OracleAgreementClass::ConservativeOverApproxForwardSimOnly);
    assert_eq!(f_cap.disclosed_gap, Some(DisclosedGapKind::UnbridgedSemantics));
    assert!(!f_cap.is_shrinkable_failure());

    let f_spurious =
        evaluate_fuzz_case_with_rustc_leg(&ret, &ub, Some(&ret), Some(&tool_err), None, true);
    assert_eq!(f_spurious.agreement, OracleAgreementClass::ConservativeOverApproxForwardSimOnly);
    assert!(f_spurious.is_spurious_lean_ub && f_spurious.is_shrinkable_failure());

    let f_rustc_div =
        evaluate_fuzz_case_with_rustc_leg(&ret, &ret, Some(&panic_out), None, None, true);
    assert_eq!(f_rustc_div.agreement, OracleAgreementClass::AuthorityDisagreement);
    assert!(matches!(f_rustc_div.rustc_status, RustcCheckStatus::Disagreement { .. }));
}

#[test]
fn parse_miri_output_plain_text_and_token_error_edges() {
    for (stdout, tag, needle) in [
        ("no marker\n", "err", "without"),
        ("ANNEAL_MIRI_RET=UNIT\nANNEAL_MIRI_RET=UNIT\n", "err", "duplicate"),
        ("ANNEAL_MIRI_RET=PANICKED\n", "panic", "caught by harness"),
        ("ANNEAL_MIRI_RET=BAD\n", "err", "parse Miri return"),
    ] {
        match (tag, parse_miri_output(Some(0), stdout, "")) {
            ("err", ObservedOutcome::ToolError { detail })
            | ("panic", ObservedOutcome::Panic { detail }) => assert!(detail.contains(needle)),
            (_, other) => panic!("unexpected {tag} outcome: {other:?}"),
        }
    }
    assert_eq!(
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=UNEXPECTED_RETURN\n", ""),
        ObservedOutcome::Returned { value: MirValue::Unit }
    );
    assert_eq!(
        parse_miri_output(Some(0), "ANNEAL_MIRI_RET=INT:i16:-42\n", ""),
        ObservedOutcome::Returned { value: MirValue::Int { int_kind: IntKind::I16, bits: 65494 } }
    );

    for (code, stderr, tag, eq_or_prefix) in [
        (Some(101), "error: internal compiler error: x\n", "err", "Miri compiler ICE (Some(101))"),
        (Some(101), "thread 'rustc' panicked at x:1\n", "err", "Miri compiler ICE (Some(101))"),
        (Some(1), "  error: Undefined Behavior: oob  \n", "ub", "error: Undefined Behavior: oob"),
        (Some(1), "error: abnormal termination: x\n", "abort", "error: abnormal termination: x"),
        (Some(1), "error: unsupported operation: x\n", "unsup", "error: unsupported operation: x"),
        (Some(101), "  thread 'main' panicked at x:1\n", "panic", "thread 'main' panicked at x:1"),
        (None, "killed\n", "err", "Miri exited None: killed"),
    ] {
        match (tag, parse_miri_output(code, "", stderr)) {
            ("err", ObservedOutcome::ToolError { detail }) => {
                assert!(detail.starts_with(eq_or_prefix), "{detail}");
            }
            ("ub", ObservedOutcome::UndefinedBehavior { detail })
            | ("abort", ObservedOutcome::AbnormalAbort { detail })
            | ("unsup", ObservedOutcome::Unsupported { detail })
            | ("panic", ObservedOutcome::Panic { detail }) => assert_eq!(detail, eq_or_prefix),
            (_, other) => panic!("unexpected {tag} outcome: {other:?}"),
        }
    }
}
