// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Edge tests for `cargo_anneal::output`: format/color/progress selection,
//! `OutputSession` writers and `BrokenPipe` handling, `classify_success_badge`,
//! `CensusCoverage`, and human verdict/failure card renderers.

#![forbid(unsafe_code)]

use std::io::{self, Write};

use cargo_anneal::output::{
    AssuranceBadge, CardRenderOptions, CensusCoverage, ColorChoice, EnvSnapshot, FailureCardInput,
    FastCheckCardInput, OutputSession, ProgressMode, ResolvedVerifyFormat, SanitizedInline,
    StreamStyle, VerifyFormat, VerifyPhase, classify_success_badge, finish_with_writers,
    render_failure_card, render_fast_check_card, render_success_card, resolve_stream_style,
};
use serde_json::{Value, json};

struct FailingWriter {
    kind: io::ErrorKind,
}

impl Write for FailingWriter {
    fn write(&mut self, _buf: &[u8]) -> io::Result<usize> {
        Err(io::Error::new(self.kind, "synthetic write error"))
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

fn plain_style(is_tty: bool, width: usize) -> StreamStyle {
    StreamStyle { is_tty, ansi_color: false, width }
}

fn mem_session(
    width: usize,
    quiet: bool,
    verbose: bool,
    mode: ProgressMode,
    redact: bool,
) -> OutputSession<Vec<u8>, Vec<u8>> {
    let st = plain_style(mode == ProgressMode::TransientTty, width);
    OutputSession::with_writers(Vec::new(), Vec::new(), st, st, quiet, verbose, mode, redact)
}

fn valid_ok_receipt() -> Value {
    json!({
        "schema_version": 3,
        "status": "crate_verified",
        "elaboration_sandbox": "linux_bwrap",
        "scope": { "kind": "crate" },
        "taint_reasons": [],
        "sorry_declarations": [],
        "spec_warnings": [],
        "assumptions": ["faithful pinned compiler capture"],
        "selected": [{ "path": "demo::z_fn" }, { "path": "demo::a_fn" }],
        "census": [
            { "has_body": true, "required": true, "selected": true, "path": "demo::z_fn" },
            { "has_body": true, "required": true, "selected": true, "path": "demo::a_fn" }
        ],
        "audit": {
            "replay": true,
            "exactType": true,
            "sorryDeclarations": [],
            "axioms": ["Classical.choice", "Quot.sound", "propext"],
            "specification": "Spec.specs",
            "theorem": "Proof.verify",
            "canonicalRoot": "Trusted.MirSemantics.CrateTheorem",
            "replayedDeclarations": 42
        },
        "configuration": {
            "crate_name": "demo",
            "edition": "2024",
            "target": "x86_64-unknown-linux-gnu"
        },
        "specification_manifest_sha256": "0123456789abcdef0123456789abcdef"
    })
}

#[test]
fn format_color_precedence_width_clamp_and_progress_selection() {
    assert_eq!(VerifyFormat::Human.resolve(false), ResolvedVerifyFormat::Human);
    assert_eq!(VerifyFormat::Json.resolve(true), ResolvedVerifyFormat::Json);
    assert_eq!(VerifyFormat::Auto.resolve(true), ResolvedVerifyFormat::Human);
    assert_eq!(VerifyFormat::Auto.resolve(false), ResolvedVerifyFormat::Json);

    let empty = EnvSnapshot::default();
    let force_env = EnvSnapshot {
        cargo_term_color: Some("auto".into()),
        no_color: Some(String::new()),
        clicolor_force: Some("1".into()),
        ..empty.clone()
    };
    assert!(resolve_stream_style(ColorChoice::Auto, false, None, &force_env).ansi_color);

    let no_color_env = EnvSnapshot { no_color: Some("1".into()), ..force_env.clone() };
    assert!(!resolve_stream_style(ColorChoice::Auto, true, Some(100), &no_color_env).ansi_color);
    assert!(resolve_stream_style(ColorChoice::Always, false, None, &no_color_env).ansi_color);

    let cargo_always = EnvSnapshot { cargo_term_color: Some("AlWaYs".into()), ..no_color_env };
    assert!(resolve_stream_style(ColorChoice::Auto, false, None, &cargo_always).ansi_color);
    assert!(!resolve_stream_style(ColorChoice::Never, true, Some(120), &cargo_always).ansi_color);

    let dumb_force =
        EnvSnapshot { term: Some("dumb".into()), force_color: Some("1".into()), ..empty.clone() };
    assert!(!resolve_stream_style(ColorChoice::Auto, true, Some(100), &dumb_force).ansi_color);
    let zero_force = EnvSnapshot { force_color: Some("0".into()), ..empty.clone() };
    assert!(!resolve_stream_style(ColorChoice::Auto, false, None, &zero_force).ansi_color);

    // Width clamping: 40..=500, with test_term_width overriding piped 80.
    let col_env = EnvSnapshot { columns: Some("132".into()), ..empty.clone() };
    assert_eq!(resolve_stream_style(ColorChoice::Auto, true, Some(39), &col_env).width, 132);
    assert_eq!(resolve_stream_style(ColorChoice::Auto, true, Some(501), &col_env).width, 132);
    assert_eq!(resolve_stream_style(ColorChoice::Auto, true, Some(40), &col_env).width, 40);
    assert_eq!(resolve_stream_style(ColorChoice::Auto, false, Some(120), &col_env).width, 80);
    let pinned = EnvSnapshot { test_term_width: Some(420), ..col_env };
    assert_eq!(resolve_stream_style(ColorChoice::Auto, false, None, &pinned).width, 420);

    let tty_style = plain_style(true, 100);
    let pipe_style = plain_style(false, 80);
    let ci_env = EnvSnapshot { ci: true, ..empty.clone() };
    assert_eq!(
        ProgressMode::select(ResolvedVerifyFormat::Json, false, true, tty_style, &ci_env),
        ProgressMode::Silent
    );
    assert_eq!(
        ProgressMode::select(ResolvedVerifyFormat::Human, true, true, tty_style, &ci_env),
        ProgressMode::Silent
    );
    assert_eq!(
        ProgressMode::select(ResolvedVerifyFormat::Human, false, false, pipe_style, &ci_env),
        ProgressMode::LineLog
    );
    assert_eq!(
        ProgressMode::select(ResolvedVerifyFormat::Human, false, true, pipe_style, &empty),
        ProgressMode::LineLog
    );
    assert_eq!(
        ProgressMode::select(ResolvedVerifyFormat::Human, false, false, tty_style, &empty),
        ProgressMode::TransientTty
    );
    assert_eq!(
        ProgressMode::select(ResolvedVerifyFormat::Human, false, false, tty_style, &dumb_force),
        ProgressMode::Silent
    );
    assert_eq!(
        ProgressMode::select(ResolvedVerifyFormat::Human, false, false, pipe_style, &empty),
        ProgressMode::Silent
    );
}

#[test]
fn output_session_tty_linelog_quiet_and_finish_exit_codes() {
    // TransientTty clips to width - 1 and clears with `\r\x1b[2K` on finish.
    let mut tty_sess = mem_session(40, false, false, ProgressMode::TransientTty, true);
    tty_sess.report_phase(VerifyPhase::Elaborate { done: 1, total: 10, cached: 0 });
    let err_during = String::from_utf8(tty_sess.stderr.clone()).unwrap();
    assert!(err_during.starts_with("\r\x1b[2K"));
    assert_eq!(err_during.trim_start_matches("\r\x1b[2K").chars().count(), 39);
    tty_sess.finish_phases(true);
    assert!(String::from_utf8(tty_sess.stderr).unwrap().ends_with("\r\x1b[2K"));

    // LineLog: intra-phase merge, backward transition drop, redact_timing.
    let mut log_sess = mem_session(80, false, true, ProgressMode::LineLog, true);
    log_sess.report_phase(VerifyPhase::Elaborate { done: 1, total: 2, cached: 0 });
    log_sess.report_phase(VerifyPhase::Elaborate { done: 2, total: 2, cached: 1 });
    log_sess.report_phase(VerifyPhase::Audit);
    log_sess.report_phase(VerifyPhase::Elaborate { done: 1, total: 1, cached: 0 });
    log_sess.finish_phases(true);
    let log_err = String::from_utf8(log_sess.stderr).unwrap();
    assert!(!log_err.contains("[6/6]"), "backward step drops failed Audit ok: {log_err}");
    assert!(!log_err.contains("(1/2"), "intra-phase updates coalesce: {log_err}");
    assert!(log_err.contains("(2/2, 1 cached) ... ok\n"), "{log_err}");
    assert!(log_err.contains("(1/1, 0 cached) ... ok\n"), "{log_err}");
    assert!(!log_err.contains(" ms)"), "redact_timing hides ms: {log_err}");

    let mut timed = mem_session(80, true, false, ProgressMode::LineLog, false);
    timed.report_phase(VerifyPhase::Stage);
    timed.finish_phases(true);
    timed.write_spec_warning(
        &SanitizedInline::new("W_CODE"),
        &SanitizedInline::new("Spec.f"),
        None,
        &SanitizedInline::new("suppressed"),
    );
    timed.write_taint_banner("TAINTED_BANNER");
    let timed_err = String::from_utf8(timed.stderr).unwrap();
    assert!(timed_err.contains("ms)\n"), "{timed_err}");
    assert!(!timed_err.contains("W_CODE"), "quiet suppresses spec warning");
    assert!(timed_err.contains("TAINTED_BANNER\n"), "quiet keeps taint banner");

    // BrokenPipe preserves non-zero exit codes; other errors return exit 2.
    let fail_sess = |kind| {
        OutputSession::with_writers(
            FailingWriter { kind },
            Vec::new(),
            plain_style(false, 80),
            plain_style(false, 80),
            false,
            false,
            ProgressMode::Silent,
            true,
        )
    };
    for code in [1u8, 2u8, 3u8] {
        let mut bp = fail_sess(io::ErrorKind::BrokenPipe);
        assert_eq!(finish_with_writers(&mut bp, b"ok", code), std::process::ExitCode::from(code));
        assert!(bp.stderr.is_empty());
    }
    let mut eperm = fail_sess(io::ErrorKind::PermissionDenied);
    assert_eq!(finish_with_writers(&mut eperm, b"ok", 0), std::process::ExitCode::from(2));
    assert!(String::from_utf8(eperm.stderr).unwrap().contains("stdout write failed:"));
}

#[test]
fn classify_success_badge_fail_closed_matrix_and_census() {
    let base = valid_ok_receipt();
    assert_eq!(classify_success_badge(&base), AssuranceBadge::Ok);

    let cov = CensusCoverage::from_receipt(&json!({
        "selected": [{ "path": "z::b" }, { "path": "a::c" }],
        "census": [
            { "has_body": true, "required": true, "selected": true },
            { "has_body": true, "required": true, "selected": false },
            { "has_body": false, "required": true, "selected": false },
            { "has_body": true, "required": false, "selected": false }
        ]
    }));
    assert_eq!(cov.verified_bodies, 2);
    assert_eq!(cov.selected_required_bodies, 1);
    assert_eq!(cov.required_bodies, 2);
    assert_eq!(cov.unverified_required_bodies, 1);
    assert_eq!(cov.unverified_required_owners, 1);
    assert_eq!(cov.unverified_required_total, 2);
    assert_eq!(cov.selected_paths[0].as_str(), "a::c");

    let mutate = |f: fn(&mut Value)| -> Value {
        let mut v = base.clone();
        f(&mut v);
        v
    };
    let tainted_cases = [
        Value::Null,
        mutate(|v| v["schema_version"] = json!(2)),
        mutate(|v| v["elaboration_sandbox"] = json!("none")),
        mutate(|v| v["sorry_declarations"] = json!(["Spec.hole"])),
        mutate(|v| v["audit"]["replay"] = json!(false)),
        mutate(|v| v["audit"]["exactType"] = json!(false)),
        mutate(|v| v["audit"]["axioms"] = json!(["Lean.ofReduceBool"])),
        mutate(|v| {
            v["scope"]["excluded_traits"] = json!(["core::fmt::Display", "core::fmt::Debug"]);
        }),
        mutate(|v| v["scope"]["excluded_traits"] = json!(["core::clone::Clone"])),
        mutate(|v| {
            v["scope"]["excluded_traits"] = json!(["core::fmt::Debug"]);
            v["excluded_items"] = json!([]);
            v["census"].as_array_mut().unwrap().push(json!({
                "has_body": true, "required": true, "selected": false,
                "path": "demo::dbg", "excluded_by": "core::fmt::Debug"
            }));
        }),
        mutate(|v| {
            v["scope"] =
                json!({ "kind": "selected_unit", "excluded_traits": ["core::fmt::Debug"] });
            v["status"] = json!("selected_unit_verified");
            v["excluded_items"] = json!([]);
        }),
        mutate(|v| {
            v.as_object_mut().unwrap().remove("spec_warnings");
        }),
    ];
    for (idx, receipt) in tainted_cases.iter().enumerate() {
        assert_eq!(classify_success_badge(receipt), AssuranceBadge::Tainted, "case {idx}");
    }

    let excluded_ok = mutate(|v| {
        let excl = json!({
            "has_body": true, "required": true, "selected": false,
            "path": "demo::dbg", "excluded_by": "core::fmt::Debug"
        });
        v["scope"]["excluded_traits"] = json!(["core::fmt::Debug"]);
        v["census"].as_array_mut().unwrap().push(excl.clone());
        v["excluded_items"] = json!([excl]);
    });
    assert_eq!(classify_success_badge(&excluded_ok), AssuranceBadge::Scoped);

    let unit_ok = mutate(|v| {
        v["status"] = json!("selected_unit_verified");
        v["scope"]["kind"] = json!("selected_unit");
    });
    assert_eq!(classify_success_badge(&unit_ok), AssuranceBadge::Scoped);

    let warn_ok = mutate(|v| {
        v["spec_warnings"] = json!([{ "code": "W_TRIV", "declaration": "f", "message": "taut" }]);
    });
    assert_eq!(classify_success_badge(&warn_ok), AssuranceBadge::Warn);
}

#[test]
fn render_fast_check_success_and_failure_cards_edges() {
    let quiet_opts = CardRenderOptions {
        ansi_color: false,
        quiet: true,
        verbose: false,
        receipt_out_path: None,
    };
    let full_opts = CardRenderOptions {
        ansi_color: false,
        quiet: false,
        verbose: false,
        receipt_out_path: Some("out/receipt.json"),
    };

    let fc_in = FastCheckCardInput {
        taint_reasons: &["fast_check_dev_mode"],
        crate_name: "demo",
        edition: "2024",
        target: "x86_64-unknown-linux-gnu",
        elaboration_sandbox: "linux_bwrap",
        module_count: 3,
        capture_ms: 12,
        proof_ms: 34,
        total_ms: 46,
    };
    let fc_quiet = render_fast_check_card(&fc_in, quiet_opts);
    assert!(fc_quiet.contains("[UNVERIFIED_DEV_ONLY]"));
    assert!(fc_quiet.contains("! TAINT    : fast_check_dev_mode (--fast-check)"));
    assert!(!fc_quiet.contains("Subject    :"));
    let fc_full = render_fast_check_card(&fc_in, full_opts);
    assert!(fc_full.contains("3 target module(s)") && fc_full.contains("exited 3"));

    // Non-baseline assumption surfaces as `! CAVEAT` even under `--quiet`.
    let mut caveat_rc = valid_ok_receipt();
    caveat_rc["assumptions"] =
        json!(["faithful pinned compiler capture", "experimental Profile v2 entry validity"]);
    let sc_quiet = render_success_card(&caveat_rc, quiet_opts);
    assert!(sc_quiet.contains("[OK] CRATE VERIFIED (2/2 required crate bodies)"));
    assert!(sc_quiet.contains("! CAVEAT   : experimental Profile v2 entry validity"));
    assert!(!sc_quiet.contains("Subject    :"));
    let sc_full = render_success_card(&caveat_rc, full_opts);
    assert!(sc_full.contains("Receipt    : out/receipt.json"));

    let cap_detail = json!({
        "unsupported": [
            { "path": "demo::a", "reason": "inline asm" },
            { "path": "demo::b", "reason": "union" },
            { "path": "demo::c", "reason": "simd" },
            { "path": "demo::d", "reason": "async" },
            { "path": "demo::e", "reason": "float" },
            { "path": "demo::f", "reason": "closure" }
        ]
    })
    .to_string();
    let fail_in = FailureCardInput {
        taint_reasons: &["unsandboxed_elaboration"],
        elaboration_sandbox: Some("none"),
        status: "unsupported_mir",
        phase: "capture",
        detail: &cap_detail,
        hint: Some("split crate"),
        artifacts: Some("target/anneal"),
        exit_code: 1,
    };
    let fail_quiet = render_failure_card(&fail_in, quiet_opts);
    assert!(fail_quiet.contains("[FAIL] VERIFICATION FAILED"));
    assert!(fail_quiet.contains("! TAINT    : unsandboxed_elaboration"));
    assert!(!fail_quiet.contains("Unsupported:"));
    let fail_full = render_failure_card(&fail_in, full_opts);
    assert!(fail_full.contains("6 required item(s) outside supported MIR profile:"));
    assert!(fail_full.contains("... (+1 more; pass --verbose to show all)"));
    assert!(fail_full.contains("Hint       : split crate"));
}
