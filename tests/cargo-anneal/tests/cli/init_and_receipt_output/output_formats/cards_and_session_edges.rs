// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::io;

use cargo_anneal::output::*;
use serde_json::json;

fn opts(ansi: bool, quiet: bool, verbose: bool, rec: Option<&str>) -> CardRenderOptions<'_> {
    CardRenderOptions { ansi_color: ansi, quiet, verbose, receipt_out_path: rec }
}

fn lean_diag(file: &str, line: Option<u64>, col: Option<u64>, sev: &str, data: &str) -> String {
    json!({"fileName": file, "pos": {"line": line, "column": col}, "severity": sev, "data": data})
        .to_string()
}

fn many(n: usize, prefix: &str) -> Vec<String> {
    (0..n).map(|i| format!("{prefix}_{i}")).collect()
}

fn assert_contains_all(haystack: &str, needles: &[&str]) {
    for needle in needles {
        assert!(haystack.contains(needle), "missing {needle:?} in:\n{haystack}");
    }
}

fn assert_absent_all(haystack: &str, needles: &[&str]) {
    for needle in needles {
        assert!(!haystack.contains(needle), "unexpected {needle:?} in:\n{haystack}");
    }
}

fn session_with_mode<W: io::Write>(
    out: W,
    style: StreamStyle,
    [quiet, verbose, redact]: [bool; 3],
    mode: ProgressMode,
) -> OutputSession<W, Vec<u8>> {
    OutputSession::with_writers(out, vec![], style, style, quiet, verbose, mode, redact)
}

#[test]
fn fast_check_card_renders_taints_containment_and_quiet_mode() {
    let taints = ["fast_check_dev_mode", "unpinned_lean", "unsandboxed_elaboration", "custom"];
    let mut input = FastCheckCardInput {
        taint_reasons: &taints,
        crate_name: "demo\x1b[31m_crate",
        edition: "2024",
        target: "x86_64-unknown-linux-gnu",
        elaboration_sandbox: "none",
        module_count: 4,
        capture_ms: 12,
        proof_ms: 34,
        total_ms: 46,
    };

    let colored = render_fast_check_card(&input, opts(true, false, false, None));
    assert_contains_all(
        &colored,
        &[
            "\x1b[1;33m[UNVERIFIED_DEV_ONLY]\x1b[0m",
            "\x1b[1;33mNONE (UNSANDBOXED",
            "fast_check_dev_mode (--fast-check) -- [6/6] kernel replay",
            "unpinned_lean (--allow-unpinned-lean)\n",
            "unsandboxed_elaboration (--allow-unsandboxed-elaboration)\n",
            "custom (--allow-*)\n",
            "demo\\u{001B}[31m_crate",
            "Elaborated : 4 target module(s) (kernel replay skipped)",
            "Timing     : 12 ms capture, 34 ms preflight+elab, 46 ms total",
            "Notice     : UNVERIFIED_DEV_ONLY -- exited 3",
        ],
    );
    assert_absent_all(&colored, &["\x1b[31m"]);

    let quiet = render_fast_check_card(&input, opts(false, true, false, None));
    assert_contains_all(&quiet, &["[UNVERIFIED_DEV_ONLY]", "! TAINT    :"]);
    assert_absent_all(&quiet, &["Subject", "Elaborated", "Containment", "Timing", "Notice"]);

    for (sandbox, needle) in [
        ("linux_bwrap", "ExecSeal Tier 1"),
        ("linux_landlock_seccomp", "ExecSeal Tier 2"),
        ("custom\x1b[31m-box\nline", "custom\\u{001B}[31m-box\\nline"),
    ] {
        input.elaboration_sandbox = sandbox;
        let plain = render_fast_check_card(&input, opts(false, false, false, None));
        assert!(!plain.contains('\x1b'), "ansi_color=false must emit no ESC: {plain}");
        assert!(plain.contains(needle), "missing {needle:?} in:\n{plain}");
    }
}

#[test]
fn failure_card_renders_capture_lean_json_mixed_gutter_and_quiet() {
    let unsupported: Vec<_> = std::iter::once(json!({}))
        .chain((1..7).map(|i| json!({"path": format!("p\x1b[31m{i}"), "reason": format!("r{i}")})))
        .collect();
    let diags: Vec<_> =
        (0..7).map(|i| json!(format!("msg{i}"))).chain(std::iter::once(json!(42))).collect();
    let cap_detail = json!({"unsupported": unsupported, "diagnostics": diags}).to_string();
    let mut cap_in = FailureCardInput {
        taint_reasons: &["unsandboxed_elaboration"],
        elaboration_sandbox: Some("linux_bwrap"),
        status: "unsupported",
        phase: "capture",
        detail: &cap_detail,
        hint: Some("see hint"),
        artifacts: Some("art-dir"),
        exit_code: 1,
    };
    let cap_def = render_failure_card(&cap_in, opts(false, false, false, Some("rec.json")));
    assert_contains_all(&cap_def, &["7 required item(s)", "8 capture message(s)"]);
    assert_contains_all(&cap_def, &["`<item>`: unsupported", "Hint       : see hint"]);
    assert_contains_all(&cap_def, &["... (+2 more; pass --verbose to show all)"]);
    assert_contains_all(&cap_def, &["... (+3 more; pass --verbose to show all)"]);
    assert_contains_all(&cap_def, &["Receipt    : rec.json"]);
    assert_absent_all(&cap_def, &["p\\u{001B}[31m5", "msg5", "\x1b"]);

    let cap_verb = render_failure_card(&cap_in, opts(false, false, true, None));
    assert_contains_all(&cap_verb, &["p\\u{001B}[31m5", "msg5"]);
    assert_absent_all(&cap_verb, &["(+2 more", "(+3 more"]);
    let quiet_fail = render_failure_card(&cap_in, opts(false, true, false, Some("r.json")));
    assert!(
        quiet_fail.contains("! TAINT    :") && !quiet_fail.contains("Artifacts"),
        "{quiet_fail}"
    );

    // Mixed Lean JSON diagnostics: prefix strip, pos variants, sorting, text.
    let warn_only = [
        "audit: single non-json line",
        &lean_diag("/tmp/in/B.lean", Some(4), None, "info", "info-msg"),
        &lean_diag("/tmp/ro/A.lean", Some(2), Some(8), "warning", "warn-msg"),
        &lean_diag("/ro/", None, None, "note", "raw-ro"),
    ]
    .join("\n");
    let warn_in = FailureCardInput {
        taint_reasons: &[],
        elaboration_sandbox: None,
        status: "proof_failed",
        phase: "audit",
        detail: &warn_only,
        hint: None,
        artifacts: None,
        exit_code: 1,
    };
    let warn_card = render_failure_card(&warn_in, opts(false, false, false, None));
    let det_pos = warn_card.find("  Detail     : single non-json line").unwrap();
    let warn_pos = warn_card.find("  Diagnostic : A.lean:2:8: warning:").unwrap();
    let info_pos = warn_card.find("  Diagnostic : B.lean:4: info:").unwrap();
    let note_pos = warn_card.find("  Diagnostic : /ro/: note:").unwrap();
    assert!(det_pos < warn_pos && warn_pos < info_pos && info_pos < note_pos, "{warn_card}");
    assert!(!warn_card.contains("/tmp/ro/") && !warn_card.contains("/tmp/in/"), "{warn_card}");

    let mut err_lines = vec![
        lean_diag("/tmp/generated/G.lean", None, None, "warning", "w"),
        lean_diag("/tmp/authored/D.lean", Some(9), Some(1), "error", "e0"),
    ];
    err_lines.extend((1..7).map(|i| lean_diag("/ro/E.lean", Some(i), Some(1), "error", "ex")));
    err_lines.push("audit: line one".into());
    err_lines.push("line two".into());
    let err_joined = err_lines.join("\n");
    let err_in = FailureCardInput { detail: &err_joined, ..warn_in };
    let err_def = render_failure_card(&err_in, opts(false, false, false, None));
    let err_pos = err_def.find("  Diagnostic : D.lean:9:1: error:").unwrap();
    let post_pos = err_def.find("  Detail     :\n  | line one\n  | line two").unwrap();
    assert!(err_pos < post_pos && !err_def.contains("/tmp/authored/"), "{err_def}");
    assert!(
        err_def.contains("... (+3 more diagnostic(s); pass --verbose to show all)"),
        "{err_def}"
    );
    let err_verb = render_failure_card(&err_in, opts(false, false, true, None));
    assert!(err_verb.contains("  Diagnostic : G.lean: warning:"), "{err_verb}");
    assert!(!err_verb.contains("/tmp/generated/"), "{err_verb}");
    assert!(err_verb.contains("  | audit: line one"), "{err_verb}");

    cap_in.status = "compiler_failed";
    cap_in.detail = "{}";
    let comp = render_failure_card(&cap_in, opts(false, false, false, None));
    assert!(comp.contains("Rust compiler rejected crate during capture"));

    // Fallback guttering truncates at MAX_DETAIL_LINES unless verbose.
    let long_lines: Vec<String> = (0..25).map(|i| format!("audit: row {i}")).collect();
    let long_raw = long_lines.join("\n");
    cap_in.phase = "audit";
    cap_in.status = "tool_failed";
    cap_in.detail = &long_raw;
    let long_def = render_failure_card(&cap_in, opts(false, false, false, None));
    assert!(long_def.contains("  | row 0\n") && long_def.contains("(+5 more line(s)"));
    let long_verb = render_failure_card(&cap_in, opts(false, false, true, None));
    assert!(long_verb.contains("  | audit: row 0") && long_verb.contains("  | audit: row 24"));
}

#[test]
fn success_card_renders_taints_warnings_selected_spec_bound_and_verbose() {
    let mut rec = json!({
        "schema_version": 3,
        "status": "selected_unit_verified",
        "elaboration_sandbox": "none",
        "taint_reasons": [
            "sorry_in_proof",
            "unsandboxed_elaboration",
            "unmodeled_unstable_features",
            "unpinned_lean",
            "unknown_flag"
        ],
        "sorry_declarations": many(7, "Proof.placeholder_decl"),
        "unstable_features": {
            "allowed": ["a"], "observed": ["a", "b"], "incomplete_observed": ["feat_inc"]
        },
        "unpinned_lean": {"observed_version": "4.12.0"},
        "spec_warnings": [
            {"code": "vac", "declaration": "Spec.s", "body": "foo", "message": "with body"},
            {"code": "vac2", "declaration": "Spec.s2", "message": "no body"}
        ],
        "assumptions": ["faithful pinned compiler capture", "custom narrowing caveat"],
        "deferred": ["def_a", "def_b"],
        "request_sha256": "req123",
        "capture_sha256": "cap456",
        "model_manifest_sha256": "mdl789",
        "timing_ms": {"capture": 10, "proof_and_audit": 20, "total": 30},
        "artifacts": "art/out",
        "specification_manifest_sha256": "0123456789abcdef0123",
        "scope": {"kind": "selected_unit"},
        "configuration": {
            "crate_name": "demo", "edition": "2024",
            "target": "x86_64-unknown-linux-gnu", "cfg": ["unix", "feat"]
        },
        "selected": many(11, "demo::fn"),
        "census": [
            {"has_body": true, "selected": true, "required": true},
            {"has_body": true, "selected": false, "required": true}
        ],
        "audit": {
            "replay": true, "exactType": true, "sorryDeclarations": [],
            "axioms": ["Classical.choice", "sorryAx"], "replayedDeclarations": 12,
            "specification": "Spec.specs", "theorem": "Proof.verify",
            "canonicalRoot": "Trusted.MirSemantics.UnitTheorem",
            "specificationClosure": [{"module": "M1"}, {"module": "M1"}, {"module": "M2"}]
        }
    });

    let def = render_success_card(&rec, opts(false, false, false, Some("r.json")));
    assert_contains_all(&def, &["7 unproven", "declaration(s) in Proof:"]);
    assert_contains_all(&def, &["allowed: 1, observed: 2, incomplete: 1"]);
    assert_contains_all(&def, &["- incomplete: `feat_inc`"]);
    assert_contains_all(&def, &["Spec.s (body `foo`): with body", "Spec.s2: no body"]);
    assert_contains_all(&def, &["cfg: [unix, feat]", "11 callable bodies verified"]);
    assert_contains_all(&def, &["... (+2 more; pass --verbose to list all)"]);
    assert_contains_all(&def, &["... (+3 more; pass --verbose to list all)"]);
    assert_contains_all(&def, &["Receipt    : r.json", "Artifacts  : art/out"]);
    assert_contains_all(
        &def,
        &[
            "unsandboxed_elaboration (--allow-unsandboxed-elaboration) -- active sandbox `none`",
            "unpinned_lean (--allow-unpinned-lean) -- unpinned Lean `4.12.0`",
            "unknown_flag (--allow-*)",
            "Spec.specs (2 spec module(s))  [sha256:0123456789abcdef...]",
            "<-- UNSOUND `sorryAx` ADMITTED BY TAINT FLAG",
            "1 baseline Stage-0 TCB assumption(s) (pass --verbose to list); \
             1 scope-bounding caveat(s) shown above",
        ],
    );
    assert_absent_all(&def, &["Proof.placeholder_decl_5", "demo::fn_8"]);

    let verb = render_success_card(&rec, opts(false, false, true, None));
    assert_contains_all(
        &verb,
        &["Proof.placeholder_decl_6", "demo::fn_10", "Deferred   : def_a; def_b"],
    );
    assert_contains_all(&verb, &["[sha256:0123456789abcdef0123]", "Req Digest : req123"]);
    assert_contains_all(&verb, &["Timing     : 10 ms capture, 20 ms proof+audit, 30 ms total"]);

    let quiet = render_success_card(&rec, opts(false, true, false, None));
    assert_contains_all(&quiet, &["Selected   : 11 callable body/bodies verified"]);
    assert_contains_all(&quiet, &["Notice     : Tainted receipt cannot establish soundness"]);
    assert_absent_all(&quiet, &["Spec Bound"]);

    // Empty sorry_declarations, absent unpinned version, 1 body, short SHA.
    rec["sorry_declarations"] = json!([]);
    rec["unpinned_lean"] = json!({});
    rec["selected"] = json!(["demo::only"]);
    rec["specification_manifest_sha256"] = json!("shortsha");
    rec["audit"]["axioms"] = json!(["propext"]);
    let edge = render_success_card(&rec, opts(false, false, false, None));
    assert_contains_all(
        &edge,
        &["0 unproven", "declaration(s) in Proof\n", "1 callable body verified"],
    );
    assert_contains_all(&edge, &["Lean binary/foundation not locked", "[sha256:shortsha]"]);
    assert_contains_all(&edge, &["[propext] (12 replayed kernel declarations, 0"]);
}

#[test]
fn sanitize_gfm_and_output_session_progress_modes_cover_all_writers() {
    let raw = SanitizedInline::new("`a|b``c`");
    assert_eq!(raw.to_gfm_code_span(false), "``` `a|b``c` ```");
    assert_eq!(raw.to_gfm_code_span(true), r"``` `a\|b``c` ```");

    let mut plain = String::new();
    SanitizedBlock::new("a\tb\r\nc\n").write_plain_lines(&mut plain);
    assert_eq!(plain, "a    b\nc\n");

    let tty_style = StreamStyle { is_tty: true, ansi_color: true, width: 40 };
    let pipe_style = StreamStyle { is_tty: false, ansi_color: false, width: 80 };
    for (fmt, quiet, tty, term, ci, expected) in [
        (ResolvedVerifyFormat::Json, false, true, None, false, ProgressMode::Silent),
        (ResolvedVerifyFormat::Human, true, true, None, false, ProgressMode::Silent),
        (ResolvedVerifyFormat::Human, false, true, None, false, ProgressMode::TransientTty),
        (ResolvedVerifyFormat::Human, false, true, Some("dumb"), false, ProgressMode::Silent),
        (ResolvedVerifyFormat::Human, false, false, Some("dumb"), true, ProgressMode::LineLog),
    ] {
        let env = EnvSnapshot { term: term.map(str::to_string), ci, ..EnvSnapshot::default() };
        let st = if tty { tty_style } else { pipe_style };
        let verbose = fmt == ResolvedVerifyFormat::Json || quiet;
        assert_eq!(ProgressMode::select(fmt, quiet, verbose, st, &env), expected);
    }

    // LineLog coalesces intra-step progress and redacts timing when requested.
    let mut s_line =
        session_with_mode(vec![], pipe_style, [false, true, true], ProgressMode::LineLog);
    for phase in [
        VerifyPhase::Stage,
        VerifyPhase::Capture { crate_name: SanitizedInline::new("c") },
        VerifyPhase::Toolchain,
        VerifyPhase::SpecPreflight { module_count: 2 },
        VerifyPhase::Elaborate { done: 1, total: 2, cached: 0 },
        VerifyPhase::Elaborate { done: 2, total: 2, cached: 1 },
        VerifyPhase::Audit,
    ] {
        s_line.report_phase(phase);
    }
    s_line.finish_phases(true);
    let log = String::from_utf8(s_line.stderr).unwrap();
    assert_contains_all(&log, &["[1/6] Staging inputs and resolving request ... ok\n"]);
    assert_contains_all(&log, &["[5/6] Elaborating Lean modules (2/2, 1 cached) ... ok\n"]);
    assert_contains_all(&log, &["[6/6] Auditing kernel replay and input bindings ... ok\n"]);
    assert_absent_all(&log, &["(1/2, 0 cached)"]);

    // TransientTty erases line before diagnostics and primary output.
    let mut s_tty =
        session_with_mode(vec![], tty_style, [false, false, false], ProgressMode::TransientTty);
    s_tty.report_phase(VerifyPhase::Toolchain);
    s_tty.write_taint_banner("TAINT!");
    let inline = SanitizedInline::new;
    s_tty.write_spec_warning(&inline("C"), &inline("D"), Some(&inline("B")), &inline("M"));
    s_tty.write_spec_warning(&inline("C2"), &inline("D2"), None, &inline("M2"));
    s_tty.write_compiler_stderr(b"");
    s_tty.write_compiler_stderr(b"err line\n");
    s_tty.write_stderr_error("line1\nline2").unwrap();
    s_tty.write_stderr_error("").unwrap();
    assert_eq!(finish_with_writers(&mut s_tty, b"primary\n", 3), std::process::ExitCode::from(3));
    let tty_err = String::from_utf8(s_tty.stderr).unwrap();
    assert_contains_all(&tty_err, &["\r\x1b[2K\x1b[2m[3/6]", "\r\x1b[2K\x1b[1;33mTAINT!\x1b[0m\n"]);
    assert_contains_all(&tty_err, &["WARNING [anti-vacuity: C] D (body `B`): M", "err line\n"]);
    assert_contains_all(&tty_err, &["WARNING [anti-vacuity: C2] D2: M2"]);
    assert_contains_all(&tty_err, &["\x1b[1;31merror:\x1b[0m line1\n  | line2\n"]);
    assert_eq!(s_tty.stdout, b"primary\n");

    struct FailWrite(io::ErrorKind);
    impl io::Write for FailWrite {
        fn write(&mut self, _buf: &[u8]) -> io::Result<usize> {
            Err(io::Error::new(self.0, "fail"))
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }
    let fw = FailWrite(io::ErrorKind::Other);
    let mut s_fail = session_with_mode(fw, pipe_style, [true, false, false], ProgressMode::Silent);
    s_fail.write_spec_warning(&inline("C"), &inline("D"), None, &inline("M"));
    assert!(s_fail.stderr.is_empty(), "quiet suppresses write_spec_warning");
    assert_eq!(finish_with_writers(&mut s_fail, b"x", 1), std::process::ExitCode::from(2));
}
