// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::{
    fs,
    io::{self, Write},
    process::ExitCode,
};

use cargo_anneal::output::{AssuranceBadge::*, *};
use serde_json::{Value, json};

use super::*;

fn fail_sess(
    oe: Option<io::ErrorKind>,
    ee: Option<io::ErrorKind>,
    q: bool,
) -> OutputSession<FailVec, FailVec> {
    let pl = style(false, false, 80);
    OutputSession::with_writers(
        FailVec(oe, vec![]),
        FailVec(ee, vec![]),
        pl,
        pl,
        q,
        false,
        ProgressMode::Silent,
        true,
    )
}

struct FailVec(Option<io::ErrorKind>, Vec<u8>);

impl Write for FailVec {
    fn write(&mut self, b: &[u8]) -> io::Result<usize> {
        self.0.map_or_else(|| self.1.write(b), |k| Err(io::Error::new(k, "err")))
    }
    fn flush(&mut self) -> io::Result<()> {
        self.0.map_or(Result::Ok(()), |k| Err(io::Error::new(k, "err")))
    }
}

fn opts<'a>(quiet: bool, verbose: bool, receipt: Option<&'a str>) -> CardRenderOptions<'a> {
    CardRenderOptions { ansi_color: false, quiet, verbose, receipt_out_path: receipt }
}

fn style(is_tty: bool, ansi_color: bool, width: usize) -> StreamStyle {
    StreamStyle { is_tty, ansi_color, width }
}

fn si(s: &str) -> SanitizedInline {
    SanitizedInline::new(s)
}

fn base_receipt(scope_kind: &str) -> Value {
    let is_crate = scope_kind == "crate";
    let status = if is_crate { "crate_verified" } else { "selected_unit_verified" };
    json!({
        "schema_version": 3, "status": status, "taint_reasons": [], "experimental": false,
        "elaboration_sandbox": "linux_bwrap", "request_sha256": "1".repeat(64),
        "capture_sha256": "2".repeat(64), "model_manifest_sha256": "3".repeat(64),
        "specification_manifest_sha256": "abcdef0123456789fedcba9876543210",
        "scope": {"kind": scope_kind}, "selected": [{"path": "z_fn"}, "a_fn"],
        "census": [
            {"has_body": true, "selected": true, "required": true},
            {"has_body": true, "selected": is_crate, "required": !is_crate}
        ],
        "configuration": {"crate_name": "edge_crate", "edition": "2024", "target": "t", "cfg": []},
        "audit": {
            "theorem": "Proof.main", "canonicalRoot": "Trusted.MirSemantics.CrateTheorem",
            "specification": "Spec.specs", "replay": true, "exactType": true, "axioms": ["propext"],
            "sorryDeclarations": [], "replayedDeclarations": 12,
            "sources": [{"module": "Spec", "role": "specification"}]
        },
        "sorry_declarations": Value::Null, "spec_warnings": [],
        "assumptions": [
            "faithful pinned compiler capture",
            "Lean kernel and admitted foundation",
            "intact compiler and verification environment"
        ]
    })
}

#[test]
fn stream_style_progress_sanitization_and_io_error_edges() {
    let (h, j) = (ResolvedVerifyFormat::Human, ResolvedVerifyFormat::Json);
    assert_eq!((VerifyFormat::Human.resolve(false), VerifyFormat::Json.resolve(true)), (h, j));
    assert_eq!((VerifyFormat::Auto.resolve(true), VerifyFormat::Auto.resolve(false)), (h, j));

    // Non-canonical `CARGO_TERM_COLOR`, zero force flags, and width bounds.
    let fb = EnvSnapshot {
        cargo_term_color: Some("auto".into()),
        clicolor_force: Some("0".into()),
        force_color: Some("0".into()),
        columns: Some("120".into()),
        ..EnvSnapshot::default()
    };
    let s_pipe = resolve_stream_style(ColorChoice::Auto, false, Some(100), &fb);
    let s_tty = resolve_stream_style(ColorChoice::Auto, true, Some(501), &fb);
    assert_eq!((s_pipe, s_tty), (style(false, false, 80), style(true, true, 120)));

    let pw = EnvSnapshot { test_term_width: Some(64), columns: Some("99".into()), ..fb.clone() };
    assert_eq!(resolve_stream_style(ColorChoice::Auto, false, Some(100), &pw).width, 64);
    let bad_w = EnvSnapshot { test_term_width: Some(39), columns: Some("39".into()), ..fb.clone() };
    assert_eq!(resolve_stream_style(ColorChoice::Auto, true, Some(39), &bad_w).width, 80);

    // `ProgressMode::select` matrix across format, quiet, CI, and dumb TTY.
    let dumb = EnvSnapshot { term: Some("dumb".into()), ..EnvSnapshot::default() };
    let ci_d = EnvSnapshot { ci: true, term: Some("dumb".into()), ..EnvSnapshot::default() };
    let (ps, pl, pt) = (ProgressMode::Silent, ProgressMode::LineLog, ProgressMode::TransientTty);
    for (f, q, v, st, e, exp) in [
        (j, false, true, s_tty, &ci_d, ps),
        (h, true, true, s_tty, &ci_d, ps),
        (h, false, false, s_pipe, &ci_d, pl),
        (h, false, true, s_pipe, &dumb, pl),
        (h, false, false, s_tty, &dumb, ps),
        (h, false, false, s_tty, &fb, pt),
    ] {
        assert_eq!(ProgressMode::select(f, q, v, st, e), exp);
    }

    // `SanitizedBlock` empty, exact limit, `Some(0)`, plain lines, and pipes.
    let empty_blk = SanitizedBlock::new("");
    let mut g = String::new();
    empty_blk.write_guttered(&mut g, Some(2));
    assert!(empty_blk.is_empty() && g.is_empty());

    let blk = SanitizedBlock::new("a\t1\nb\rc\n\u{202e}d\n");
    assert_eq!(blk.lines().len(), 3);
    blk.write_guttered(&mut g, Some(3));
    assert!(!g.contains("more line(s)"), "{g}");
    let (mut trunc, mut plain) = (String::new(), String::new());
    blk.write_guttered(&mut trunc, Some(0));
    assert_eq!(trunc, "  | ... (+3 more line(s); pass --verbose to show all)\n");
    blk.write_plain_lines(&mut plain);
    assert_eq!(plain, "a    1\nb\\rc\n\\u{202E}d\n");
    assert_eq!(si("a|b").to_gfm_code_span(false), "`a|b`");

    // `OutputSession`: LineLog coalescing, failure clear, narrow TransientTty.
    let narrow = style(true, true, 14);
    let mut sess =
        OutputSession::with_writers(vec![], vec![], narrow, narrow, false, true, pl, true);
    sess.report_phase(VerifyPhase::Elaborate { done: 1, total: 3, cached: 0 });
    sess.report_phase(VerifyPhase::Elaborate { done: 2, total: 3, cached: 1 });
    assert!(sess.stderr.is_empty());
    sess.report_phase(VerifyPhase::Audit);
    let mid = String::from_utf8(sess.stderr.clone()).unwrap();
    assert_eq!(mid, "[5/6] Elaborating Lean modules (2/3, 1 cached) ... ok\n");
    sess.finish_phases(false);
    assert_eq!(String::from_utf8(sess.stderr.clone()).unwrap(), mid);

    sess.progress_mode = ProgressMode::TransientTty;
    sess.report_phase(VerifyPhase::Capture { crate_name: si("my_crate") });
    sess.write_spec_warning(&si("w1"), &si("Spec.s"), None, &si("msg"));
    sess.write_compiler_stderr(b"");
    sess.write_compiler_stderr(b"err\xffline\n");
    let te = String::from_utf8(sess.stderr).unwrap();
    assert!(te.contains("\r\x1b[2K\x1b[2m[2/6] Capturi\x1b[0m"), "{te:?}");
    assert!(te.contains("\x1b[1;33mWARNING [anti-vacuity: w1] Spec.s: msg\x1b[0m\n"));
    assert!(te.contains("err\u{FFFD}line\n"), "{te:?}");

    let mut bp = fail_sess(None, Some(io::ErrorKind::BrokenPipe), true);
    bp.write_stderr_error("ignored").expect("BrokenPipe suppressed");

    let mut denied = fail_sess(Some(io::ErrorKind::PermissionDenied), None, true);
    denied.write_spec_warning(&si("w"), &si("d"), Some(&si("b")), &si("m"));
    assert!(denied.stderr.1.is_empty(), "quiet must suppress spec warning");
    assert_eq!(finish_with_writers(&mut denied, b"x", 0), ExitCode::from(2));
    assert!(String::from_utf8(denied.stderr.1).unwrap().contains("error: stdout write failed:"));
}

#[test]
fn census_coverage_and_five_tier_badge_fail_closed_edges() {
    let mut rec = base_receipt("crate");
    rec["census"] = json!([
        {"has_body": true, "selected": true, "required": true},
        {"has_body": true, "selected": false, "required": true},
        {"has_body": false, "selected": false, "required": true},
        {"has_body": false, "selected": true, "required": true},
        {"has_body": false, "selected": false, "required": false},
    ]);
    let cov = CensusCoverage::from_receipt(&rec);
    let paths: Vec<_> = cov.selected_paths.iter().map(SanitizedInline::as_str).collect();
    assert_eq!((cov.verified_bodies, paths.as_slice()), (2, &["a_fn", "z_fn"][..]));
    assert_eq!((cov.selected_required_bodies, cov.required_bodies), (1, 2));
    assert_eq!((cov.unverified_required_bodies, cov.unverified_required_owners), (1, 1));
    assert_eq!(cov.unverified_required_total, 2);
    assert_eq!(classify_success_badge(&rec), Scoped);
    rec["census"][1]["has_body"] = json!(false);
    assert_eq!(classify_success_badge(&rec), Scoped);

    // Landlock Tier 2 sandbox and all three permitted axioms classify as [OK].
    let mut ok_ll = base_receipt("crate");
    ok_ll["elaboration_sandbox"] = json!("linux_landlock_seccomp");
    ok_ll["audit"]["axioms"] = json!(["Classical.choice", "Quot.sound", "propext"]);
    ok_ll["sorry_declarations"] = json!([]);
    assert_eq!(classify_success_badge(&ok_ll), Ok);

    // Invalid version, sandbox, status, or sorry_declarations yield Tainted.
    assert_eq!(classify_success_badge(&Value::Null), Tainted);
    for (k, v) in [
        ("schema_version", json!(2)),
        ("elaboration_sandbox", json!("other")),
        ("status", json!("tainted_crate_verified")),
        ("sorry_declarations", json!("hole")),
    ] {
        let mut r = ok_ll.clone();
        r[k] = v;
        assert_eq!(classify_success_badge(&r), Tainted, "{k}");
    }
    let mut r_aud = ok_ll.clone();
    r_aud["audit"]["sorryDeclarations"] = json!(["Proof.hole"]);
    assert_eq!(classify_success_badge(&r_aud), Tainted);

    let mut warn_scoped = base_receipt("selected_unit");
    warn_scoped["spec_warnings"] = json!([{"code": "c", "declaration": "Spec.s", "message": "m"}]);
    assert_eq!(classify_success_badge(&warn_scoped), Warn);

    for (b, tag, sgr) in [
        (Fail, "[FAIL]", "\x1b[1;31m[FAIL]\x1b[0m"),
        (Tainted, "[TAINTED]", "\x1b[1;33m[TAINTED]\x1b[0m"),
        (Warn, "[WARN]", "\x1b[1;33m[WARN]\x1b[0m"),
        (Scoped, "[SCOPED]", "\x1b[1;36m[SCOPED]\x1b[0m"),
        (Ok, "[OK]", "\x1b[1;32m[OK]\x1b[0m"),
    ] {
        assert_eq!((b.render_tag(false).as_str(), b.render_tag(true).as_str()), (tag, sgr));
    }
}

#[test]
fn success_and_fast_check_cards_render_all_detail_and_taint_variants() {
    let mut rec = base_receipt("selected_unit");
    rec["configuration"]["cfg"] = json!(["feature=\"f\"", "unix"]);
    rec["audit"].as_object_mut().unwrap().remove("sources");
    rec["audit"]["specificationClosure"] =
        json!([{"module": "Spec"}, {"module": "Spec"}, {"module": "Helper"}]);
    rec["audit"]["canonicalRoot"] = json!("Trusted.Framework.UnitMirEnvelopeTheorem");
    rec["audit"]["mirProfileVersion"] = json!(2);
    rec["selected"] = json!(["f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8"]);
    rec["assumptions"] = json!(["faithful pinned compiler capture", "custom narrowing rule"]);
    rec["deferred"] = json!(["d1", "d2"]);
    rec["timing_ms"] = json!({"capture": 10, "proof_and_audit": 20, "total": 30});
    rec["artifacts"] = json!("/tmp/art");
    rec["elaboration_sandbox"] = json!("linux_landlock_seccomp");

    let dc = render_success_card(&rec, opts(false, false, None));
    let no_sor =
        dc.lines().any(|l| l.contains("12 replayed kernel declarations, 0 ") && l.ends_with(')'));
    assert!(dc.contains("[STAGE 0 ALPHA -- EXPERIMENTAL]") && no_sor, "{dc}");
    assert!(dc.contains("cfg: [feature=\"f\", unix]") && dc.contains("9 callable bodies verified"));
    assert!(
        dc.contains("(+1 more; pass --verbose to list all)") && dc.contains("(2 spec module(s))")
    );
    assert!(dc.contains("[sha256:abcdef0123456789...]") && dc.contains("ExecSeal Tier 2: shared"));

    let vc = render_success_card(&rec, opts(false, true, Some("/tmp/rec.json")));
    assert!(
        vc.contains("- f8\n") && vc.contains("Deferred   : d1; d2") && vc.contains("Cap Digest : ")
    );
    assert!(vc.contains("Timing     : 10 ms capture, 20 ms proof+audit, 30 ms total"));
    assert!(vc.contains("Artifacts  : /tmp/art\n  Receipt    : /tmp/rec.json"));

    let qs = render_success_card(&rec, opts(true, false, None));
    assert!(qs.contains("! CAVEAT   : custom narrowing rule") && !qs.contains("Subject    :"));
    assert!(qs.contains("9 callable body/bodies verified (1 required item(s) unverified)"));

    // Singular body, scope assumptions, selected warn, and taint rows.
    let mut warn_sel = base_receipt("selected_unit");
    warn_sel["selected"] = json!(["only_one"]);
    warn_sel["assumptions"] = json!(["custom scope assumption"]);
    warn_sel["spec_warnings"] = json!([{"code": "vac", "declaration": "Spec.x", "message": "m"}]);
    let ws = render_success_card(&warn_sel, opts(false, false, None));
    assert!(ws.contains("selected: 1/2 required crate bodies; 1 UNVERIFIED"), "{ws}");
    assert!(ws.contains("[STAGE 0 ALPHA -- SCOPE ASSUMPTIONS APPLY]"), "{ws}");
    assert!(
        ws.contains("  ! WARNING  : [anti-vacuity: vac] Spec.x: m\n")
            && ws.contains("1 callable body verified")
    );

    let mut taint = base_receipt("crate");
    taint["taint_reasons"] = json!(["unpinned_lean", "sorry_in_proof", "future_taint"]);
    taint["unpinned_lean"] = json!({"observed_version": "4.34.1"});
    taint["sorry_declarations"] = json!(["P.a", "P.b", "P.c", "P.d", "P.e", "P.f"]);
    taint["audit"]["axioms"] = json!(["propext", "sorryAx"]);
    let tc = render_success_card(&taint, opts(false, false, None));
    let (sor_p, sor_s) = ("sorry_in_proof (--allow-", "-in-proof) -- 6 unproven");
    assert!(tc.contains("unpinned_lean (--allow-unpinned-lean) -- unpinned Lean `4.34.1`"));
    assert!(tc.contains(sor_p) && tc.contains(sor_s), "{tc}");
    assert!(tc.contains("(+1 more; pass --verbose to list all)"), "{tc}");
    assert!(tc.contains("future_taint (--allow-*)") && tc.contains("ADMITTED BY TAINT FLAG"));

    let fc_q = render_fast_check_card(
        &FastCheckCardInput {
            taint_reasons: &["unpinned_lean"],
            crate_name: "c",
            edition: "2024",
            target: "t",
            elaboration_sandbox: "none",
            module_count: 1,
            capture_ms: 1,
            proof_ms: 2,
            total_ms: 3,
        },
        opts(true, false, None),
    );
    assert!(fc_q.contains("unpinned_lean (--allow-unpinned-lean)\n") && !fc_q.contains("Subject"));
}

#[test]
fn failure_card_diagnostics_truncation_and_cli_color_receipt_out() {
    let unsup: Vec<Value> =
        (0..6).map(|i| json!({"path": format!("fn_{i}"), "reason": "bad"})).collect();
    let diags: Vec<String> = (0..6).map(|i| format!("diag_{i}")).collect();
    let cap_detail = json!({"unsupported": unsup, "diagnostics": diags}).to_string();
    let cf = FailureCardInput {
        taint_reasons: &[],
        elaboration_sandbox: None,
        status: "compiler_failed",
        phase: "capture",
        detail: "{}",
        hint: None,
        artifacts: None,
        exit_code: 1,
    };
    assert!(
        render_failure_card(&cf, opts(false, false, None)).contains("Rust compiler rejected crate")
    );

    let cap_in = FailureCardInput {
        taint_reasons: &["fast_check_dev_mode"],
        elaboration_sandbox: Some("none"),
        status: "unsupported",
        detail: &cap_detail,
        hint: Some("narrow scope"),
        artifacts: Some("/tmp/out"),
        ..cf
    };
    let cap_def = render_failure_card(&cap_in, opts(false, false, Some("/tmp/r.json")));
    assert!(cap_def.contains("Unsupported: 6 required item(s)"));
    assert!(cap_def.contains("Diagnostic : 6 capture"));
    assert!(cap_def.contains("(+1 more; pass --verbose to show all)"));
    assert!(!cap_def.contains("fn_5") && !cap_def.contains("diag_5"));
    assert!(cap_def.contains("NONE (UNSANDBOXED"));
    let cap_q = render_failure_card(&cap_in, opts(true, false, None));
    assert!(!cap_q.contains("Unsupported:") && cap_q.contains("! TAINT    : fast_check_dev_mode"));

    // Warning-only Lean JSON places `non_json_lines` before JSON diagnostics.
    let warn_only = concat!(
        r#"{"severity":"warning","fileName":"/s/in/W.lean","pos":{"line":7},"data":"w"}"#,
        "\naudit: tail note"
    );
    let wo_in =
        FailureCardInput { status: "proof_failed", phase: "audit", detail: warn_only, ..cf };
    let wo = render_failure_card(&wo_in, opts(false, false, None));
    let (d_pos, g_pos) =
        (wo.find("Detail     : tail note"), wo.find("Diagnostic : W.lean:7: warning:"));
    assert!(matches!((d_pos, g_pos), (Some(d), Some(g)) if d < g), "{wo}");
    assert!(render_failure_card(&wo_in, opts(false, true, None)).contains("audit: tail note"));

    let lines_22 = (1..=22).map(|i| format!("line_{i}")).collect::<Vec<_>>().join("\n");
    let ml_in = FailureCardInput { detail: &lines_22, phase: "proof", ..cf };
    let ml_def = render_failure_card(&ml_in, opts(false, false, None));
    assert!(ml_def.contains("  | ... (+2 more line(s); pass --verbose to show all)"), "{ml_def}");
    assert!(render_failure_card(&ml_in, opts(false, true, None)).contains("  | line_22\n"));

    // CLI `--format auto` and ANSI-free `--receipt-out` under `--color always`.
    let d = tempfile::tempdir().unwrap();
    fs::write(d.path().join("bad.json"), b"{").unwrap();
    let rec_path = d.path().join("r.json");
    for (fa, ws) in [
        (["--format", "auto"].as_slice(), ""),
        (["--format", "human", "--color", "always"].as_slice(), "\x1b[1;31m[FAIL]\x1b[0m"),
    ] {
        let mut cmd = command(Route::Direct, d.path());
        cmd.arg("verify").args(fa).args(["--request", "bad.json", "--receipt-out"]).arg(&rec_path);
        cmd.args(["--capture", "c", "--sysroot", "s", "--lean", "l"]);
        let out = cmd.output().unwrap();
        assert_result(&out, 1, ws, "");
        let disk = fs::read_to_string(&rec_path).unwrap();
        assert!(
            !disk.contains('\x1b')
                && serde_json::from_str::<Value>(&disk).unwrap()["phase"] == "request"
        );
        if ws.is_empty() {
            assert_eq!(serde_json::from_slice::<Value>(&out.stdout).unwrap()["phase"], "request");
        }
    }
}
