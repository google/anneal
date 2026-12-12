// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

// Edge tests for inspect CLI flags, artifact checks, rendering, and profiles.

use std::{
    collections::BTreeSet,
    fs,
    path::Path,
    process::{Command, ExitCode, Stdio},
};

use cargo_anneal::{
    core::inspect::{
        AxiomAxis, ContainmentAxis, InspectFormat, InspectSection, ReceiptEnvelope, RenderOptions,
        ReplayAxis, ScopeAxis, TaintAxis, diff_receipts, parse_and_validate_receipt,
        profile::ArtifactAxis, render_diff, render_inspection,
    },
    inspect::{CliInspectFormat, CliUnknownFieldsPolicy, InspectArgs, main as inspect_main},
    output::ColorChoice,
};
use serde_json::{Value, json};

use crate::{cli_bin, run_inspect, sample_receipt_bundle, sha256_hex};

fn wr(p: &Path, v: &Value) -> String {
    fs::write(p, serde_json::to_vec(v).unwrap()).unwrap();
    p.to_str().unwrap().to_owned()
}

fn parse(v: &Value) -> ReceiptEnvelope {
    parse_and_validate_receipt(&serde_json::to_vec(v).unwrap()).unwrap()
}

fn rh(env: &ReceiptEnvelope) -> String {
    render_inspection(env, None, &[], &RenderOptions::default())
}

fn chk(args: &[&str], expect: i32, out_n: &str, err_n: &str) -> String {
    let o = run_inspect(args, None);
    let out = String::from_utf8_lossy(&o.stdout).into_owned();
    let err = String::from_utf8_lossy(&o.stderr).into_owned();
    assert_eq!(o.status.code(), Some(expect), "{args:?}\nout:\n{out}\nerr:\n{err}");
    assert!(out_n.is_empty() || out.contains(out_n), "{args:?} missing stdout {out_n:?}:\n{out}");
    assert!(err_n.is_empty() || err.contains(err_n), "{args:?} missing stderr {err_n:?}:\n{err}");
    out
}

fn cli_env(args: &[&str], cwd: Option<&Path>, envs: &[(&str, &str)]) -> (Option<i32>, String) {
    let mut cmd = Command::new(cli_bin());
    cmd.arg("inspect").args(args);
    if let Some(d) = cwd {
        cmd.current_dir(d);
    }
    for k in ["NO_COLOR", "CARGO_TERM_COLOR", "CLICOLOR_FORCE", "CLICOLOR"] {
        cmd.env_remove(k);
    }
    for &(k, v) in envs {
        cmd.env(k, v);
    }
    let o =
        cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped()).output().unwrap();
    (o.status.code(), String::from_utf8_lossy(&o.stdout).into_owned())
}

#[test]
fn cli_input_output_unknown_fields_diff_and_color_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let art_dir = tmp.path().join("art");
    let (clean, ..) = sample_receipt_bundle(&art_dir);
    let bytes = serde_json::to_vec(&clean).unwrap();
    let cp = wr(&tmp.path().join("clean.json"), &clean);

    // Reject BOM, trailing bytes, invalid UTF-8, directories, and missing.
    let (mut bom, mut trail) = (b"\xEF\xBB\xBF".to_vec(), bytes.clone());
    bom.extend_from_slice(&bytes);
    trail.extend_from_slice(b" trailing");
    let (bp, tp) = (tmp.path().join("bom.json"), tmp.path().join("trail.json"));
    let (u8p, mp) = (tmp.path().join("bad.json"), tmp.path().join("missing.json"));
    fs::write(&bp, bom).unwrap();
    fs::write(&tp, trail).unwrap();
    fs::write(&u8p, [0xFF, 0xFE, 0x00]).unwrap();
    chk(&[bp.to_str().unwrap()], 2, "", "invalid strict");
    chk(&[tp.to_str().unwrap()], 2, "", "trailing");
    chk(&[u8p.to_str().unwrap()], 2, "", "UTF-8");
    chk(&[art_dir.to_str().unwrap()], 2, "", "regular file");
    chk(&[mp.to_str().unwrap()], 2, "", "missing.json");

    // Refuse directory/symlink --output; allow relative bare filename --output.
    chk(&[&cp, "--output", art_dir.to_str().unwrap()], 2, "", "refusing symlink");
    #[cfg(unix)]
    {
        let (target, sym) = (tmp.path().join("kept.txt"), tmp.path().join("out_link.txt"));
        fs::write(&target, "keep").unwrap();
        std::os::unix::fs::symlink(&target, &sym).unwrap();
        chk(&[&cp, "--output", sym.to_str().unwrap()], 2, "", "refusing symlink");
        assert_eq!(fs::read_to_string(&target).unwrap(), "keep");
    }
    let (rc_rel, out_rel) = cli_env(&[&cp, "--output", "rel_out.txt"], Some(tmp.path()), &[]);
    assert_eq!(rc_rel, Some(0));
    assert!(out_rel.is_empty());
    assert!(fs::read_to_string(tmp.path().join("rel_out.txt")).unwrap().contains("crate_verified"));

    // Unrecognized fields in single-receipt and --diff under warn vs deny.
    let mut ext = clean;
    ext["extra_ext"] = json!(1);
    let ep = wr(&tmp.path().join("ext.json"), &ext);
    chk(&[&ep], 1, "", "ignoring unrecognized");
    chk(&[&ep, "--passive"], 0, "", "");
    chk(&[&ep, "--unknown-fields", "deny", "--passive"], 2, "", "rejected by --unknown-fields");
    chk(&["--diff", &cp, &ep], 1, "", "in head receipt: /extra_ext");
    chk(&["--diff", &cp, &ep, "--passive"], 0, "", "");
    chk(&["--diff", &cp, &ep, "--unknown-fields", "deny", "--passive"], 2, "", "rejected by");
    let dj = chk(&["--diff", &cp, &ep, "--format", "json"], 1, "", "");
    let dj_v: Value = serde_json::from_str(&dj).unwrap();
    assert_eq!(dj_v["head_unrecognized_fields"], json!(["/extra_ext"]));
    chk(&["--diff", &cp], 2, "", "2 values required");
    chk(&["--diff", &cp, &ep, &cp], 2, "", "cannot be used with");

    // --compare-ledger round-trip and mismatch checks for single and --diff.
    let lp = tmp.path().join("g.ledger").to_str().unwrap().to_owned();
    let dlp = tmp.path().join("d.ledger").to_str().unwrap().to_owned();
    chk(&[&cp, "--format", "ledger", "--output", &lp], 0, "", "");
    chk(&[&cp, "--compare-ledger", &lp, "--format", "markdown"], 0, "## Anneal Receipt v3", "");
    chk(&["--diff", &cp, &cp, "--format", "ledger", "--output", &dlp], 0, "", "");
    chk(&["--diff", &cp, &cp, "--compare-ledger", &dlp], 0, "", "");
    chk(&["--diff", &cp, &cp, "--compare-ledger", &lp], 1, "", "ledger");
    chk(&[&cp, "--compare-ledger", u8p.to_str().unwrap()], 2, "", "not valid UTF-8");

    // Color precedence and --passive color suppression.
    let fv = json!({"schema_version": 3, "taint_reasons": [], "status": "proof_failed",
        "phase": "audit", "detail": "failed", "artifacts": null});
    let fp = wr(&tmp.path().join("fail.json"), &fv);
    let (c1, s1) = cli_env(&[&cp, "--color", "always"], None, &[("NO_COLOR", "1")]);
    let (c2, s2) = cli_env(&[&fp, "--passive", "--color", "always"], None, &[]);
    let ev = &[("CLICOLOR_FORCE", "1"), ("CARGO_TERM_COLOR", "always")];
    let (_, s3) = cli_env(&[&cp, "--passive", "--color", "auto"], None, ev);
    assert_eq!((c1, c2), (Some(0), Some(0)));
    assert!(s1.contains("\x1b[32;1mcrate_verified\x1b[0m"));
    assert!(s2.contains("\x1b[31;1mproof_failed\x1b[0m") && !s3.contains("\x1b["));
}

#[test]
fn retained_artifacts_and_spec_closure_error_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let art_dir = tmp.path().join("art");
    let (mut clean, ..) = sample_receipt_bundle(&art_dir);
    let cp = wr(&tmp.path().join("clean.json"), &clean);

    // Trailing '/' succeeds; trailing '/.' and '/..' fail closed.
    let (art_s, gp) = (art_dir.to_str().unwrap(), art_dir.join("spec-surface.golden.json"));
    let oko =
        chk(&[&cp, "--verify-artifacts", &format!("{art_s}/"), "--format", "json"], 0, "", "");
    let ok_v: Value = serde_json::from_str(&oko).unwrap();
    assert_eq!(ok_v["profile"]["artifacts"]["kind"], json!("verified_local"));
    chk(&[&cp, "--verify-artifacts", &format!("{art_s}/.")], 2, "", "concrete non-dot");
    chk(&[&cp, "--verify-artifacts", &format!("{art_s}/..")], 2, "", "concrete non-dot");

    // --require-exact-artifacts verifies result.json and rejects stray golden.
    let exact = |out: &str, code| {
        chk(&[&cp, "--verify-artifacts", art_s, "--require-exact-artifacts"], code, out, "");
    };
    fs::write(&gp, b"{}").unwrap();
    exact("unexpected", 1);
    fs::remove_file(&gp).unwrap();
    fs::remove_file(art_dir.join("result.json")).unwrap();
    exact("artifact `result.json` check failed", 1);
    let mut no_art = clean.clone();
    no_art.as_object_mut().unwrap().remove("artifacts");
    wr(&art_dir.join("result.json"), &no_art);
    exact("", 0);
    let mut bad_res = clean.clone();
    bad_res["artifacts"] = json!("other_dir");
    wr(&art_dir.join("result.json"), &bad_res);
    exact("SHA-256 mismatch", 1);

    // Shards consistency: missing capture_shards_sha256 or invalid module name.
    let sh = json!({"shard_idx": 0, "capture_module": "../bad", "proof_module": "Proof.S0",
        "capture_sha256": "b".repeat(64), "num_bodies": 1, "ast_nodes": 1, "has_cycle": false,
        "oversized_scc": false, "scc_ids": [0], "callee_shards": [],
        "global_def_id_range": [0, 0], "identities": []});
    clean["shards"] = json!({"schema_version": 1, "scope": "crate", "total_bodies": 1,
        "total_sccs": 1, "cyclic_sccs": 0, "total_shards": 1, "is_lean_module": true,
        "id_tree_sha256": "a".repeat(64), "shards": [sh]});
    let no_sha_p = wr(&tmp.path().join("no_shards_sha.json"), &clean);
    chk(&[&no_sha_p, "--verify-artifacts", art_s], 1, "capture_shards_sha256", "");

    fs::create_dir_all(art_dir.join("generated/Proof")).unwrap();
    fs::write(art_dir.join("generated/Proof/IdTree.lean"), b"-- id tree").unwrap();
    clean["shards"]["id_tree_sha256"] = json!(sha256_hex(b"-- id tree"));
    let sb = serde_json::to_vec(&clean["shards"]).unwrap();
    fs::write(art_dir.join("capture/capture_shards.json"), &sb).unwrap();
    clean["capture_shards_sha256"] = json!(sha256_hex(&sb));
    let bad_mod_p = wr(&tmp.path().join("bad_mod.json"), &clean);
    chk(&[&bad_mod_p, "--verify-artifacts", art_s], 1, "not a valid Lean module", "");

    // Envelope receipt rejects invalid spec-surface.golden.json.
    let (mut env_rec, ..) = sample_receipt_bundle(&art_dir);
    fs::write(&gp, b"{bad json").unwrap();
    env_rec["spec_closure_sha256"] = json!(sha256_hex(b"{bad json"));
    let env_p = wr(&tmp.path().join("env.json"), &env_rec);
    chk(&[&env_p, "--verify-artifacts", art_s], 1, "spec-surface.golden.json", "");
}

#[test]
fn render_sections_digests_sanitization_and_diff_formats() {
    let tmp = tempfile::tempdir().unwrap();
    let (mut rich, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    rich["assurance_stage"] = json!("stage1_audited");
    rich["horizon"] = json!({"kind": "bounded", "k": 8});
    rich["configuration"]["stdlib_crate"] = json!("core");
    rich["permitted_axioms"] = json!(["Classical.choice", "Quot.sound", "propext"]);
    rich["tcb_shims"] = json!([{"id": "custom_harness", "kind": "append_only_spec_lemma",
        "commit": "pinned", "sha256": "c".repeat(64), "status": "proved", "guards": ["bounded"]}]);
    rich["model_system_relation"] = json!({"kind": "simulation", "qualifier": "wf_stutter",
        "direction": "forward", "anchored_at": "post_cleanup_mir",
        "licensed_claim_shapes": ["forall_safety"], "unmodeled_downstream": ["llvm"]});
    let warns = json!([{"code": "W01", "declaration": "Spec.main\x1b[31m",
        "message": "check | pipe `bt`\u{0007}"}]);
    rich["spec_warnings"] = warns.clone();
    rich["audit"]["specWarnings"] = warns;
    rich["assumptions"] = json!(["line\u{202e} | `safe`"]);
    rich["deferred"] = json!(["deferred item"]);
    let rp = wr(&tmp.path().join("rich.json"), &rich);

    // CLI --section filtering, -q quiet, and -v verbose.
    let sum = chk(&[&rp, "--passive", "--section", "summary"], 0, "Anneal Receipt v3:", "");
    assert!(["Assurance Profile:", "Digests:", "Timing:"].iter().all(|k| !sum.contains(k)));
    let mut det_a = vec![rp.as_str(), "--passive"];
    let ss = ["closures", "census", "assumptions", "warnings"];
    ss.iter().for_each(|s| det_a.extend(["--section", s]));
    let det = chk(&det_a, 0, "Anti-Vacuity Warnings:", "");
    assert!(det.contains("Closures:") && det.contains("Census:") && det.contains("Assumptions:"));
    assert!(det.contains("Deferred:") && !det.contains("Timing:"));

    let (qc, q_s) = cli_env(&[&rp, "--passive"], None, &[]);
    assert_eq!(qc, Some(0));
    assert!(q_s.contains("Digests:") && !q_s.contains("Closures:"));
    let qo = Command::new(cli_bin()).args(["-q", "inspect", &rp, "--passive"]).output().unwrap();
    let vo = Command::new(cli_bin()).args(["-v", "inspect", &rp, "--passive"]).output().unwrap();
    let (qs, vs) = (String::from_utf8_lossy(&qo.stdout), String::from_utf8_lossy(&vo.stdout));
    assert_eq!((qo.status.code(), vo.status.code()), (Some(0), Some(0)));
    assert!(qs.contains("Anneal Receipt v3:") && !qs.contains("Digests:"));
    assert!(vs.contains("Closures:") && vs.contains("Assumptions:"));

    // Library rendering: full_digests, qualification tags, policy lists.
    let env = parse(&rich);
    let sha_full = env.receipt_sha256.clone();
    let short_h = rh(&env);
    assert!(short_h.contains(&sha_full[..12]) && !short_h.contains(&sha_full));
    assert!(short_h.contains("[QUALIFIED]") && short_h.contains("tcb_shims=non_empty"));
    assert!(short_h.contains("stdlib=core") && short_h.contains("horizon=bounded(k=8)"));
    assert!(["\x1b", "\u{202e}", "\u{0007}"].iter().all(|c| !short_h.contains(c)));

    let mut md_opts = RenderOptions::default();
    (md_opts.format, md_opts.full_digests, md_opts.verbose) = (InspectFormat::Markdown, true, true);
    md_opts.sections = Some(BTreeSet::from([InspectSection::Summary, InspectSection::Digests]));
    let md = render_inspection(&env, None, &["policy gate|failed".into()], &md_opts);
    assert!(md.contains(&sha_full) && md.contains("**QUALIFIED ASSURANCE:**"));
    assert!(md.contains("### Policy Violations") && md.contains("policy gate\\|failed"));
    assert!(!md.contains('\u{202e}') && !md.contains('\x1b'));

    let led_opts = RenderOptions { format: InspectFormat::Ledger, ..RenderOptions::default() };
    let led = render_inspection(&env, None, &["p1".into()], &led_opts);
    assert!(led.contains("policy_violations=1\n") && led.contains("crate.stdlib_crate=core\n"));

    rich["candidate_features"] = json!(["mir_semantics"]);
    rich["correspondence_provenance"] = json!({"applicable": false, "reason": "v2 \u{202e}|tick`"});
    let v2_led = render_inspection(&parse(&rich), None, &[], &led_opts);
    assert!(v2_led.contains("correspondence_provenance.applicable=false\n"));
    assert!(!v2_led.contains('\u{202e}'));

    // Diff formatting: no changes vs regressions + invariant violations.
    md_opts.sections = None;
    let no_chg = diff_receipts(&env, &env, false);
    assert!(render_diff(&no_chg, &RenderOptions::default()).contains("no changes"));
    assert!(render_diff(&no_chg, &md_opts).contains("No differences recorded"));

    let mut bad_head = rich;
    bad_head["status"] = json!("tainted_crate_verified");
    bad_head["taint_reasons"] = json!(["experimental_mode", "mismatched_taint"]);
    bad_head["specification_manifest_sha256"] = json!("f".repeat(64));
    let reg_diff = diff_receipts(&env, &parse(&bad_head), true);
    let reg_h = render_diff(&reg_diff, &RenderOptions::default());
    let reg_md = render_diff(&reg_diff, &md_opts);
    assert!(reg_h.contains("INVALID ENVELOPE(S) / REGRESSIONS DETECTED"));
    assert!(reg_h.contains("[Tier A REGRESSION]") && reg_md.contains("### Invariant Violations"));
    assert!(reg_md.contains("Tier A (Regression)"));
}

#[test]
fn assurance_profile_axes_and_policy_gates_cover_remaining_variants() {
    let tmp = tempfile::tempdir().unwrap();
    let art_dir = tmp.path().join("art");
    let (mut r, ..) = sample_receipt_bundle(&art_dir);

    // Valid tainted receipt for CLI gates.
    r["status"] = json!("tainted_selected_unit_verified");
    r["taint_reasons"] = json!(["unsandboxed_elaboration"]);
    r["elaboration_sandbox"] = json!("none");
    r["deferred"] = json!(["hostile Lean elaborator effects"]);
    r["artifacts"] = json!(art_dir.to_str().unwrap());
    r["scope"] = json!({"kind": "selected_unit", "roots": ["scalar::zero"],
        "instantiations": [{"path": "scalar::zero", "args": ["u32"]}]});
    r["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheorem");
    r["audit"]["kernelsPassed"] = json!(["lean4"]);
    r["audit"]["kernelsSkipped"] = json!(["lean4checker"]);
    r["audit"]["auditMode"] = json!("dual_kernel");
    let env_t = parse(&r);
    assert!(env_t.invariant_violations.is_empty(), "{:?}", env_t.invariant_violations);

    let (clean, ..) = sample_receipt_bundle(&art_dir);
    let cp = wr(&tmp.path().join("clean.json"), &clean);
    let tp = wr(&tmp.path().join("tainted.json"), &r);
    chk(&[&tp, "--passive"], 0, "", "");
    chk(&[&tp, "--passive", "--require-untainted"], 2, "", "cannot be used with");
    chk(&[&tp, "--require-untainted"], 1, "receipt is tainted", "");
    chk(&[&tp, "--require-crate-scope"], 1, "expected whole-crate scope", "");
    chk(&[&tp, "--require-containment"], 1, "unsandboxed elaboration", "");
    chk(&[&tp, "--require-kernel-replay", "2"], 1, "below required 2", "");
    chk(&[&tp, "--allowed-axioms", "propext"], 1, "outside --allowed-axioms", "");
    let g6_out = tmp.path().join("g6.txt");
    let g6 = InspectArgs {
        receipt: Some(tp.clone().into()),
        output: Some(g6_out.clone()),
        passive: true,
        require_untainted: true,
        format: CliInspectFormat::Human,
        unknown_fields: CliUnknownFieldsPolicy::Warn,
        max_receipt_bytes: 1 << 20,
        diff: None,
        verify_artifacts: None,
        require_exact_artifacts: false,
        compare_ledger: None,
        full_digests: false,
        section: vec![],
        check: false,
        require_crate_scope: false,
        require_containment: false,
        require_kernel_replay: None,
        allowed_axioms: None,
        allowed_unstable_features: None,
        forbid_incomplete_unstable_features: false,
        no_regressions: false,
        require_unchanged_specs: false,
    };
    assert_eq!(inspect_main(g6, ColorChoice::Never, true, false), ExitCode::from(1));
    assert!(fs::read_to_string(&g6_out).unwrap().contains("receipt is tainted"));
    let (mut sp_chg, d64) = (clean, "d".repeat(64));
    let sp_s = sha256_hex(&serde_json::to_vec_pretty(&[("Spec", &d64)]).unwrap());
    sp_chg["audit"]["sources"][2]["sourceSha256"] = json!(d64);
    sp_chg["specification_manifest_sha256"] = json!(sp_s);
    sp_chg["audit"]["bindings"]["specificationManifestSha256"] = json!(sp_s);
    let sp = wr(&tmp.path().join("spec_chg.json"), &sp_chg);
    chk(&["--diff", &cp, &tp], 0, "", "");
    chk(&["--diff", &cp, &tp, "--no-regressions"], 1, "REGRESSIONS DETECTED", "");
    chk(&["--diff", &cp, &sp], 0, "", "");
    chk(&["--diff", &cp, &sp, "--require-unchanged-specs"], 1, "REGRESSIONS DETECTED", "");

    // Profile variants: ContainsSorry and unexpected extension.
    r["taint_reasons"] = json!(["unsandboxed_elaboration", "sorry_proof"]);
    r["audit"]["axioms"] = json!(["propext", "sorryAx"]);
    r["audit"]["sorryDeclarations"] = json!(["Proof.helper"]);
    let env1 = parse(&r);
    assert!(matches!(env1.profile.taint, TaintAxis::Tainted { .. }));
    assert!(matches!(env1.profile.scope, ScopeAxis::SelectedUnits { roots: 1, .. }));
    assert_eq!(env1.profile.containment, ContainmentAxis::Unsandboxed);
    assert!(matches!(env1.profile.replay, ReplayAxis::MultiKernel { .. }));
    assert!(matches!(env1.profile.axioms, AxiomAxis::ContainsSorry { sorry_count: 1, .. }));
    assert!(matches!(env1.profile.artifacts, ArtifactAxis::RetainedPathRecorded { .. }));
    let h1 = rh(&env1);
    let ks = ["unsandboxed (none)", "multi-kernel", "SORRY (1 decls"];
    assert!(ks.iter().all(|k| h1.contains(k)));

    r["audit"]["axioms"] = json!(["custom_trust_ext"]);
    r["audit"]["sorryDeclarations"] = json!([]);
    let env2 = parse(&r);
    assert!(matches!(env2.profile.axioms, AxiomAxis::Unexpected { .. }));
    assert!(rh(&env2).contains("UNEXPECTED ([custom_trust_ext])"));

    // Failure receipt with unknown horizon -> Failed/Unknown/NotReached.
    let fenv = parse(&json!({"schema_version": 3, "taint_reasons": [], "horizon": {"kind": "sym"},
        "status": "proof_failed", "phase": "audit", "detail": "oom", "artifacts": null}));
    let p = &fenv.profile;
    let exp_f = (&TaintAxis::Untainted, &ContainmentAxis::Unknown, &ReplayAxis::NotReached);
    assert_eq!((&p.taint, &p.containment, &p.replay), exp_f);
    assert_eq!((&p.axioms, &p.artifacts), (&AxiomAxis::NotReached, &ArtifactAxis::Omitted));
    assert_eq!(p.scope, ScopeAxis::Failed { status: "proof_failed".into() });
    assert!(rh(&fenv).contains("horizon: unknown(sym)"));
}
