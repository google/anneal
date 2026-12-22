// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `inspect` argument handling, strict JSON errors, and policy gates.

#[path = "cli_and_policy_gates/cli_errors_and_rendering.rs"]
mod cli_errors_and_rendering;
#[path = "cli_and_policy_gates/replay_and_invariants.rs"]
mod replay_and_invariants;

#[test]
fn cli_help_argument_conflicts_and_strict_json_errors() {
    cli_errors_and_rendering::cli_help_argument_conflicts_and_strict_json_errors();
}

#[test]
fn policy_gates_cross_checks_unknown_fields_and_sanitization() {
    let tmp = tempfile::tempdir().unwrap();
    cli_errors_and_rendering::strict_gates_extensions_sanitization_and_ledger(tmp.path());
    replay_and_invariants::envelope_replay_and_model_relation(tmp.path());
}

use super::*;

fn write_json(dir: &Path, name: &str, val: &Value) -> String {
    let p = dir.join(name);
    fs::write(&p, serde_json::to_vec(val).unwrap()).unwrap();
    p.to_string_lossy().into_owned()
}

fn assert_code_out(
    args: &[&str],
    stdin: Option<&[u8]>,
    rc: i32,
    out_pat: &str,
    err_pat: &str,
) -> String {
    let out = run_inspect(args, stdin);
    let so = String::from_utf8_lossy(&out.stdout).into_owned();
    let se = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(rc), "args={args:?}\nstdout={so}\nstderr={se}");
    if !out_pat.is_empty() {
        assert!(so.contains(out_pat), "args={args:?} missing stdout {out_pat:?}:\n{so}");
    }
    if !err_pat.is_empty() {
        assert!(se.contains(err_pat), "args={args:?} missing stderr {err_pat:?}:\n{se}");
    }
    so
}

#[test]
fn policy_gates_scope_containment_axioms_and_residual_taints() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (clean, ..) = sample_receipt_bundle(&d.join("art"));

    let mut sel = clean.clone();
    sel["status"] = json!("selected_unit_verified");
    sel["scope"] = json!({"kind": "selected_unit", "roots": ["demo::zero"]});
    sel["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheorem");
    sel["audit"]["expected"] = json!("Trusted.MirSemantics.UnitTheorem");
    let sp = write_json(d, "sel.json", &sel);
    assert_code_out(&[&sp, "--require-containment"], None, 0, "selected_unit_verified", "");
    assert_code_out(&[&sp, "--require-crate-scope"], None, 1, "expected whole-crate scope", "");

    let mut unsand = clean.clone();
    unsand["status"] = json!("tainted_crate_verified");
    unsand["taint_reasons"] = json!(["unsandboxed_elaboration"]);
    unsand["elaboration_sandbox"] = json!("none");
    unsand["deferred"] = json!(["hostile Lean elaborator effects"]);
    let up = write_json(d, "unsand.json", &unsand);
    assert_code_out(&[&up, "--require-containment"], None, 1, "unsandboxed elaboration", "");
    assert_code_out(&[&up, "--require-untainted"], None, 1, "unsandboxed_elaboration", "");
    assert_code_out(&[&up, "--passive"], None, 0, "tainted_crate_verified", "");

    let cp = write_json(d, "clean.json", &clean);
    assert_code_out(
        &[&cp, "--allowed-axioms", "Quot.sound,propext,Classical.choice"],
        None,
        0,
        "",
        "",
    );
    assert_code_out(
        &[&cp, "--allowed-axioms", "propext,Quot.sound"],
        None,
        1,
        "outside --allowed-axioms",
        "",
    );

    // Sorry + unstable taint: unstable filter leaves only `sorry_in_proof`.
    let mut both = clean.clone();
    both["status"] = json!("tainted_crate_verified");
    both["taint_reasons"] = json!(["sorry_in_proof", "unmodeled_unstable_features"]);
    both["sorry_declarations"] = json!(["Proof.x"]);
    both["audit"]["sorryDeclarations"] = json!(["Proof.x"]);
    both["audit"]["axioms"] = json!(["sorryAx"]);
    both["unstable_features"] =
        json!({"allowed": ["doc_cfg"], "observed": ["doc_cfg"], "incomplete_observed": []});
    both["configuration"]["allowed_unstable_features"] = json!(["doc_cfg"]);
    both["configuration"]["observed_unstable_features"] = json!(["doc_cfg"]);
    both["assumptions"].as_array_mut().unwrap().push(json!(
        "unmodeled unstable rustc features allowed by operator (see unstable_features); non-interference with captured MIR semantics is unverified"
    ));
    let bp = write_json(d, "both.json", &both);
    let out = assert_code_out(
        &[&bp, "--allowed-unstable-features", "doc_cfg"],
        None,
        1,
        "receipt is tainted (sorry_in_proof)",
        "",
    );
    assert!(!out.contains("receipt is tainted (sorry_in_proof, unmodeled"), "{out}");

    let fail = json!({"schema_version":3,"status":"tool_failed","phase":"capture","detail":"err","taint_reasons":[]});
    let fp = write_json(d, "fail.json", &fail);
    for flag in ["--require-crate-scope", "--require-containment"] {
        assert_code_out(&[&fp, flag], None, 1, "did not succeed", "");
    }
    assert_code_out(&[&fp, "--allowed-axioms", "propext"], None, 1, "did not succeed", "");
    assert_code_out(&[&fp, "--passive"], None, 0, "Anneal Receipt v3: tool_failed", "");
}

#[test]
fn inspect_cli_conflicts_strict_json_and_envelope_intake_errors() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (clean, ..) = sample_receipt_bundle(&d.join("art"));
    let cp = write_json(d, "clean.json", &clean);

    for bad in [
        vec!["--diff", &cp, &cp, "--require-crate-scope"],
        vec!["--diff", &cp, &cp, "--require-containment"],
        vec!["--diff", &cp, &cp, "--require-kernel-replay", "1"],
        vec!["--diff", &cp, &cp, "--allowed-axioms", "propext"],
        vec!["--diff", &cp, &cp, "--allowed-unstable-features", "doc_cfg"],
        vec!["--diff", &cp, &cp, "--forbid-incomplete-unstable-features"],
        vec!["--diff", &cp, &cp, "--section", "summary"],
        vec![&cp, "--passive", "--require-crate-scope"],
        vec!["--diff", &cp, &cp, "--passive", "--no-regressions"],
        vec![&cp, "--passive", "--require-unchanged-specs"],
        vec![&cp, "--allowed-unstable-features", "bad-feat"],
        vec![&cp, "-q", "-v"],
    ] {
        let out = run_inspect(&bad, None);
        assert_eq!((out.status.code(), out.stdout.is_empty()), (Some(2), true), "{bad:?}");
        assert!(!out.stderr.is_empty(), "empty stderr for {bad:?}");
    }
    assert_code_out(
        &[&cp, "--max-receipt-bytes", "abc"],
        None,
        2,
        "",
        "invalid `--max-receipt-bytes`",
    );
    assert_code_out(&[d.join("missing.json").to_str().unwrap()], None, 2, "", "cannot read");

    let cases: [(&[u8], &str); 5] = [
        (b"\xff\xfe", "not valid UTF-8"),
        (br#"[1,2]"#, "root must be a JSON object"),
        (br#"{"a":1e999}"#, "invalid strict receipt JSON"),
        (
            br#"{"schema_version":2,"status":"crate_verified","taint_reasons":[]}"#,
            "unsupported schema_version 2",
        ),
        (
            br#"{"schema_version":3,"status":"bogus","taint_reasons":[]}"#,
            "unrecognized Receipt v3 status",
        ),
    ];
    for (bytes, needle) in cases {
        let so = assert_code_out(&["-"], Some(bytes), 2, "", needle);
        assert!(so.is_empty(), "{needle}: {so}");
    }

    let mut ext = clean.clone();
    ext["extra_ext"] = json!(1);
    let ep = write_json(d, "ext.json", &ext);
    assert_code_out(
        &["--diff", &cp, &ep],
        None,
        1,
        "",
        "inspect diff failed policy check: unrecognized receipt field",
    );

    let mut bad_inv = clean;
    bad_inv["audit"]["replay"] = json!(false);
    let bip = write_json(d, "bad_inv.json", &bad_inv);
    assert_code_out(
        &["--diff", &cp, &bip],
        None,
        1,
        "",
        "receipt envelope invariant violation(s) (0 base, 1 head)",
    );
}

#[test]
fn inspect_render_options_sections_full_digests_and_color_modes() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (clean, req_sha, cap_sha, ..) = sample_receipt_bundle(&d.join("art"));
    let cp = write_json(d, "clean.json", &clean);

    let dig = assert_code_out(
        &[&cp, "--section", "digests", "--full-digests", "--color", "never"],
        None,
        0,
        "Digests:",
        "",
    );
    assert!(dig.contains(&req_sha) && dig.contains(&cap_sha), "{dig}");
    assert!(!dig.contains("Assurance Profile:") && !dig.contains("Closures:"), "{dig}");

    let sum = run_cargo_subcommand_inspect(&[&cp, "--section", "summary", "--color", "never"]);
    assert_eq!(sum.status.code(), Some(0));
    let ss = String::from_utf8_lossy(&sum.stdout);
    assert!(
        ss.contains("Anneal Receipt v3: crate_verified")
            && !ss.contains("Digests:")
            && !ss.contains(&req_sha),
        "{ss}"
    );

    let clo = assert_code_out(
        &[&cp, "--section", "closures", "--color", "never"],
        None,
        0,
        "Closures: subject=1, model=1, specification=1",
        "",
    );
    assert!(!clo.contains("Assurance Profile:"), "{clo}");

    let quiet = assert_code_out(
        &[&cp, "-q", "--color", "never"],
        None,
        0,
        "Anneal Receipt v3: crate_verified",
        "",
    );
    assert!(!quiet.contains("Assurance Profile:") && !quiet.contains("Digests:"), "{quiet}");

    let colored =
        assert_code_out(&[&cp, "--color", "always", "--format", "human"], None, 0, "\x1b[", "");
    assert!(colored.contains("crate_verified"));
    let plain = assert_code_out(
        &[&cp, "--color", "never", "--format", "human"],
        None,
        0,
        "Anneal Receipt v3: crate_verified",
        "",
    );
    assert!(!plain.contains('\x1b'), "{plain}");
}
