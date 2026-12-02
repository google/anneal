// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use std::process::ExitCode;

use cargo_anneal::{
    core::inspect::{
        DEFAULT_MAX_RECEIPT_JSON_BYTES, InspectFormat as IF, InspectSection as IS,
        profile::{
            ArtifactAxis as A, AssuranceProfile, AxiomAxis as X, ContainmentAxis as C,
            ReplayAxis as R, ScopeAxis as S, TaintAxis as T,
        },
        schema::UnknownFieldsPolicy as UP,
    },
    inspect::{
        CliInspectFormat as CF, CliInspectSection as CS, CliUnknownFieldsPolicy as CU, InspectArgs,
        main as insp_main,
    },
    output::ColorChoice,
};

use super::*;

fn mk_args(f: impl FnOnce(&mut InspectArgs)) -> InspectArgs {
    let mut a = InspectArgs {
        receipt: None,
        diff: None,
        format: CF::Human,
        verify_artifacts: None,
        require_exact_artifacts: false,
        unknown_fields: CU::Warn,
        compare_ledger: None,
        output: None,
        full_digests: false,
        section: Vec::new(),
        passive: false,
        check: false,
        require_untainted: false,
        require_crate_scope: false,
        require_containment: false,
        require_kernel_replay: None,
        allowed_axioms: None,
        allowed_unstable_features: None,
        forbid_incomplete_unstable_features: false,
        no_regressions: false,
        require_unchanged_specs: false,
        max_receipt_bytes: DEFAULT_MAX_RECEIPT_JSON_BYTES as u64,
    };
    f(&mut a);
    a
}

fn has_all(haystack: &str, needles: &[&str], label: &str) {
    for &n in needles {
        assert!(haystack.contains(n), "{label}: missing `{n}` in:\n{haystack}");
    }
}

#[test]
fn inspect_args_conversions_direct_main_errors_sections_and_diff_stdin() {
    assert_eq!((CF::default(), CU::default()), (CF::Human, CU::Warn));
    assert_eq!((UP::from(CU::Warn), UP::from(CU::Deny)), (UP::Warn, UP::Deny));
    for (c, e) in [
        (CF::Human, IF::Human),
        (CF::Ledger, IF::Ledger),
        (CF::Markdown, IF::Markdown),
        (CF::Json, IF::Json),
    ] {
        assert_eq!(IF::from(c), e);
    }
    for (c, e) in [
        (CS::Summary, IS::Summary),
        (CS::Assurance, IS::Assurance),
        (CS::Digests, IS::Digests),
        (CS::Closures, IS::Closures),
        (CS::Census, IS::Census),
        (CS::Warnings, IS::Warnings),
        (CS::Assumptions, IS::Assumptions),
        (CS::Timing, IS::Timing),
        (CS::UnknownFields, IS::UnknownFields),
    ] {
        assert_eq!(IS::from(c), e);
    }

    let tmp = tempfile::tempdir().unwrap();
    let (mut rich, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    rich["extra_ext"] = json!(1);
    let clean_bytes = serde_json::to_vec(&rich).unwrap();
    let rp = tmp.path().join("rich.json");
    fs::write(&rp, &clean_bytes).unwrap();
    let rs = rp.to_str().unwrap();

    // Direct entry rejects wrong diff arity, missing receipt, and byte cap 0.
    for bad in [
        mk_args(|a| a.diff = Some(vec![rp.clone()])),
        mk_args(|a| a.max_receipt_bytes = 0),
        mk_args(|_| {}),
    ] {
        assert_eq!(insp_main(bad, ColorChoice::Never, false, false), ExitCode::from(2));
    }

    // Forced `ColorChoice::Always` emits ANSI even into `--output`.
    let direct_out = tmp.path().join("direct.txt");
    let direct_args = mk_args(|a| {
        a.receipt = Some(rp.clone());
        (a.passive, a.full_digests) = (true, true);
        a.section = vec![CS::Summary, CS::Timing];
        a.output = Some(direct_out.clone());
    });
    assert_eq!(insp_main(direct_args, ColorChoice::Always, true, false), ExitCode::SUCCESS);
    let dt = fs::read_to_string(&direct_out).unwrap();
    has_all(&dt, &["\x1b[33;1mcrate_verified\x1b[0m", "Timing: capture="], "direct-out");
    assert!(!dt.contains("Assurance Profile:") && !dt.contains("Digests:"));

    // CLI --section and --full-digests route through Clap options.
    let sha_req = rich["request_sha256"].as_str().unwrap();
    for (args, want, skip) in [
        (&[rs, "--passive", "--section", "digests", "--full-digests"][..], sha_req, "Timing:"),
        (
            &[rs, "--passive", "--section", "closures", "--section", "unknown-fields"],
            "Closures: subject=1",
            "Census:",
        ),
    ] {
        let out = run_inspect(args, None);
        assert_eq!(out.status.code(), Some(0));
        let s = String::from_utf8(out.stdout).unwrap();
        assert!(s.contains(want) && !s.contains(skip), "{args:?}:\n{s}");
    }

    // `--diff` rejects stdin on both sides, yet accepts stdin on either side.
    let two_stdin = run_inspect(&["--diff", "-", "-"], None);
    assert_eq!(two_stdin.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&two_stdin.stderr).contains("cannot read both `--diff`"));
    for args in [vec!["--diff", "-", rs], vec!["--diff", rs, "-"]] {
        let ok = run_inspect(&args, Some(&clean_bytes));
        assert_eq!(ok.status.code(), Some(1), "{args:?}: {:?}", ok.stderr);
        assert!(String::from_utf8_lossy(&ok.stdout).contains("NO REGRESSIONS"));
    }
}

#[test]
fn inspect_diff_unknown_fields_deny_counts_and_relative_output_write() {
    let tmp = tempfile::tempdir().unwrap();
    let (clean, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let (mut b, mut h) = (clean.clone(), clean);
    (b["z_base"], b["common_ext"], b["audit"]["replayedDeclarations"]) =
        (json!(1), json!(1), json!(0));
    (h["a_head"], h["common_ext"], h["audit"]["replayedDeclarations"]) =
        (json!(2), json!(2), json!(0));
    h["audit"]["sorryDeclarations"] = json!(["x"]);

    let (bp, hp) = (tmp.path().join("b.json"), tmp.path().join("h.json"));
    fs::write(&bp, serde_json::to_vec(&b).unwrap()).unwrap();
    fs::write(&hp, serde_json::to_vec(&h).unwrap()).unwrap();
    let (bs, hs) = (bp.to_str().unwrap(), hp.to_str().unwrap());

    // Warn mode on --diff reports both sides and invariant violation counts.
    let warn = run_inspect(&["--diff", bs, hs], None);
    assert_eq!(warn.status.code(), Some(1));
    has_all(
        &String::from_utf8_lossy(&warn.stderr),
        &[
            "ignoring unrecognized field(s) in base receipt: /common_ext, /z_base",
            "ignoring unrecognized field(s) in head receipt: /a_head, /common_ext",
            "unrecognized receipt field(s) under --unknown-fields=warn",
            "receipt envelope invariant violation(s) (1 base, 2 head)",
        ],
        "diff-warn",
    );

    // Deny mode on --diff rejects sorted deduplicated union with exit 2.
    let deny = run_inspect(&["--diff", bs, hs, "--unknown-fields=deny"], None);
    assert_eq!((deny.status.code(), deny.stdout.is_empty()), (Some(2), true));
    let derr = String::from_utf8_lossy(&deny.stderr);
    assert!(derr.contains("--unknown-fields=deny: /a_head, /common_ext, /z_base"), "{derr}");

    // Bare relative `--output` writes in cwd and omits ANSI sequences.
    for k in ["a_head", "common_ext"] {
        h.as_object_mut().unwrap().remove(k);
    }
    (h["audit"]["sorryDeclarations"], h["audit"]["replayedDeclarations"]) = (json!([]), json!(5));
    fs::write(&bp, serde_json::to_vec(&h).unwrap()).unwrap();
    let rel = Command::new(cli_bin())
        .args(["inspect", "b.json", "--output", "rel_out.txt"])
        .current_dir(tmp.path())
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!((rel.status.code(), rel.stdout.is_empty()), (Some(0), true));
    let written = fs::read_to_string(tmp.path().join("rel_out.txt")).unwrap();
    assert!(written.contains("Anneal Receipt v3: crate_verified") && !written.contains('\x1b'));
}

#[test]
fn verify_artifacts_failure_exactness_audit_roles_and_spec_manifest_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let fail = json!({
        "schema_version": 3, "status": "proof_failed", "taint_reasons": [],
        "phase": "audit", "detail": "failed",
    });
    let fail_bytes = serde_json::to_vec(&fail).unwrap();
    let fp = tmp.path().join("fail.json");
    fs::write(&fp, &fail_bytes).unwrap();
    let fs_ = fp.to_str().unwrap();
    let art = tmp.path().join("fail_art");
    fs::create_dir(&art).unwrap();
    let arts = art.to_str().unwrap();

    // Missing result.json fails exact check; --passive + exact conflicts (2).
    let (va, rea) = ("--verify-artifacts", "--require-exact-artifacts");
    assert_eq!(run_inspect(&[fs_, va, arts, rea, "--passive"], None).status.code(), Some(2));
    let miss = run_inspect(&[fs_, va, arts, rea], None);
    assert_eq!(miss.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&miss.stdout).contains("missing retained result.json"));
    fs::write(art.join("result.json"), &fail_bytes).unwrap();
    let ex = run_inspect(&[fs_, va, arts, rea, "--format=json"], None);
    let ej: Value = serde_json::from_slice(&ex.stdout).unwrap();
    assert_eq!(ex.status.code(), Some(1));
    assert_eq!(ej["artifact_verification"]["exact_match"], true);
    assert_eq!(ej["profile"]["artifacts"]["kind"], "verified_local");
    assert_eq!(ej["profile"]["artifacts"]["checked_files"], 1);

    // Tampered result.json blocks verified_local promotion even under passive.
    fs::write(art.join("result.json"), b"{}").unwrap();
    let bad = run_inspect(&[fs_, va, arts, "--passive", "--format=json"], None);
    let bj: Value = serde_json::from_slice(&bad.stdout).unwrap();
    assert_eq!(bad.status.code(), Some(1));
    assert_eq!(bj["artifact_verification"]["exact_match"], false);
    assert_eq!(bj["profile"]["artifacts"]["kind"], "omitted");

    // Corrupt `audit.sources`, `shards`, `proof` role, and manifest mismatches.
    let s_art = tmp.path().join("s_art");
    let (clean, ..) = sample_receipt_bundle(&s_art);
    let theory_bytes = b"-- anneal theory proof\n";
    fs::create_dir_all(s_art.join("anneal/theory/Anneal")).unwrap();
    fs::write(s_art.join("anneal/theory/Anneal/Theory.lean"), theory_bytes).unwrap();
    let mut with_theory = clean.clone();
    with_theory["audit"]["sources"].as_array_mut().unwrap().push(json!({
        "module": "Anneal.Theory", "role": "proof", "sourceSha256": sha256_hex(theory_bytes),
    }));
    let chk_art = |val: &Value, rc: i32, needle: &str| {
        let p = tmp.path().join("case.json");
        fs::write(&p, serde_json::to_vec(val).unwrap()).unwrap();
        let o = run_inspect(
            &[p.to_str().unwrap(), "--verify-artifacts", s_art.to_str().unwrap()],
            None,
        );
        assert_eq!(o.status.code(), Some(rc), "{needle}: {o:?}");
        assert!(String::from_utf8_lossy(&o.stdout).contains(needle), "missing `{needle}`");
    };
    chk_art(&with_theory, 0, "PASS");

    let (mut c1, mut c2, mut c3, mut c4, mut c5) =
        (clean.clone(), clean.clone(), clean.clone(), clean.clone(), clean);
    c1["audit"]["sources"][0]["module"] = json!("Bad-Mod");
    c2["audit"]["sources"].as_array_mut().unwrap().push(json!({
        "module": "Extra", "role": "bogus_role", "sourceSha256": "a".repeat(64),
    }));
    c3["audit"]["sources"].as_array_mut().unwrap().remove(0);
    c4["specification_manifest_sha256"] = json!("f".repeat(64));
    c5["shards"] = json!({
        "schema_version": 1, "scope": "crate", "total_bodies": 1, "total_sccs": 1,
        "cyclic_sccs": 0, "total_shards": 0, "is_lean_module": true,
        "id_tree_sha256": "a".repeat(64), "shards": [],
    });
    for (v, msg) in [
        (c1, "is not a valid Lean module name"),
        (c2, "cannot map unknown audit.sources role `bogus_role`"),
        (c3, "missing required model/specification/capture/expected"),
        (c4, "retained specification manifest SHA-256 mismatch"),
        (c5, "carries `shards` manifest without `capture_shards_sha256`"),
    ] {
        chk_art(&v, 1, msg);
    }
}

#[test]
fn verify_artifacts_spec_closure_unexpected_and_malformed_golden_edges() {
    let tmp = tempfile::tempdir().unwrap();
    let art = tmp.path().join("art");
    let (mut clean, ..) = sample_receipt_bundle(&art);
    let clean_p = tmp.path().join("clean.json");
    fs::write(&clean_p, serde_json::to_vec(&clean).unwrap()).unwrap();
    fs::write(art.join("result.json"), fs::read(&clean_p).unwrap()).unwrap();
    let (cp, arts) = (clean_p.to_str().unwrap(), art.to_str().unwrap());

    // Unexpected spec-surface.golden.json on a non-envelope receipt fails.
    fs::write(art.join("spec-surface.golden.json"), b"{}").unwrap();
    let unexp = run_inspect(&[cp, "--verify-artifacts", arts, "--require-exact-artifacts"], None);
    assert_eq!(unexp.status.code(), Some(1));
    let uout = String::from_utf8_lossy(&unexp.stdout);
    assert!(uout.contains("unexpected `spec-surface.golden.json` in non-envelope"), "{uout}");

    // Malformed golden digests, newlines, repeated root, and spec_closure path.
    let spec_sha = sha256_hex(&fs::read(art.join("authored/Spec.lean")).unwrap());
    let mut golden = json!({
        "user_declarations": [{"module": "Spec", "name": "Spec.zero", "kind": "theorem"}],
        "envelope_summary": {"entries": [], "stubs": [], "refutations": [],
            "claim_shapes": [], "gaps": [], "law_heads": [], "has_step_bounds": false},
        "root_spec_module": {
            "module": "Spec", "sha256": "not_hex", "lines": ["-- bad"], "trailing_newline": true,
        },
        "imported_spec_modules": {
            "Spec": {"source_path": "Spec.lean", "golden_path": "Spec.spec-surface.golden.json",
                     "sha256": spec_sha}
        },
    });
    let rq = serde_json::to_vec(&json!({
        "schema_version": 1, "proof": {"spec_closure": "../escape.spec-surface.golden.json"},
    }))
    .unwrap();
    fs::write(art.join("request.json"), &rq).unwrap();
    let rq_sha = json!(sha256_hex(&rq));
    (clean["request_sha256"], clean["audit"]["bindings"]["requestSha256"]) =
        (rq_sha.clone(), rq_sha);
    clean["audit"]["specificationEnvelope"] = golden["envelope_summary"].clone();
    clean["audit"]["specificationUserDecls"] = golden["user_declarations"].clone();

    let mut run_g = |g: &Value| {
        let gb = serde_json::to_vec(g).unwrap();
        fs::write(art.join("spec-surface.golden.json"), &gb).unwrap();
        clean["spec_closure_sha256"] = json!(sha256_hex(&gb));
        fs::write(&clean_p, serde_json::to_vec(&clean).unwrap()).unwrap();
        let o = run_inspect(&[cp, "--verify-artifacts", arts], None);
        assert_eq!(o.status.code(), Some(1));
        String::from_utf8(o.stdout).unwrap()
    };
    has_all(
        &run_g(&golden),
        &[
            "repeats root_spec_module `Spec` in imported_spec_modules",
            "carries invalid sha256 `not_hex`",
            "invalid `proof.spec_closure` path `../escape.spec-surface.golden.json`",
        ],
        "bad-golden-hex",
    );
    golden["root_spec_module"]["sha256"] = json!("a".repeat(64));
    golden["root_spec_module"]["lines"] = json!(["-- bad\nline"]);
    assert!(run_g(&golden).contains("contains embedded newline in lines"));
    golden["root_spec_module"]["lines"] = json!(["-- mismatch"]);
    assert!(run_g(&golden).contains("reconstructed source digest mismatch"));
}

#[test]
fn assurance_profile_six_axes_all_variants_and_json_contract() {
    let base = AssuranceProfile {
        taint: T::Untainted,
        scope: S::WholeCrate { selected_bodies: 2, census_items: 5 },
        containment: C::Sandboxed { mode: "linux_bwrap".into() },
        replay: R::MultiKernel {
            replayed_declarations: 5,
            kernels_passed: vec!["lean4".into()],
            kernels_skipped: vec![],
        },
        axioms: X::StrictFoundation { axioms: vec!["propext".into()] },
        artifacts: A::VerifiedLocal { path: "v".into(), checked_files: 3 },
    };
    assert_eq!(base.clone(), base);
    let bv = serde_json::to_value(&base).unwrap();
    for (ax, k) in [
        ("taint", "untainted"),
        ("scope", "whole_crate"),
        ("containment", "sandboxed"),
        ("replay", "multi_kernel"),
        ("axioms", "strict_foundation"),
        ("artifacts", "verified_local"),
    ] {
        assert_eq!(bv[ax]["kind"], k);
    }
    macro_rules! ser {
        ($v:expr, $w:expr) => {
            assert_eq!(json!($v)["kind"], $w);
        };
    }
    let su = S::SelectedUnits { roots: 1, instantiations: 2, selected_bodies: 3, census_items: 4 };
    let sorry_ax = X::ContainsSorry { axioms: vec!["sorryAx".into()], sorry_count: 2 };
    ser!(T::Tainted { reasons: vec!["u".into()] }, "tainted");
    ser!(su, "selected_units");
    ser!(S::Failed { status: "proof_failed".into() }, "failed");
    ser!(C::Unsandboxed, "unsandboxed");
    ser!(C::Unknown, "unknown");
    ser!(R::SingleKernel { replayed_declarations: 7 }, "single_kernel");
    ser!(R::NotReached, "not_reached");
    ser!(sorry_ax, "contains_sorry");
    ser!(X::Unexpected { axioms: vec!["badAx".into()] }, "unexpected");
    ser!(A::RetainedPathRecorded { path: "r".into() }, "retained_path_recorded");
    ser!(A::Omitted, "omitted");
}
