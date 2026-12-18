// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Strict validation, rendering, and diffing of Profile v2 receipts.

use super::*;

/// Runs the Profile v2 receipt checks.
pub(super) fn checks_profile_v2_receipts(
    tmp: &tempfile::TempDir,
    clean: Value,
    clean_path: PathBuf,
) {
    // Profile v2 receipts (`*TheoremV2`, Profile v2 MIR assumption, and
    // pinned `correspondence_provenance.applicable == false`) pass strict
    // validation across CLI formats and diffing, while mismatches fail closed.
    let mut v2_unit = clean.clone();
    v2_unit["status"] = json!("selected_unit_verified");
    v2_unit["scope"] = json!({
        "kind": "selected_unit",
        "roots": ["scalar::zero"],
        "instantiations": [{ "path": "scalar::zero", "args": [] }]
    });
    v2_unit["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheoremV2");
    v2_unit["audit"]["modelClosure"] = json!([{
        "name": "Trusted.MirSemantics.UnitTheoremV2",
        "module": "Trusted.MirSemantics"
    }]);
    v2_unit["assumptions"] = json!([
        "faithful pinned compiler capture",
        "experimental Profile v2 MIR semantics: bounded caller memory"
    ]);
    v2_unit["correspondence_provenance"] = json!({
        "applicable": false,
        "reason": "bundled Pass 2 correspondence covers Profile v1 semantics only"
    });
    let v2_unit_path = tmp.path().join("v2_unit.json");
    fs::write(&v2_unit_path, serde_json::to_vec(&v2_unit).unwrap()).unwrap();

    let v2_json = run_inspect(
        &[
            v2_unit_path.to_str().unwrap(),
            "--require-untainted",
            "--unknown-fields",
            "deny",
            "--format",
            "json",
        ],
        None,
    );
    assert_eq!(v2_json.status.code(), Some(0), "{}", String::from_utf8_lossy(&v2_json.stderr));
    assert!(v2_json.stderr.is_empty());
    let v2_parsed: Value = serde_json::from_slice(&v2_json.stdout).unwrap();
    assert_eq!(v2_parsed["status"], "selected_unit_verified");
    assert_eq!(v2_parsed["tainted"], false);
    assert_eq!(v2_parsed["unrecognized_fields"], json!([]));
    assert_eq!(v2_parsed["invariant_violations"], json!([]));
    assert_eq!(v2_parsed["policy_violations"], json!([]));
    let receipt_str = serde_json::to_string(&v2_parsed["receipt"]).unwrap();
    assert!(receipt_str.contains("\"correspondence_applicable\":false"), "{receipt_str}");
    assert!(receipt_str.contains("Trusted.MirSemantics.UnitTheoremV2"), "{receipt_str}");

    let v2_ledger = run_inspect(&[v2_unit_path.to_str().unwrap(), "--format", "ledger"], None);
    assert_eq!(v2_ledger.status.code(), Some(0));
    assert!(
        String::from_utf8_lossy(&v2_ledger.stdout)
            .contains("audit.canonical_root=Trusted.MirSemantics.UnitTheoremV2\n")
    );
    let v2_human = run_inspect(&[v2_unit_path.to_str().unwrap(), "--format", "human"], None);
    assert_eq!(v2_human.status.code(), Some(0));
    let v2_human_out = String::from_utf8_lossy(&v2_human.stdout);
    assert!(v2_human_out.contains("Trusted.MirSemantics.UnitTheoremV2"), "{v2_human_out}");
    // Pass 2 does not certify Profile v2, so the success is qualified.
    assert!(v2_human_out.contains(" [QUALIFIED]\n"), "{v2_human_out}");
    assert!(v2_human_out.contains("correspondence=inapplicable"), "{v2_human_out}");
    assert!(v2_human_out.contains("  correspondence: inapplicable ("), "{v2_human_out}");
    let v2_md = run_inspect(&[v2_unit_path.to_str().unwrap(), "--format", "markdown"], None);
    assert_eq!(v2_md.status.code(), Some(0));
    let v2_md_out = String::from_utf8_lossy(&v2_md.stdout);
    assert!(v2_md_out.contains("selected_unit_verified"), "{v2_md_out}");
    assert!(v2_md_out.contains("`untainted`"), "{v2_md_out}");
    assert!(v2_md_out.contains("`correspondence=inapplicable`"), "{v2_md_out}");

    let v1_to_v2_diff = run_inspect(
        &[
            "--diff",
            clean_path.to_str().unwrap(),
            v2_unit_path.to_str().unwrap(),
            "--format",
            "json",
        ],
        None,
    );
    assert_eq!(v1_to_v2_diff.status.code(), Some(0));
    let diff_json: Value = serde_json::from_slice(&v1_to_v2_diff.stdout).unwrap();
    assert!(
        diff_json["changes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|c| c["field"] == "audit.canonicalRoot"),
        "{diff_json}"
    );

    let mut v2_missing_assump = v2_unit.clone();
    v2_missing_assump["assumptions"] = json!(["faithful pinned compiler capture"]);
    let v2_missing_assump_path = tmp.path().join("v2_missing_assump.json");
    fs::write(&v2_missing_assump_path, serde_json::to_vec(&v2_missing_assump).unwrap()).unwrap();
    let v2_missing_out =
        run_inspect(&[v2_missing_assump_path.to_str().unwrap(), "--passive"], None);
    assert_eq!(v2_missing_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&v2_missing_out.stdout)
            .contains("disagrees with Profile v2 `assumptions`")
    );

    let mut v2_v1_prov = v2_unit;
    v2_v1_prov["correspondence_provenance"] = clean["correspondence_provenance"].clone();
    let v2_v1_prov_path = tmp.path().join("v2_v1_prov.json");
    fs::write(&v2_v1_prov_path, serde_json::to_vec(&v2_v1_prov).unwrap()).unwrap();
    let v2_v1_prov_out = run_inspect(&[v2_v1_prov_path.to_str().unwrap(), "--passive"], None);
    assert_eq!(v2_v1_prov_out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&v2_v1_prov_out.stdout)
            .contains("correspondence_provenance.applicable == false")
    );
}

#[test]
fn profile_v2_crate_envelope_render_diff_and_artifacts() {
    let tmp = tempfile::tempdir().unwrap();
    let art = tmp.path().join("art");
    let (clean, ..) = sample_receipt_bundle(&art);
    let p = tmp.path().join("in.json");
    let ps = p.to_str().unwrap();
    let go = |v: &Value, a: &[&str]| {
        fs::write(&p, serde_json::to_vec(v).unwrap()).unwrap();
        run_inspect(&[&[ps], a].concat(), None)
    };

    // Valid CrateTheoremV2, MirEnvelope (v2), and v1-in-envelope pass.
    let mut c2 = clean.clone();
    c2["experimental"] = json!(true);
    c2["candidate_features"] = json!(["mir_semantics"]);
    c2["correspondence_provenance"] = json!({"applicable": false, "reason": "v2"});
    c2["assumptions"] = json!(["experimental Profile v2 MIR semantics: caller memory"]);
    c2["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.CrateTheoremV2");
    let mut e2 = c2.clone();
    e2["candidate_features"] = json!(["mir_semantics", "refinement"]);
    e2["spec_closure_sha256"] = json!("b".repeat(64));
    let ae: serde_json::Map<String, Value> = serde_json::from_str(
        r#"{"canonicalRoot":"Trusted.Framework.CrateMirEnvelopeTheorem","mirProfileVersion":2,"specWarnings":[],"specificationUserDecls":[{"module":"Spec","name":"Spec.zero","kind":"def"}],"specificationEnvelope":{"entries":[{"identity":"rust-path-v1::zero","is_unsafe":false,"terminates":true,"no_unwind":true,"no_abort":true,"require_inhabited":true}],"stubs":[],"refutations":[],"claim_shapes":["forallSafety"],"gaps":["unbridgedSemantics(mir_profile_v2)"],"law_heads":[{"head":"Eq","target_const":"Nat"},{"head":"And","target_const":""}],"has_step_bounds":false}}"#,
    )
    .unwrap();
    e2["audit"].as_object_mut().unwrap().extend(ae);
    let mut u2 = e2.clone();
    u2["status"] = json!("selected_unit_verified");
    u2["scope"] = json!({"kind": "selected_unit", "roots": ["zero"]});
    u2["audit"]["canonicalRoot"] = json!("Trusted.Framework.UnitMirEnvelopeTheorem");
    let mut e1 = e2.clone();
    e1["correspondence_provenance"] = clean["correspondence_provenance"].clone();
    e1["assumptions"] = json!(["experimental pointer-free MIR semantics"]);
    e1["audit"]["mirProfileVersion"] = json!(1);
    for (t, v) in [("c2", &c2), ("e2", &e2), ("u2", &u2), ("e1", &e1)] {
        let o = go(v, &["--unknown-fields", "deny"]);
        assert!(o.status.code() == Some(0) && o.stderr.is_empty(), "{t}");
    }

    // Legacy v2 and MirEnvelope invariant violations fail closed with text.
    let b = |base: &Value, n: &str, f: fn(&mut Value)| {
        let mut r = base.clone();
        f(&mut r);
        let o = go(&r, &["--passive"]);
        let out = String::from_utf8_lossy(&o.stdout);
        assert!(o.status.code() == Some(1) && out.contains(n), "{n}: {out}");
    };
    b(&c2, "mismatches scope", |r| {
        r["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheoremV2")
    });
    b(&c2, "pointer-free", |r| {
        r["assumptions"] = json!([
            "experimental Profile v2 MIR semantics: x",
            "experimental pointer-free MIR semantics"
        ])
    });
    b(&c2, "audit.mirProfileVersion", |r| r["audit"]["mirProfileVersion"] = json!(2));
    b(&c2, "spec_closure_sha256", |r| r["spec_closure_sha256"] = json!("b".repeat(64)));
    b(&c2, "specificationUserDecls", |r| r["audit"]["specificationUserDecls"] = json!([]));
    b(&e1, "must omit `applicable: false`", |r| {
        r["correspondence_provenance"] = json!({"applicable": false, "reason": "v2"})
    });
    b(&e2, "mirProfileVersion", |r| r["audit"]["mirProfileVersion"] = json!(3));
    b(&e2, "spec_closure_sha256", |r| {
        drop(r.as_object_mut().unwrap().remove("spec_closure_sha256"))
    });
    b(&e2, "refinement", |r| r["candidate_features"] = json!(["mir_semantics"]));
    b(&e2, "vacuity_check_truncated", |r| {
        let w = json!([{"code": "vacuity_check_truncated", "declaration": "Spec.zero", "message": "t"}]);
        (r["spec_warnings"], r["audit"]["specWarnings"]) = (w.clone(), w);
    });
    b(&e2, "Profile v2 `assumptions`", |r| {
        r["assumptions"] = json!(["faithful pinned compiler capture"])
    });
    b(&e2, "audit.specWarnings", |r| {
        drop(r["audit"].as_object_mut().unwrap().remove("specWarnings"))
    });
    b(&e2, "refutations", |r| r["audit"]["specificationEnvelope"]["refutations"] = json!(["ub"]));
    b(&e2, "specificationEnvelope", |r| {
        drop(r["audit"].as_object_mut().unwrap().remove("specificationEnvelope"))
    });
    // Envelope fields render across formats and `spec_closure_sha256` diffs.
    for (f, s) in [
        ("human", "law_heads=[Eq(Nat), And], step_bounds=false\n"),
        ("ledger", "envelope.law_heads=Eq:Nat,And\n"),
        ("markdown", "| Specification Envelope |"),
    ] {
        let o = go(&e2, &["--format", f]);
        assert_eq!(o.status.code(), Some(0), "{f}");
        assert!(String::from_utf8_lossy(&o.stdout).contains(s));
    }
    let mut eb = e2.clone();
    eb["spec_closure_sha256"] = json!("c".repeat(64));
    let ep_b = tmp.path().join("env_b.json");
    fs::write(&ep_b, serde_json::to_vec(&eb).unwrap()).unwrap();
    let d = run_inspect(&["--diff", ps, ep_b.to_str().unwrap(), "--no-regressions"], None);
    assert_eq!(d.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&d.stdout).contains("spec_closure_sha256"));

    // Retained `spec-surface.golden.json` verifies under `--verify-artifacts`.
    let spec_sha = sha256_hex(&fs::read(art.join("authored/Spec.lean")).unwrap());
    let g = format!(
        r#"{{"root_spec_module":{{"module":"Spec","sha256":"{spec_sha}","trailing_newline":true,"lines":["-- stub spec"]}},"imported_spec_modules":{{}},"user_declarations":{},"envelope_summary":{}}}"#,
        e2["audit"]["specificationUserDecls"], e2["audit"]["specificationEnvelope"]
    );
    let r = br#"{"schema_version":1,"proof":{"spec_closure":"spec-surface.golden.json"}}"#;
    let r_sha = sha256_hex(r);
    fs::write(art.join("request.json"), r).unwrap();
    fs::write(art.join("spec-surface.golden.json"), &g).unwrap();
    fs::write(art.join("authored/spec-surface.golden.json"), &g).unwrap();
    (e2["request_sha256"], e2["audit"]["bindings"]["requestSha256"]) = (json!(r_sha), json!(r_sha));
    e2["spec_closure_sha256"] = json!(sha256_hex(g.as_bytes()));
    fs::write(art.join("result.json"), serde_json::to_vec(&e2).unwrap()).unwrap();
    let art_s = art.to_str().unwrap();
    let ok = go(&e2, &["--verify-artifacts", art_s, "--require-exact-artifacts"]);
    assert_eq!(ok.status.code(), Some(0));
    fs::write(art.join("spec-surface.golden.json"), b"{}").unwrap();
    let ab = go(&e2, &["--verify-artifacts", art_s]);
    assert_eq!(ab.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&ab.stdout).contains("SHA-256 mismatch"));
}
