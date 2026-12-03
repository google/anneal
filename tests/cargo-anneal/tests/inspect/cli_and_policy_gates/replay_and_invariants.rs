// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Envelope invariants, multi-kernel replay, and model-system relation gates.

use super::super::*;

pub(super) fn envelope_replay_and_model_relation(tmp: &Path) {
    // Envelope invariant violation: replayedDeclarations == 0 exits 1.
    let (mut zero_decls, ..) = sample_receipt_bundle(&tmp.join("art_zero_decls"));
    zero_decls["audit"]["replayedDeclarations"] = json!(0);
    let zero_decls_path = tmp.join("zero_decls.json");
    fs::write(&zero_decls_path, serde_json::to_vec(&zero_decls).unwrap()).unwrap();
    assert_eq!(run_inspect(&[zero_decls_path.to_str().unwrap()], None).status.code(), Some(1));

    // Multi-kernel replay policy fails closed on 0 passing kernels even under
    // bare default `--check`, and on blank/duplicate kernel names.
    let (mut empty_kernels, ..) = sample_receipt_bundle(&tmp.join("art_empty_k"));
    let empty_audit = empty_kernels["audit"].as_object_mut().unwrap();
    empty_audit.remove("auditMode");
    empty_audit.remove("kernelsSkipped");
    empty_audit.remove("paranoidQuorum");
    empty_audit.insert("kernelsPassed".into(), json!([]));
    let empty_k_path = tmp.join("empty_k.json");
    fs::write(&empty_k_path, serde_json::to_vec(&empty_kernels).unwrap()).unwrap();
    assert_eq!(run_inspect(&[empty_k_path.to_str().unwrap()], None).status.code(), Some(1));
    assert_eq!(
        run_inspect(&[empty_k_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(0)
    );
    assert_eq!(
        run_inspect(&[empty_k_path.to_str().unwrap(), "--require-kernel-replay", "1"], None)
            .status
            .code(),
        Some(1)
    );

    let (mut skipped_only, ..) = sample_receipt_bundle(&tmp.join("art_skip_k"));
    let skip_audit = skipped_only["audit"].as_object_mut().unwrap();
    skip_audit.remove("kernelsPassed");
    skip_audit.insert("auditMode".into(), json!("strict"));
    skip_audit.insert("kernelsSkipped".into(), json!(["lean4"]));
    let skip_k_path = tmp.join("skip_k.json");
    fs::write(&skip_k_path, serde_json::to_vec(&skipped_only).unwrap()).unwrap();
    assert_eq!(run_inspect(&[skip_k_path.to_str().unwrap()], None).status.code(), Some(1));
    assert_eq!(
        run_inspect(&[skip_k_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(0)
    );
    assert_eq!(
        run_inspect(&[skip_k_path.to_str().unwrap(), "--require-kernel-replay", "1"], None)
            .status
            .code(),
        Some(1)
    );

    // `embedding` must not license `general_hyper`.
    let (mut bad_emb, ..) = sample_receipt_bundle(&tmp.join("art_bad_emb"));
    bad_emb["model_system_relation"] = json!({
        "kind": "embedding",
        "direction": "bidirectional",
        "licensed_claim_shapes": ["general_hyper"]
    });
    let bad_emb_path = tmp.join("bad_emb.json");
    fs::write(&bad_emb_path, serde_json::to_vec(&bad_emb).unwrap()).unwrap();
    let bad_emb_out = run_inspect(&[bad_emb_path.to_str().unwrap(), "--passive"], None);
    assert_eq!(bad_emb_out.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad_emb_out.stdout).contains("general_hyper"));

    let (mut blank_kernels, ..) = sample_receipt_bundle(&tmp.join("art_blank_k"));
    blank_kernels["audit"]["kernelsPassed"] = json!(["", " "]);
    let blank_k_path = tmp.join("blank_k.json");
    fs::write(&blank_k_path, serde_json::to_vec(&blank_kernels).unwrap()).unwrap();
    assert_eq!(
        run_inspect(&[blank_k_path.to_str().unwrap(), "--require-kernel-replay", "2"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(
        run_inspect(&[blank_k_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(1)
    );

    let (mut dup_kernels, ..) = sample_receipt_bundle(&tmp.join("art_dup_k"));
    dup_kernels["audit"]["kernelsPassed"] = json!(["lean4", " lean4 "]);
    let dup_k_path = tmp.join("dup_k.json");
    fs::write(&dup_k_path, serde_json::to_vec(&dup_kernels).unwrap()).unwrap();
    assert_eq!(
        run_inspect(&[dup_k_path.to_str().unwrap(), "--require-kernel-replay", "2"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(
        run_inspect(&[dup_k_path.to_str().unwrap(), "--require-kernel-replay", "1"], None)
            .status
            .code(),
        Some(1)
    );
    assert_eq!(
        run_inspect(&[dup_k_path.to_str().unwrap(), "--passive"], None).status.code(),
        Some(1)
    );
}

fn chk(dir: &Path, name: &str, val: &Value, args: &[&str], rc: i32, pat: &str) -> Output {
    let p = dir.join(name);
    fs::write(&p, serde_json::to_vec(val).unwrap()).unwrap();
    let mut full = vec![p.to_str().unwrap()];
    full.extend_from_slice(args);
    let out = run_inspect(&full, None);
    assert_eq!(out.status.code(), Some(rc), "{name}: {out:?}");
    let s =
        format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(s.contains(pat), "{name} missing {pat}: {s}");
    out
}

#[test]
fn ndjson_quorum_audit_and_replay_gate_invariants() {
    let tmp = tempfile::tempdir().unwrap();
    let (mut base, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let (d, h) = (tmp.path(), json!("a".repeat(64)));
    let a = base["audit"].as_object_mut().unwrap();
    a.remove("checkedAlternateProofs");
    a.insert("auditMode".into(), json!("ndjson_comparator"));
    a.insert("expectedConeDeclarations".into(), json!(5));
    a.insert("pinnedPrimitivesCount".into(), json!(39));
    a.insert("sysrootPinnedDeclarations".into(), json!(10));
    a.insert("paranoidQuorum".into(), json!(true));
    a.insert("kernelsPassed".into(), json!(["nanoda_bin", "con-ron", "con-leche", "lean4lean"]));
    let keys = "expectedConeSha256,proofNdjsonSha256,initPrimitivesSha256,sysrootPinsSha256,\
                leanexportSha256,nanodaBinSha256,conRonSha256,conLecheSha256,lean4leanSha256";
    for k in keys.split(',') {
        a.insert(k.into(), h.clone());
    }
    let ms = "initPrimitives,targetConsts,sysrootPins,exportExpected,exportProof,rustCompare,\
              nanoda,conRon,paranoidQuorum,total";
    let tm = ms.split(',').map(|k| (k.into(), json!(1))).collect();
    a.insert("timingMs".into(), Value::Object(tm));

    let args_ok = ["--require-kernel-replay", "4", "--format", "json"];
    let ok = chk(d, "ok.json", &base, &args_ok, 0, "multi_kernel");
    let j: Value = serde_json::from_slice(&ok.stdout).unwrap();
    assert_eq!(j["profile"]["replay"]["kind"], "multi_kernel");

    let run = |f: &dyn Fn(&mut Value), args: &[&str], rc, pat| {
        let mut v = base.clone();
        f(&mut v);
        chk(d, "case.json", &v, args, rc, pat);
    };
    let rm = |v: &mut Value, k: &str| drop(v["audit"].as_object_mut().unwrap().remove(k));
    let p = &["--passive"][..];
    run(&|v| v["audit"]["pinnedPrimitivesCount"] = json!(38), p, 1, "pinnedPrimitivesCount");
    run(&|v| v["audit"]["expectedConeDeclarations"] = json!(0), p, 1, "expectedConeDeclarations");
    run(&|v| rm(v, "lean4leanSha256"), p, 1, "paranoidQuorum");
    run(&|v| rm(v, "conLecheSha256"), p, 1, "con-leche");
    let mut nq = base.clone();
    for k in ["conLecheSha256", "lean4leanSha256"] {
        rm(&mut nq, k);
    }
    nq["audit"]["paranoidQuorum"] = json!(false);
    nq["audit"]["kernelsPassed"] = json!(["nanoda_bin", "con-ron"]);
    nq["audit"]["kernelsSkipped"] = json!([{"kernel": "con-leche", "reason": "skip"}]);
    chk(d, "nq.json", &nq, p, 1, "without `paranoidQuorum`");
    let mut br = base.clone();
    br["audit"]["kernelsSkipped"] = json!([{"kernel": "con-ron", "reason": " "}]);
    chk(d, "br.json", &br, p, 1, "reason");
    let mut uk = base.clone();
    uk["audit"]["kernelsPassed"] = json!(["nanoda_bin", "con-ron", "con-leche", "lean4lean", "x"]);
    chk(d, "uk.json", &uk, p, 1, "unknown NDJSON");
    run(&|v| v["audit"]["kernelsSkipped"] = json!(["nanoda_bin"]), p, 1, "more than once");
    let mut nn = base.clone();
    nn["audit"]["kernelsPassed"] = json!(["con-ron", "con-leche", "lean4lean"]);
    chk(d, "nn.json", &nn, p, 1, "nanoda_bin");
    run(&|v| v["audit"]["paranoidQuorum"] = json!("yes"), &[], 2, "boolean");
    run(&|_| {}, &["--require-kernel-replay", "5"], 1, "below required 5");
}

#[test]
fn model_system_relation_tcb_shims_and_failure_invariants() {
    let tmp = tempfile::tempdir().unwrap();
    let (base, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let (d, h0) = (tmp.path(), "0".repeat(64));
    let c = |val: Value, pat| {
        let mut v = base.clone();
        let key = if val.get("kind").is_some() { "model_system_relation" } else { "tcb_shims" };
        v[key] = val;
        chk(d, "m.json", &v, &["--passive"], 1, pat);
    };
    let rel = |k, q: Option<&str>, dir, s: &str| json!({"kind": k, "qualifier": q, "direction": dir, "licensed_claim_shapes": [s]});
    c(rel("simulation", None, "forward", "forall_safety"), "requires `qualifier`");
    c(rel("none", None, "forward", "forall_safety"), "iff");
    c(rel("abstraction", Some("stutter"), "forward", "termination"), "termination");
    c(rel("embedding", Some("wf_stutter"), "bidirectional", "forall_safety"), "does not admit");
    c(json!([{"id":"s1","kind":"capture_driver","sha256":h0,"status":"tested"}]), "capture_binary");
    let s2 = json!({"id":"s1","kind":"rustc_pass_shim","commit":"a","status":"tested"});
    c(json!([s2, s2]), "duplicate tcb_shims id");
    c(json!([{"id":"s1","kind":"rustc_pass_shim","status":"assumed"}]), "commit");

    let mut nr = base.clone();
    nr["audit"]["replay"] = json!(false);
    chk(d, "nr.json", &nr, &["--passive"], 1, "replay=true");
    let mut bb = base;
    bb["audit"]["bindings"]["requestSha256"] = json!(h0);
    chk(d, "bb.json", &bb, &["--passive"], 1, "audit.bindings");

    let fail_ok = json!({"schema_version":3,"status":"proof_failed","taint_reasons":[],"elaboration_sandbox":"linux_bwrap","phase":"audit","reason":"heartbeat_limit_exceeded","detail":"limit"});
    let po = chk(d, "fo.json", &fail_ok, &["--passive", "--format", "json"], 0, "not_reached");
    let pj: Value = serde_json::from_slice(&po.stdout).unwrap();
    let tup = (&pj["profile"]["scope"]["kind"], &pj["profile"]["containment"]["kind"]);
    assert_eq!(tup, (&json!("failed"), &json!("sandboxed")));
    chk(d, "fc.json", &fail_ok, &[], 1, "did not succeed");
    let mut f_br = fail_ok.clone();
    f_br["status"] = json!("unsupported");
    chk(d, "fbr.json", &f_br, &["--passive"], 1, "only valid");
    let mut f_bs = fail_ok;
    f_bs["elaboration_sandbox"] = json!("none");
    chk(d, "fbs.json", &f_bs, &["--passive"], 1, "unsandboxed_elaboration");
}

#[test]
fn strict_json_caps_escaped_pointers_and_diff_gates() {
    let tmp = tempfile::tempdir().unwrap();
    let (mut head, ..) = sample_receipt_bundle(&tmp.path().join("art"));
    let bp = tmp.path().join("base.json");
    let bs_bytes = serde_json::to_vec(&head).unwrap();
    fs::write(&bp, &bs_bytes).unwrap();

    let e2 = |a: &[&str], i, pat: &str| {
        let o = run_inspect(a, i);
        assert_eq!(o.status.code(), Some(2));
        assert!(String::from_utf8_lossy(&o.stderr).contains(pat));
    };
    e2(&["--max-receipt-bytes", "0"], None, "at least 1");
    e2(&["--max-receipt-bytes", "1073741825"], None, "ceiling");
    e2(&[bp.to_str().unwrap(), "--max-receipt-bytes", "100"], None, "--max-receipt-bytes");
    e2(&["-", "--max-receipt-bytes", "100"], Some(&bs_bytes), "100-byte limit");
    let deep = format!("{}1{}", "{\"a\":".repeat(70), "}".repeat(70));
    e2(&["-"], Some(deep.as_bytes()), "depth");
    e2(&["-"], Some(br#"{"schema_version":3} []"#), "trailing");

    head["a/b~c"] = json!(1);
    let hp = tmp.path().join("head.json");
    fs::write(&hp, serde_json::to_vec(&head).unwrap()).unwrap();
    let (bs, hs) = (bp.to_str().unwrap(), hp.to_str().unwrap());
    e2(&[hs, "--unknown-fields", "deny"], None, "/a~1b~0c");
    assert_eq!(run_inspect(&["--diff", bs, hs], None).status.code(), Some(1));
    assert_eq!(run_inspect(&["--diff", bs, hs, "--passive"], None).status.code(), Some(0));
    e2(&["--diff", bs, hs, "--unknown-fields", "deny"], None, "/a~1b~0c");

    head.as_object_mut().unwrap().remove("a/b~c");
    head["status"] = json!("tainted_crate_verified");
    head["taint_reasons"] = json!(["unsandboxed_elaboration"]);
    head["elaboration_sandbox"] = json!("none");
    head["deferred"] = json!(["hostile Lean elaborator effects"]);
    let tp = tmp.path().join("tainted.json");
    fs::write(&tp, serde_json::to_vec(&head).unwrap()).unwrap();
    let nr = run_inspect(&["--diff", bs, tp.to_str().unwrap(), "--no-regressions"], None);
    assert_eq!(nr.status.code(), Some(1), "{nr:?}");
}

#[test]
fn cli_enforces_configuration_replay_excluded_traits_sources_and_structural_fields() {
    let tmp = tempfile::tempdir().unwrap();
    let d = tmp.path();
    let (base, ..) = sample_receipt_bundle(&d.join("art"));
    let base_path = d.join("base.json");
    fs::write(&base_path, serde_json::to_vec(&base).unwrap()).unwrap();
    let bs = base_path.to_str().unwrap();

    // 1. Spoofed `mir_preserve_ub: false` and smuggled `cfg` fail under
    //    `--unknown-fields=deny`.
    let mut bad_ub = base.clone();
    bad_ub["configuration"]["mir_preserve_ub"] = json!(false);
    chk(d, "bad_ub.json", &bad_ub, &["--unknown-fields", "deny"], 1, "mir_preserve_ub");

    let mut smuggled_cfg = base.clone();
    smuggled_cfg["configuration"]["cfg"] = json!({"smuggled": true});
    chk(
        d,
        "smuggled_cfg.json",
        &smuggled_cfg,
        &["--unknown-fields", "deny"],
        2,
        "/configuration/cfg",
    );

    // 2. `--cfg` and `env` compilation changes fail `--diff` with
    //    `--no-regressions` and `--require-unchanged-specs`.
    let mut cfg_head = base.clone();
    cfg_head["configuration"]["cfg"] = json!(["feature=\"stub\""]);
    cfg_head["configuration"]["env"] = json!({"MODE": "stub"});
    let cfg_head_path = d.join("cfg_head.json");
    fs::write(&cfg_head_path, serde_json::to_vec(&cfg_head).unwrap()).unwrap();
    let cfg_diff = run_inspect(
        &[
            "--diff",
            bs,
            cfg_head_path.to_str().unwrap(),
            "--no-regressions",
            "--require-unchanged-specs",
            "--format",
            "json",
        ],
        None,
    );
    assert_eq!(cfg_diff.status.code(), Some(1), "{cfg_diff:?}");
    let cfg_diff_json: Value = serde_json::from_slice(&cfg_diff.stdout).unwrap();
    assert_eq!(cfg_diff_json["has_regressions"], json!(true));
    for field in ["configuration.cfg", "configuration.env"] {
        assert!(
            cfg_diff_json["changes"]
                .as_array()
                .unwrap()
                .iter()
                .any(|c| c["field"] == field && c["tier"] == "tier_a"),
            "missing Tier A `{field}`: {cfg_diff_json}"
        );
    }

    // 3. Spoofed `auditMode: "paranoid"` with fabricated kernels fails
    //    `--require-kernel-replay 4`, and replacing `ndjson_comparator`
    //    (with recorded kernel digests) with digest-less `paranoid` fails
    //    `--diff --no-regressions`.
    let mut spoof_para = base.clone();
    spoof_para["audit"]["auditMode"] = json!("paranoid");
    spoof_para["audit"]["kernelsPassed"] = json!(["fake1", "fake2", "fake3", "fake4"]);
    spoof_para["audit"]["kernelsSkipped"] = json!(["fake1"]);
    spoof_para["audit"]["paranoidQuorum"] = json!(true);
    chk(
        d,
        "spoof_para.json",
        &spoof_para,
        &["--unknown-fields", "deny", "--require-kernel-replay", "4"],
        1,
        "unknown audit kernel",
    );

    let mut ndjson_base = base.clone();
    let h = json!("a".repeat(64));
    let na = ndjson_base["audit"].as_object_mut().unwrap();
    na.insert("auditMode".into(), json!("ndjson_comparator"));
    na.insert("expectedConeDeclarations".into(), json!(5));
    na.insert("pinnedPrimitivesCount".into(), json!(39));
    na.insert("sysrootPinnedDeclarations".into(), json!(10));
    na.insert("paranoidQuorum".into(), json!(false));
    na.insert("kernelsPassed".into(), json!(["con-ron"]));
    na.insert("specWarnings".into(), json!([]));
    for k in [
        "expectedConeSha256",
        "proofNdjsonSha256",
        "initPrimitivesSha256",
        "sysrootPinsSha256",
        "leanexportSha256",
        "nanodaBinSha256",
        "conRonSha256",
    ] {
        na.insert(k.into(), h.clone());
    }
    let tm = "initPrimitives,targetConsts,sysrootPins,exportExpected,exportProof,rustCompare,\
              nanoda,conRon,paranoidQuorum,total"
        .split(',')
        .map(|k| (k.into(), json!(1)))
        .collect();
    na.insert("timingMs".into(), Value::Object(tm));
    let ndjson_path = d.join("ndjson_base.json");
    fs::write(&ndjson_path, serde_json::to_vec(&ndjson_base).unwrap()).unwrap();

    let mut digestless_para = base.clone();
    digestless_para["audit"]["auditMode"] = json!("paranoid");
    digestless_para["audit"]["kernelsPassed"] = json!(["con-ron", "nanoda"]);
    digestless_para["audit"]["paranoidQuorum"] = json!(true);
    let para_path = d.join("digestless_para.json");
    fs::write(&para_path, serde_json::to_vec(&digestless_para).unwrap()).unwrap();
    let mode_diff = run_inspect(
        &[
            "--diff",
            ndjson_path.to_str().unwrap(),
            para_path.to_str().unwrap(),
            "--unknown-fields",
            "deny",
            "--no-regressions",
        ],
        None,
    );
    assert_eq!(mode_diff.status.code(), Some(1), "{mode_diff:?}");
    assert!(
        String::from_utf8_lossy(&mode_diff.stdout).contains("audit.auditMode"),
        "{mode_diff:?}"
    );

    // 4. Valid `--exclude-trait core::fmt::Debug` receipt passes default
    //    `inspect --unknown-fields=deny`, surfaces exclusions in profile JSON,
    //    and fails `--require-crate-scope`.
    let mut excl = base.clone();
    excl["scope"]["excluded_traits"] = json!(["core::fmt::Debug"]);
    let excl_item = json!({
        "def_id": 2,
        "path": "<E as core::fmt::Debug>::fmt",
        "kind": "AssocFn",
        "has_body": true,
        "selected": false,
        "required": true,
        "excluded_by": "core::fmt::Debug"
    });
    excl["census"].as_array_mut().unwrap().push(excl_item.clone());
    excl["excluded_items"] = json!([excl_item]);
    excl["assumptions"]
        .as_array_mut()
        .unwrap()
        .push(json!("trait impls excluded via --exclude-trait (core::fmt::Debug) are unverified"));
    let excl_out = chk(
        d,
        "excl.json",
        &excl,
        &["--unknown-fields", "deny", "--format", "json"],
        0,
        "core::fmt::Debug",
    );
    let excl_json: Value = serde_json::from_slice(&excl_out.stdout).unwrap();
    assert_eq!(excl_json["profile"]["scope"]["excluded_traits"], json!(["core::fmt::Debug"]));
    assert_eq!(excl_json["profile"]["scope"]["excluded_items"], json!(1));
    chk(d, "excl_gate.json", &excl, &["--require-crate-scope"], 1, "excludes trait(s)");

    // Explicit `null` for `scope.excluded_traits` (crate or selected_unit) or
    // `excluded_items` fails operationally (exit 2).
    let mut null_excl_traits = base.clone();
    null_excl_traits["scope"]["excluded_traits"] = Value::Null;
    chk(
        d,
        "null_excl_traits.json",
        &null_excl_traits,
        &["--unknown-fields", "deny"],
        2,
        "/scope/excluded_traits",
    );
    let mut null_unit_excl = base.clone();
    null_unit_excl["status"] = json!("selected_unit_verified");
    null_unit_excl["scope"] =
        json!({"kind": "selected_unit", "roots": ["demo::zero"], "excluded_traits": Value::Null});
    null_unit_excl["audit"]["canonicalRoot"] = json!("Trusted.MirSemantics.UnitTheorem");
    chk(
        d,
        "null_unit_excl.json",
        &null_unit_excl,
        &["--unknown-fields", "deny"],
        2,
        "/scope/excluded_traits",
    );
    let mut null_excl_items = base.clone();
    null_excl_items["excluded_items"] = Value::Null;
    chk(
        d,
        "null_excl_items.json",
        &null_excl_items,
        &["--unknown-fields", "deny"],
        2,
        "/excluded_items",
    );
    let mut null_paranoid_quorum = base.clone();
    null_paranoid_quorum["audit"]["paranoidQuorum"] = Value::Null;
    chk(
        d,
        "null_paranoid_quorum.json",
        &null_paranoid_quorum,
        &["--unknown-fields", "deny"],
        2,
        "/audit/paranoidQuorum",
    );

    // 5. Omitted or empty `audit.sources` fails invariant checks (exit 1), and
    //    explicit `"audit.sources": null` fails operationally (exit 2).
    let mut omitted_sources = base.clone();
    omitted_sources["audit"].as_object_mut().unwrap().remove("sources");
    chk(
        d,
        "omitted_sources.json",
        &omitted_sources,
        &["--unknown-fields", "deny"],
        1,
        "`audit.sources` is missing",
    );
    let mut empty_sources = base.clone();
    empty_sources["audit"]["sources"] = json!([]);
    chk(
        d,
        "empty_sources.json",
        &empty_sources,
        &["--unknown-fields", "deny"],
        1,
        "contains no `specification` module",
    );
    let mut null_sources = base.clone();
    null_sources["audit"]["sources"] = Value::Null;
    chk(d, "null_sources.json", &null_sources, &["--unknown-fields", "deny"], 2, "/audit/sources");

    // 6. Smuggled keys inside `audit.graph` or `audit.moduleIdentities` fail
    //    under `--unknown-fields=deny`.
    let mut smuggled_graph = base;
    smuggled_graph["audit"]["graph"] = json!({
        "Captured": [{
            "module": "Init.Prelude",
            "importAll": false,
            "isExported": true,
            "isMeta": false,
            "smuggled": true
        }]
    });
    chk(
        d,
        "smuggled_graph.json",
        &smuggled_graph,
        &["--unknown-fields", "deny"],
        2,
        "/audit/graph/Captured/0/smuggled",
    );
}
