// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

use super::*;

fn patch(dst: &mut Value, src: Value) {
    let obj = dst.as_object_mut().unwrap();
    for (k, v) in src.as_object().unwrap() {
        if v.is_null() {
            obj.remove(k);
        } else {
            obj.insert(k.clone(), v.clone());
        }
    }
}

fn wjson(p: &Path, v: &Value) {
    fs::write(p, serde_json::to_vec(v).unwrap()).unwrap();
}

fn chk(args: &[&str], rc: i32, needle: &str) {
    let out = run_inspect(args, None);
    let o = String::from_utf8_lossy(&out.stdout);
    let e = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.code() == Some(rc) && (o.contains(needle) || e.contains(needle)),
        "{args:?}: {o}{e}"
    );
}

fn inspect_va(receipt: &Path, art: &str, exact: bool, rc: i32, needle: &str) {
    let r = receipt.to_str().unwrap();
    let m = if exact { "--require-exact-artifacts" } else { "--passive" };
    chk(&[r, "--verify-artifacts", art, "--unknown-fields", "deny", m], rc, needle);
}

fn comp_golden_json(module: &str, lines: &[&str], nl: bool) -> (Value, String) {
    let mut r = lines.join("\n");
    if nl {
        r.push('\n');
    }
    let sha = sha256_hex(r.as_bytes());
    let v = json!({"module": module, "sha256": sha, "lines": lines, "trailing_newline": nl});
    (v, sha)
}

fn bad_req(p_sc: Option<&str>, srcs: Option<Value>) -> Value {
    let Some(s) = p_sc else {
        return json!({"schema_version": 1});
    };
    let mut p = serde_json::Map::from_iter([
        ("source_root".into(), json!("authored")),
        ("spec_closure".into(), json!(s)),
    ]);
    if let Some(v) = srcs {
        p.insert("sources".into(), v);
    }
    json!({"schema_version": 1, "proof": Value::Object(p)})
}

struct EnvFixture {
    _tmp: tempfile::TempDir,
    art: PathBuf,
    receipt_p: PathBuf,
    v1_prov: Value,
    base_rec: Value,
    base_req: Value,
    base_spec: Value,
    base_aux: Value,
}

impl EnvFixture {
    fn new() -> Self {
        let tmp = tempfile::tempdir().unwrap();
        let art = tmp.path().join("art");
        let (mut rec, ..) = sample_receipt_bundle(&art);
        let v1_prov = rec["correspondence_provenance"].clone();
        let (sl, al) =
            (["prelude", "def Spec.ok : Nat := 0"], ["prelude", "def Aux.help : Nat := 1"]);
        let wr = |n, ls: &[&str; 2]| {
            let b = format!("{}\n", ls.join("\n")).into_bytes();
            fs::write(art.join(format!("authored/{n}.lean")), &b).unwrap();
            sha256_hex(&b)
        };
        let (spec_sha, aux_sha) = (wr("Spec", &sl), wr("Aux", &al));
        let (aux_g, aux_g_sha) = comp_golden_json("Aux", &al, true);
        let (root_g, _) = comp_golden_json("Spec", &sl, true);
        let imp = json!({"Aux": {"sha256": aux_g_sha, "source_path": "Aux.lean",
            "golden_path": "Aux.spec-surface.golden.json"}});
        let ent = json!({"identity": "rust-path-v1::zero", "is_unsafe": false,
            "terminates": true, "no_unwind": true, "no_abort": true, "require_inhabited": true});
        let env = json!({"entries": [ent], "stubs": [], "refutations": [],
            "claim_shapes": ["forallSafety"], "gaps": ["unbridgedSemantics(mir_profile_v2)"],
            "law_heads": [], "has_step_bounds": false});
        let udecls = json!([{"module": "Spec", "name": "Spec.ok", "kind": "def"}]);
        let spec_g = json!({"root_spec_module": root_g, "imported_spec_modules": imp,
            "user_declarations": udecls, "envelope_summary": env});
        let sc_b = serde_json::to_vec_pretty(&spec_g).unwrap();
        let sc_sha = sha256_hex(&sc_b);
        fs::write(art.join("spec-surface.golden.json"), &sc_b).unwrap();
        fs::write(art.join("authored/spec-surface.golden.json"), &sc_b).unwrap();
        wjson(&art.join("authored/Aux.spec-surface.golden.json"), &aux_g);

        let sp = |m, p| json!({"role": "specification", "module": m, "path": p});
        let sc = "spec-surface.golden.json";
        let srcs = json!([sp("Spec", "Spec.lean"), sp("Aux", "Aux.lean")]);
        let req = bad_req(Some(sc), Some(srcs));
        let req_b = serde_json::to_vec(&req).unwrap();
        fs::write(art.join("request.json"), &req_b).unwrap();
        let req_sha = sha256_hex(&req_b);
        let man_b = serde_json::to_vec_pretty(&[("Spec", &spec_sha), ("Aux", &aux_sha)]).unwrap();
        let spec_man = sha256_hex(&man_b);
        let m_as = "experimental Profile v2 MIR semantics: bounded caller memory";
        let p_rec = json!({
            "status": "crate_verified", "experimental": true,
            "candidate_features": ["refinement"], "request_sha256": req_sha,
            "specification_manifest_sha256": spec_man, "spec_closure_sha256": sc_sha,
            "assumptions": [m_as],
            "correspondence_provenance": {"applicable": false, "reason": "Profile v2"}
        });
        patch(&mut rec, p_rec);
        let root_n = "Trusted.Framework.CrateMirEnvelopeTheorem";
        let p_aud = json!({
            "canonicalRoot": root_n, "mirProfileVersion": 2, "specWarnings": [],
            "modelClosure": [{"name": root_n, "module": "Trusted.MirSemantics"}],
            "specificationUserDecls": spec_g["user_declarations"],
            "specificationEnvelope": spec_g["envelope_summary"]
        });
        patch(&mut rec["audit"], p_aud);
        rec["audit"]["bindings"]["requestSha256"] = json!(req_sha);
        rec["audit"]["bindings"]["specificationManifestSha256"] = json!(spec_man);
        rec["audit"]["sources"][2]["sourceSha256"] = json!(spec_sha);
        let aux_src = json!({"module": "Aux", "role": "specification", "sourceSha256": aux_sha});
        rec["audit"]["sources"].as_array_mut().unwrap().push(aux_src);

        let receipt_p = tmp.path().join("env.json");
        wjson(&art.join("result.json"), &rec);
        wjson(&receipt_p, &rec);
        let (base_rec, base_req, base_spec, base_aux) = (rec, req, spec_g, aux_g);
        Self { _tmp: tmp, art, receipt_p, v1_prov, base_rec, base_req, base_spec, base_aux }
    }

    fn va(&self, exact: bool, rc: i32, pat: &str) {
        inspect_va(&self.receipt_p, self.art.to_str().unwrap(), exact, rc, pat);
    }

    fn reset(&self) {
        self.update_sc(&self.base_spec);
        wjson(&self.art.join("request.json"), &self.base_req);
        wjson(&self.art.join("authored/Aux.spec-surface.golden.json"), &self.base_aux);
    }

    fn update_sc(&self, spec_g: &Value) {
        let sc = serde_json::to_vec_pretty(spec_g).unwrap();
        fs::write(self.art.join("spec-surface.golden.json"), &sc).unwrap();
        fs::write(self.art.join("authored/spec-surface.golden.json"), &sc).unwrap();
        let mut rec = self.base_rec.clone();
        rec["spec_closure_sha256"] = json!(sha256_hex(&sc));
        wjson(&self.receipt_p, &rec);
        wjson(&self.art.join("result.json"), &rec);
    }
}

#[test]
fn artifact_root_normalization_path_safety_result_json_and_proof_roles() {
    let tmp = tempfile::tempdir().unwrap();
    let art = tmp.path().join("art");
    let (mut clean, ..) = sample_receipt_bundle(&art);
    fs::create_dir_all(art.join("anneal/theory/Anneal")).unwrap();
    let (th_bytes, pf_bytes) = (b"-- theory proof\n", b"-- stub proof\n");
    fs::write(art.join("anneal/theory/Anneal/Demo.lean"), th_bytes).unwrap();
    let th_e =
        json!({"module": "Anneal.Demo", "role": "proof", "sourceSha256": sha256_hex(th_bytes)});
    clean["audit"]["sources"].as_array_mut().unwrap().push(th_e);
    let rp = tmp.path().join("clean.json");
    wjson(&art.join("result.json"), &clean);
    wjson(&rp, &clean);

    // Baseline passes with trailing `/` via `normalize_artifact_root`.
    let art_slash = format!("{}/", art.display());
    let va = |ex, rc, pat| inspect_va(&rp, &art_slash, ex, rc, pat);
    va(true, 0, "crate_verified");

    // Trailing `.` / `..`, missing dir, and non-dir root fail with exit 2.
    let (base, td) = (art.to_str().unwrap(), tmp.path().to_str().unwrap());
    fs::write(tmp.path().join("file_root"), b"x").unwrap();
    for (root, pat) in [
        (format!("{base}/."), "concrete non-dot directory path"),
        (format!("{base}/.."), "concrete non-dot directory path"),
        (format!("{td}/missing"), "cannot inspect artifacts dir"),
        (format!("{td}/file_root"), "non-symlink directory"),
    ] {
        inspect_va(&rp, &root, false, 2, pat);
    }

    // Tampering theory proof module `Anneal.Demo` is caught.
    fs::write(art.join("anneal/theory/Anneal/Demo.lean"), b"-- modified").unwrap();
    va(false, 1, "Anneal/Demo.lean` SHA-256 mismatch");
    fs::write(art.join("anneal/theory/Anneal/Demo.lean"), th_bytes).unwrap();

    // Unsafe `sources` relative paths reject `..`, backslash, and NUL.
    let ua = "unsafe artifact relative path";
    for (bad_rel, pat) in [("../x.rs", ua), ("sub\\x.rs", ua), ("a\0b.rs", "NUL")] {
        let mut bad = clean.clone();
        bad["sources"][0]["relative_path"] = json!(bad_rel);
        wjson(&rp, &bad);
        va(false, 1, pat);
    }

    // Bad Lean module name in `audit.sources` fails module validation.
    let mut bad_mod = clean.clone();
    bad_mod["audit"]["sources"][3]["module"] = json!("Proof..Bad");
    wjson(&rp, &bad_mod);
    va(false, 1, "not a valid Lean module name");

    // `artifacts` field mismatch & `result.json` carrying `artifacts` fail.
    let mut rec_art = clean.clone();
    rec_art["artifacts"] = json!(base);
    wjson(&art.join("result.json"), &rec_art);
    rec_art["artifacts"] = json!("/different/artifacts/dir");
    wjson(&rp, &rec_art);
    va(true, 1, "result.json` SHA-256 mismatch");

    // Failure receipt with tampered `result.json` fails `--verify-artifacts`.
    let fail = json!({"schema_version": 3, "status": "tool_failed", "taint_reasons": [],
        "phase": "p", "detail": "d"});
    wjson(&rp, &fail);
    fs::write(art.join("result.json"), b"{}").unwrap();
    va(false, 1, "result.json` SHA-256 mismatch");

    // Directory masquerading as leaf file fails regular-file check.
    wjson(&rp, &clean);
    wjson(&art.join("result.json"), &clean);
    fs::remove_file(art.join("authored/Proof.lean")).unwrap();
    fs::create_dir(art.join("authored/Proof.lean")).unwrap();
    va(false, 1, "must be a regular file");
    fs::remove_dir(art.join("authored/Proof.lean")).unwrap();
    fs::write(art.join("authored/Proof.lean"), pf_bytes).unwrap();

    // Ledger diff and Unix symlink edges (`emit_output`, leaf file, root).
    let (rs, led_p) = (rp.to_str().unwrap(), tmp.path().join("l.txt"));
    fs::write(&led_p, "old\n").unwrap();
    let l_args = [rs, "--passive", "--compare-ledger", led_p.to_str().unwrap()];
    chk(&l_args, 1, "rendered ledger differs");
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let out_src = tmp.path().join("out_lib.rs");
        fs::write(&out_src, b"pub fn zero() -> u32 { 0 }\n").unwrap();
        let lib_rs = art.join("rust/src/lib.rs");
        fs::remove_file(&lib_rs).unwrap();
        symlink(&out_src, &lib_rs).unwrap();
        va(false, 1, "rust/src/lib.rs` check failed");
        fs::remove_file(&lib_rs).unwrap();
        fs::write(&lib_rs, b"pub fn zero() -> u32 { 0 }\n").unwrap();

        let sym_root = tmp.path().join("sym_art");
        symlink(&art, &sym_root).unwrap();
        let sym_s = format!("{}/", sym_root.display());
        inspect_va(&rp, &sym_s, false, 2, "non-symlink directory");

        let out_p = tmp.path().join("o.txt");
        symlink(&out_src, &out_p).unwrap();
        let o_args = [rs, "--passive", "--output", out_p.to_str().unwrap()];
        chk(&o_args, 2, "refusing symlink");
    }
}

#[test]
fn retained_spec_closure_and_companion_golden_edges() {
    let fx = EnvFixture::new();

    // Baseline envelope bundle with companion passes strict exact check.
    fx.va(true, 0, "crate_verified");

    // Non-envelope bundle rejects stray `spec-surface.golden.json` when exact.
    let mut non_env = fx.base_rec.clone();
    let ne_p = json!({"spec_closure_sha256": null, "candidate_features": null,
        "experimental": false, "assumptions": ["Rust MIR semantics"],
        "correspondence_provenance": fx.v1_prov});
    patch(&mut non_env, ne_p);
    let v1_root = "Trusted.MirSemantics.CrateTheorem";
    let ne_a = json!({"mirProfileVersion": null, "specificationUserDecls": null,
        "specificationEnvelope": null, "canonicalRoot": v1_root,
        "modelClosure": [{"name": v1_root, "module": "Trusted.MirSemantics"}]});
    patch(&mut non_env["audit"], ne_a);
    wjson(&fx.receipt_p, &non_env);
    fx.va(true, 1, "unexpected `spec-surface.golden.json`");
    fx.va(false, 0, "crate_verified");
    fx.reset();

    // Invalid golden digests, newlines, and companion paths.
    let (tn, sp_k) = ("trailing_newline", "source_path");
    for (pat, is_imp, key, val) in [
        ("embedded newline", false, "lines", json!(["a\nb", "c"])),
        ("invalid sha256", false, "sha256", json!("xyz")),
        ("reconstructed source", false, tn, json!(false)),
        ("invalid source_path", true, sp_k, json!("../a.lean")),
        ("invalid golden_path", true, "golden_path", json!("a.json")),
    ] {
        let mut g = fx.base_spec.clone();
        if is_imp {
            g["imported_spec_modules"]["Aux"][key] = val;
        } else {
            g["root_spec_module"][key] = val;
        }
        fx.update_sc(&g);
        fx.va(false, 1, pat);
    }

    fx.reset();
    let aux_p = fx.art.join("authored/Aux.spec-surface.golden.json");
    let (z64, p_m, p_s) = ("0".repeat(64), "declares module `Other`", "disagrees with");
    for (k, v, pat) in [("module", json!("Other"), p_m), ("sha256", json!(z64), p_s)] {
        let mut alt = fx.base_aux.clone();
        alt[k] = v;
        wjson(&aux_p, &alt);
        fx.va(false, 1, pat);
    }

    let (rebuilt_aux, rebuilt_sha) = comp_golden_json("Aux", &["prelude", "-- altered"], true);
    let mut sg_alt = fx.base_spec.clone();
    sg_alt["imported_spec_modules"]["Aux"]["sha256"] = json!(rebuilt_sha);
    fx.update_sc(&sg_alt);
    wjson(&aux_p, &rebuilt_aux);
    fx.va(false, 1, "does not match staged specification `Aux`");

    // Corrupt companion JSON and malformed `request.json` `proof` edges.
    fx.reset();
    fs::write(&aux_p, b"{bad").unwrap();
    fx.va(false, 1, "not valid strict JSON");
    fx.reset();
    let sc = "spec-surface.golden.json";
    let sp = |m, p| json!({"role": "specification", "module": m, "path": p});
    let s1 = json!([sp("Spec", "Spec.lean"), sp("Spec", "Spec.lean")]);
    let s2 = json!([sp("Spec", "sub/./Spec.lean")]);
    let s3 = json!([sp("Spec", "Spec.lean"), sp("Aux", "Other.lean")]);
    let (e, b_sc) = (Some(json!([])), Some("../b.spec-surface.golden.json"));
    let d_sc = Some(".spec-surface.golden.json");
    for (p_sc, srcs, pat) in [
        (b_sc, e.clone(), "invalid `proof.spec_closure`"),
        (d_sc, e, "invalid `proof.spec_closure`"),
        (Some(sc), Some(s1), "repeats module `Spec`"),
        (Some(sc), Some(s2), "has invalid path `sub/./Spec.lean`"),
        (Some(sc), Some(s3), "does not match `source_path`"),
        (Some(sc), None, "omits `proof.sources` array"),
        (None, None, "missing `proof` object"),
    ] {
        let rb = serde_json::to_vec(&bad_req(p_sc, srcs)).unwrap();
        let r_sha = sha256_hex(&rb);
        fs::write(fx.art.join("request.json"), &rb).unwrap();
        let mut rec = fx.base_rec.clone();
        rec["request_sha256"] = json!(r_sha);
        rec["audit"]["bindings"]["requestSha256"] = json!(r_sha);
        wjson(&fx.receipt_p, &rec);
        wjson(&fx.art.join("result.json"), &rec);
        fx.va(true, 1, pat);
    }
}
