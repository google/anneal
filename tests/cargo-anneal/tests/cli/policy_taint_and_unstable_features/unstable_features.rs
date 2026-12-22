// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! `--allow-unstable-feature`: name validation, conflicts, taint, and
//! forwarding to capture.

use super::*;

#[path = "unstable_features/capture_forwarding.rs"]
mod capture_forwarding;
#[path = "unstable_features/flag_validation_and_taint.rs"]
mod flag_validation_and_taint;

#[test]
fn allow_unstable_feature_flag_validates_names_and_conflicts() {
    flag_validation_and_taint::allow_unstable_feature_flag_validates_names_and_conflicts();
}

#[test]
fn allow_unstable_feature_flag_marks_early_failure_receipt_tainted() {
    flag_validation_and_taint::allow_unstable_feature_flag_marks_early_failure_receipt_tainted();
}

#[test]
fn verify_forwards_allowed_unstable_features_and_authenticates_capture() {
    capture_forwarding::verify_forwards_allowed_unstable_features_and_authenticates_capture();
}

#[test]
fn allow_unstable_feature_conflicts_with_stdlib_crate_request() {
    flag_validation_and_taint::allow_unstable_feature_conflicts_with_stdlib_crate_request();
}

#[cfg(unix)]
struct PassEnv(tempfile::TempDir);

#[cfg(unix)]
impl PassEnv {
    fn new() -> Self {
        use std::{fs, os::unix::fs::PermissionsExt};
        let d = tempfile::tempdir().unwrap();
        let p = d.path();
        for sub in ["bin", "lib/lean/Init", "s"] {
            fs::create_dir_all(p.join(sub)).unwrap();
        }
        for (rel, body) in [
            ("Spec.lean", "-- spec\n"),
            ("Proof.lean", "-- proof\n"),
            ("lib.rs", "pub fn id(x: u8) -> u8 { x }\n"),
        ] {
            fs::write(p.join(rel), body).unwrap();
        }
        for m in ["", "/Coe", "/Core", "/Notation", "/Prelude", "/SizeOf", "/Tactics"] {
            fs::write(p.join(format!("lib/lean/Init{m}.olean")), b"olean\x02x").unwrap();
        }
        // Fake unpinned Lean handles admission, preflight, and audit queries.
        let py = "import json,sys\n\
            r=json.load(open(sys.argv[1]));m=r['mode']\n\
            f=['Init.Coe','Init.Core','Init.Notation','Init.Prelude','Init.SizeOf','Init.Tactics']\n\
            if m=='headers': d={'headers':[{'module':n,'imports':[],'isModule':False} for n,_ in r['sources']]}\n\
            elif m=='spec-preflight': d={'checked':[n for n,_ in r['sources']],'userDeclarations':[]}\n\
            elif m in ('sysroot-graph','resolve-imports'): d={'graph':{k:([{'module':x,'importAll':False,'isExported':True,'isMeta':False} for x in f if x!=k] if k=='Init.Core' else []) for k in f}}\n\
            elif m=='target-export': d={}\n\
            elif m=='target-audit':\n\
            \tt=r['target']\n\
            \td={'theorem':t['theoremName'],'canonicalRoot':t['canonicalRoot'],'subject':t['subjectDeclaration'],'specification':t['specificationDeclaration'],'graph':r['graph'],'expected':t['expectedDeclaration'],'axioms':['propext'],'sorryDeclarations':[],'replay':True,'exactType':True,'replayedDeclarations':12,'checkedAlternateProofs':0,'subjectClosure':[{'name':t['subjectDeclaration'],'module':'Captured'}],'modelClosure':[{'name':t['canonicalRoot'],'module':'Trusted.MirSemantics'}],'specificationClosure':[{'name':t['specificationDeclaration'],'module':'Spec'}],'specWarnings':[]}\n\
            else: raise SystemExit('bad mode:'+m)\n\
            json.dump({'ok':True,'result':d},open(sys.argv[2],'w'))";
        let dq = format!("'{}'", p.to_str().unwrap().replace('\'', "'\\''"));
        let pq = format!("'{}'", py.replace('\'', "'\\''"));
        let lean = format!(
            "#!/bin/sh\nset -eu\nd={dq}\n\
             [ \"${{1:-}}\" = --version ] && printf 'Lean (version 4.35.0)\\n' && exit 0\n\
             [ \"${{1:-}}\" = --print-prefix ] && printf '%s\\n' \"$d\" && exit 0\n\
             o='';rm=0;pv='';lt=''\n\
             while [ $# -gt 0 ]; do case \"$1\" in -o) shift;o=\"$1\";; --run) rm=1;; esac; pv=\"$lt\";lt=\"$1\";shift; done\n\
             if [ \"$rm\" -eq 1 ]; then PY=\"$(command -v python3 || printf /usr/bin/python3)\"; \"$PY\" -c {pq} \"$pv\" \"$lt\"; exit 0; fi\n\
             [ -n \"$o\" ] && printf 'olean\\002s' > \"$o\"; exit 0\n"
        );
        let cap = format!(
            "#!/bin/sh\nset -eu\nd={dq};o=''\n\
             while [ $# -gt 0 ]; do [ \"$1\" = --out-dir ] && shift && o=\"$1\"; shift; done\n\
             mkdir -p \"$o\";ex=\"$(cat \"$d/extra.json\")\"\n\
             printf '%s\\n' \"{{\\\"schema_version\\\":5,\\\"compiler\\\":{{\\\"commit\\\":\\\"f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1\\\"}},\\\"configuration\\\":{{\\\"crate_root\\\":\\\"lib.rs\\\",\\\"crate_name\\\":\\\"demo\\\",\\\"crate_type\\\":\\\"lib\\\",\\\"panic\\\":\\\"unwind\\\",\\\"overflow_checks\\\":false,\\\"target\\\":\\\"x86_64-unknown-linux-gnu\\\",\\\"edition\\\":\\\"2024\\\",\\\"cfg\\\":[],\\\"env\\\":{{}}$ex}},\\\"source_files\\\":[],\\\"census\\\":[],\\\"selected\\\":[],\\\"program\\\":{{\\\"scope\\\":{{\\\"kind\\\":\\\"selected_unit\\\",\\\"roots\\\":[\\\"id\\\"]}},\\\"bodies\\\":[]}}}}\" > \"$o/capture.json\"\n\
             printf -- '-- c\\n' > \"$o/Captured.lean\"\n\
             printf '{{\"status\":\"captured\"}}\\n'\n"
        );
        for (rel, src) in [("bin/lean", &lean), ("c", &cap)] {
            fs::write(p.join(rel), src).unwrap();
            fs::set_permissions(p.join(rel), fs::Permissions::from_mode(0o755)).unwrap();
        }
        Self(d)
    }

    fn verify(&self, route: Route, extra: &str, args: &[&str]) -> std::process::Output {
        let p = self.0.path();
        std::fs::write(p.join("extra.json"), extra).unwrap();
        let pre =
            ["verify", "--no-cache", "--allow-unpinned-lean", "--allow-unsandboxed-elaboration"];
        let tail = [
            "rustc",
            "lib.rs",
            "--crate-name",
            "demo",
            "--select",
            "id",
            "--spec-file",
            "Spec=Spec.lean",
            "--proof-file",
            "Proof=Proof.lean",
        ];
        command(route, p)
            .args(pre)
            .arg("--capture")
            .arg(p.join("c"))
            .arg("--sysroot")
            .arg(p.join("s"))
            .arg("--lean")
            .arg(p.join("bin/lean"))
            .args(args)
            .args(tail)
            .output()
            .unwrap()
    }
}

#[cfg(unix)]
#[test]
fn full_verify_and_fast_check_emit_unstable_features_receipts_and_banners() {
    let env = PassEnv::new();
    let p = env.0.path();
    let fl = [
        "--allow-unstable-feature=allocator_api,doc_cfg",
        "--allow-unstable-feature",
        "specialization,doc_cfg",
    ];
    let (all3, obs2) =
        (["allocator_api", "doc_cfg", "specialization"], ["doc_cfg", "specialization"]);
    let ex = r#", "allowed_unstable_features": ["allocator_api", "doc_cfg", "specialization"], "observed_unstable_features": ["doc_cfg", "specialization"], "incomplete_observed_unstable_features": ["specialization"]"#;
    let inc = "WARNING: the crate enables `specialization`, which rustc marks incomplete";
    let tr = ["unmodeled_unstable_features", "unpinned_lean", "unsandboxed_elaboration"];

    // Clean run omits `unstable_features` and its static assumption.
    let cln = env.verify(
        Route::Direct,
        r#", "stabilized_features_present": ["doc_alias"]"#,
        &["--format", "json"],
    );
    assert_result(&cln, 0, "", "TAINTED");
    assert!(!String::from_utf8_lossy(&cln.stderr).contains("incomplete"), "{cln:?}");
    let cv: serde_json::Value = serde_json::from_slice(&cln.stdout).unwrap();
    assert_eq!(
        (&cv["status"], &cv["taint_reasons"]),
        (&"tainted_selected_unit_verified".into(), &serde_json::json!(&tr[1..]))
    );
    assert!(cv.get("unstable_features").is_none(), "{cv}");
    assert!(
        !cv["assumptions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|v| v.as_str().is_some_and(|s| s.contains("unmodeled unstable"))),
        "{cv}"
    );
    std::fs::write(p.join("clean.json"), &cln.stdout).unwrap();

    // Tainted run populates `unstable_features`, assumption, and warning.
    let tnt = env.verify(Route::Direct, ex, &[&["--format", "json"][..], &fl].concat());
    assert_result(&tnt, 0, "", inc);
    let mut tv: serde_json::Value = serde_json::from_slice(&tnt.stdout).unwrap();
    assert_eq!(
        (&tv["status"], &tv["taint_reasons"]),
        (&"tainted_selected_unit_verified".into(), &serde_json::json!(tr))
    );
    assert_eq!(
        tv["unstable_features"],
        serde_json::json!({"allowed": all3, "observed": obs2, "incomplete_observed": ["specialization"]})
    );
    let assump = "unmodeled unstable rustc features allowed by operator (see unstable_features); non-interference with captured MIR semantics is unverified";
    assert!(
        tv["assumptions"].as_array().unwrap().iter().any(|v| v.as_str() == Some(assump)),
        "{tv}"
    );
    std::fs::write(p.join("tainted.json"), &tnt.stdout).unwrap();

    // Human card shows exact counts and `- incomplete:` line.
    let hum = env.verify(Route::Cargo, ex, &[&["--format", "human"][..], &fl].concat());
    assert_result(&hum, 0, "[TAINTED]", inc);
    let ho = String::from_utf8_lossy(&hum.stdout);
    assert!(ho.contains("! TAINT    : unmodeled_unstable_features (--allow-unstable-feature) -- allowed: 3, observed: 2, incomplete: 1"), "{ho}");
    assert!(ho.contains("- incomplete: `specialization`"), "{ho}");

    // `--fast-check` emits exit 3, dev card, and incomplete banner.
    let fc = env.verify(Route::Direct, ex, &[&["--fast-check"][..], &fl].concat());
    assert_result(&fc, 3, "[UNVERIFIED_DEV_ONLY]", inc);
    assert_result(
        &fc,
        3,
        "! TAINT    : unmodeled_unstable_features (--allow-unstable-feature)",
        "",
    );
    let fcc = env.verify(Route::Direct, "", &["--fast-check"]);
    assert_result(&fcc, 3, "[UNVERIFIED_DEV_ONLY]", "");
    assert!(!String::from_utf8_lossy(&fcc.stderr).contains("incomplete"), "{fcc:?}");

    // `inspect` enforces feature policy, envelope consistency, and diff.
    let (cp, tp, bp) = (p.join("clean.json"), p.join("tainted.json"), p.join("bad_cfg.json"));
    let (cs, ts, bs) = (cp.to_str().unwrap(), tp.to_str().unwrap(), bp.to_str().unwrap());
    let run_i = |rt, a: &[&str]| command(rt, p).arg("inspect").args(a).output().unwrap();
    let bad = run_i(Route::Direct, &[ts, "--allowed-unstable-features", "Bad"]);
    assert_result(&bad, 2, "", "invalid feature name");
    assert!(bad.stdout.is_empty(), "{bad:?}");

    let insp = run_i(
        Route::Cargo,
        &[
            ts,
            "--allowed-unstable-features",
            "allocator_api,doc_cfg,specialization",
            "--forbid-incomplete-unstable-features",
        ],
    );
    assert_result(
        &insp,
        1,
        "unstable features: allowed=[allocator_api, doc_cfg, specialization], observed=[doc_cfg, specialization], incomplete=[specialization]",
        "",
    );
    assert_result(&insp, 1, "receipt is tainted (unpinned_lean, unsandboxed_elaboration)", "");
    assert_result(&insp, 1, "receipt enables incomplete unstable feature(s) (specialization)", "");

    let nrw = run_i(Route::Direct, &[ts, "--allowed-unstable-features", "doc_cfg,specialization"]);
    assert_result(
        &nrw,
        1,
        "unstable feature `allocator_api` in unstable_features.allowed is outside --allowed-unstable-features",
        "",
    );

    tv["configuration"]["allowed_unstable_features"] = serde_json::json!(["doc_cfg"]);
    std::fs::write(&bp, serde_json::to_vec(&tv).unwrap()).unwrap();
    assert_result(&run_i(Route::Direct, &[bs]), 1, "disagrees with the capture configuration", "");

    let diff = run_i(Route::Direct, &["--diff", cs, ts, "--no-regressions"]);
    assert_result(&diff, 1, "unstable_features.allowed", "");
    assert_result(&diff, 1, "unstable_features.observed", "");
}
