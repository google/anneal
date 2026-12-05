// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The anti-vacuity lint on Profile v2 (`SpecsV2`) specifications.

use super::*;

#[test]
fn anti_vacuity_lint_profile_v2_specs_v2() {
    let staged = new_workspace("anneal-antivacuity-v2-").stage().unwrap();
    let work = staged.work_dir();
    let req = write_scalar_baseline(work);
    let req_path = write_json_file(&work.join("req.json"), &req);

    fs::write(
        work.join("rust/lib.rs"),
        "pub unsafe fn v2_zero() -> *const u8 {\n    0usize as *const u8\n}\n",
    )
    .unwrap();

    let false_proof = lean_source(
        "import Expected",
        "namespace Proof\n\
         open Trusted.MirAst Trusted.MirSemantics\n\
         theorem verify : Expected.claim := by\n  \
           refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩\n  \
           intro id body found\n  \
           cases id with\n  \
           | zero =>\n    \
             have same : Captured.program.bodies[0] = body := Option.some.inj found\n    \
             subst body\n    \
             exact ⟨found, rfl, fun _ _ hSafety => False.elim (hSafety rfl)⟩\n  \
           | succ _ => cases found\n\
         end Proof",
    );

    // 1. Global `SpecsV2.safety := fun _ _ => False` and trivial `property`.
    fs::write(
        work.join("lean/Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            "namespace Spec\n\
             open Trusted.MirAst Trusted.MirSemantics\n\
             noncomputable def specs : SpecsV2 := ⟨fun _ _ => False, fun _ => True⟩\n\
             end Spec",
        ),
    )
    .unwrap();
    fs::write(work.join("lean/Proof.lean"), &false_proof).unwrap();
    let global_res = run_verify_strs(&staged, &["--request", req_path.to_str().unwrap()]);
    let global_ok = expect_verified(&global_res, "crate_verified", true);
    assert!(
        global_ok.spec_warnings.iter().any(
            |w| w["code"] == "unsatisfiable_safety" && w.get("body").is_none_or(Value::is_null)
        ),
        "{global_ok:?}"
    );
    assert!(
        global_ok.spec_warnings.iter().any(|w| w["code"] == "trivial_property"),
        "{global_ok:?}"
    );

    // 2. Per-body wrong arity on `SpecsV2` + `Program`-ignoring `property`.
    fs::write(
        work.join("lean/Spec.lean"),
        lean_source(
            "import Trusted.MirSemantics",
            "namespace Spec\n\
             open Trusted.MirAst Trusted.MirSemantics\n\
             noncomputable def ignoredProp (_ : Program) : Prop := ∃ n : Nat, n = 0\n\
             noncomputable def specs : SpecsV2 :=\n  \
               ⟨fun fn q => match q.args with | [_] => fn = \"rust-path-v1::v2_zero\" | _ => False, ignoredProp⟩\n\
             end Spec",
        ),
    )
    .unwrap();
    fs::write(
        work.join("lean/Proof.lean"),
        lean_source(
            "import Expected",
            "namespace Proof\n\
             open Trusted.MirAst Trusted.MirSemantics\n\
             theorem verify : Expected.claim := by\n  \
               refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨0, rfl⟩⟩\n  \
               intro id body found\n  \
               cases id with\n  \
               | zero =>\n    \
                 have same : Captured.program.bodies[0] = body := Option.some.inj found\n    \
                 subst body\n    \
                 refine ⟨found, rfl, ?_⟩\n    \
                 intro q valid safety\n    \
                 have hS := safety rfl\n    \
                 dsimp only [Spec.specs] at hS\n    \
                 cases hArgs : q.args with\n    \
                 | nil =>\n      \
                   rw [hArgs] at hS\n      \
                   exact False.elim hS\n    \
                 | cons _ _ =>\n      \
                   have hMatch := valid.2.1\n      \
                   rw [hArgs] at hMatch\n      \
                   cases hMatch\n  \
               | succ _ => cases found\n\
             end Proof",
        ),
    )
    .unwrap();
    let arity_res = run_verify_strs(&staged, &["--request", req_path.to_str().unwrap()]);
    let arity_ok = expect_verified(&arity_res, "crate_verified", true);
    assert!(
        arity_ok.spec_warnings.iter().any(|w| {
            w["code"] == "unsatisfiable_safety" && w["body"] == "rust-path-v1::v2_zero"
        }),
        "{arity_ok:?}"
    );
    assert!(
        arity_ok.spec_warnings.iter().any(|w| {
            w["code"] == "unused_spec_binding"
                && w["declaration"] == "Spec.specs"
                && w["message"]
                    .as_str()
                    .is_some_and(|m| m.contains("ignores its `Program` argument"))
        }),
        "{arity_ok:?}"
    );
    assert!(
        !arity_ok.spec_warnings.iter().any(|w| w["code"] == "trivial_property"),
        "{arity_ok:?}"
    );
}

#[test]
fn profile_v2_human_quiet_and_selected_unit_warnings() {
    use anneal_testkit::{Invocation, assertions::assert_outcome_exit};

    let tools = workspace_tools();
    let cli = tools.cli.as_deref().expect("workspace cli binary");
    let cap = tools.capture.as_deref().expect("capture").to_str().unwrap();
    let lean_s = tools.lean.to_str().unwrap();
    let sys_s = tools.sysroot.to_str().unwrap();
    let run_fmt = |staged: &anneal_testkit::StagedWorkspace,
                   req_p: &std::path::Path,
                   args: &[&str]| {
        let base = [
            "--capture",
            cap,
            "--lean",
            lean_s,
            "--sysroot",
            sys_s,
            "--request",
            req_p.to_str().unwrap(),
        ];
        let inv = base.iter().chain(args).fold(Invocation::new(cli, &["verify"]), |i, a| i.arg(a));
        let raw = staged.exec(&inv).unwrap();
        assert_outcome_exit(&raw.process, 0).unwrap();
        (
            String::from_utf8_lossy(&raw.process.stdout).into_owned(),
            String::from_utf8_lossy(&raw.process.stderr).into_owned(),
        )
    };

    let staged = new_workspace("anneal-v2-human-").stage().unwrap();
    let work = staged.work_dir();
    let mut req = write_scalar_baseline(work);
    let crate_req = write_json_file(&work.join("req_crate.json"), &req);
    fs::write(
        work.join("rust/lib.rs"),
        "pub unsafe fn v2_zero() -> *const u8 {\n    0usize as *const u8\n}\n",
    )
    .unwrap();
    let write_lean = |s_body: &str, p_body: &str| {
        let sp =
            format!("namespace Spec\nopen Trusted.MirAst Trusted.MirSemantics\n{s_body}\nend Spec");
        let pf = format!(
            "namespace Proof\nopen Trusted.MirAst Trusted.MirSemantics\ntheorem verify : Expected.claim := by\n{p_body}\nend Proof"
        );
        fs::write(work.join("lean/Spec.lean"), lean_source("import Trusted.MirSemantics", &sp))
            .unwrap();
        fs::write(work.join("lean/Proof.lean"), lean_source("import Expected", &pf)).unwrap();
    };
    write_lean(
        "noncomputable def specs : SpecsV2 := ⟨fun _ _ => False, fun _ => True⟩",
        "  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, trivial⟩\n  intro id body found\n  cases id with\n  | zero => have h := Option.some.inj found; subst body; exact ⟨found, rfl, fun _ _ hS => False.elim (hS rfl)⟩\n  | succ _ => cases found",
    );

    // Check human, `--quiet`, and `--receipt-out` Profile v2 provenance.
    let rec_p = work.join("crate_receipt.json");
    let (hum, herr) = run_fmt(&staged, &crate_req, &["--format", "human"]);
    for code in ["unsatisfiable_safety", "trivial_property"] {
        assert!(herr.contains(&format!("WARNING [anti-vacuity: {code}] Spec.specs:")), "{herr}");
    }
    for needle in [
        "[WARN] VERIFIED WITH SPEC WARNINGS (crate: 1/1 required crate bodies; 2 anti-vacuity warning(s))",
        "[STAGE 0 ALPHA -- EXPERIMENTAL]",
        "  ! WARNING  : [anti-vacuity: unsatisfiable_safety] Spec.specs:",
        "  ! CAVEAT   : experimental Profile v2 MIR semantics",
        "baseline Stage-0 TCB assumption(s)",
    ] {
        assert!(hum.contains(needle), "missing `{needle}` in `{hum}`");
    }
    let (qhum, qerr) = run_fmt(
        &staged,
        &crate_req,
        &["--format", "human", "--quiet", "--receipt-out", rec_p.to_str().unwrap()],
    );
    assert!(!qerr.contains("WARNING [anti-vacuity:"), "{qerr}");
    assert!(
        qhum.contains("[WARN] VERIFIED WITH SPEC WARNINGS")
            && qhum.contains("  ! WARNING  : [anti-vacuity: unsatisfiable_safety]")
            && !qhum.contains("  Subject    :"),
        "{qhum}"
    );
    let jv: Value = serde_json::from_str(&fs::read_to_string(&rec_p).unwrap()).unwrap();
    assert_eq!(jv["correspondence_provenance"]["applicable"], false);
    assert!(jv["correspondence_provenance"]["reason"].as_str().unwrap().contains("Profile v2"));
    assert!(jv["assumptions"].to_string().contains("Profile v2"));

    // Check selected-unit Profile v2 body-labeled warnings and `--quiet` row.
    req["scope"] = json!({"kind": "selected_unit", "roots": ["v2_zero"]});
    let sel_req = write_json_file(&work.join("req_sel.json"), &req);
    write_lean(
        "noncomputable def specs : SpecsV2 := ⟨fun fn q => match q.args with | [_] => fn = \"rust-path-v1::v2_zero\" | _ => False, fun (_ : Program) => ∃ n : Nat, n = 0⟩",
        "  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨0, rfl⟩⟩\n  intro id body found\n  cases id with\n  | zero =>\n    have h := Option.some.inj found; subst body\n    refine ⟨found, rfl, ?_⟩\n    intro q valid safety; have hS := safety rfl; dsimp only [Spec.specs] at hS\n    cases hA : q.args with | nil => rw [hA] at hS; exact False.elim hS | cons _ _ => have hM := valid.2.1; rw [hA] at hM; cases hM\n  | succ _ => cases found",
    );
    let (shum, sherr) = run_fmt(&staged, &sel_req, &["--format", "human"]);
    assert!(sherr.contains("Spec.specs (body `rust-path-v1::v2_zero`):"), "{sherr}");
    assert!(
        shum.contains("selected: 1/1 required crate bodies; 0 UNVERIFIED")
            && shum.contains("Spec.specs (body `rust-path-v1::v2_zero`):")
            && shum.contains("Trusted.MirSemantics.UnitTheoremV2"),
        "{shum}"
    );
    let (sqhum, _) = run_fmt(&staged, &sel_req, &["--format", "human", "--quiet"]);
    assert!(sqhum.contains("Selected   : 1 callable body/bodies verified"), "{sqhum}");

    // Check `cargo anneal init --profile v2` and fail-closed v1 `Specs` error.
    let krate = work.join("init_v2");
    fs::create_dir(&krate).unwrap();
    let man = krate.join("Cargo.toml");
    fs::write(&man, "[package]\nname = \"v2_demo\"\nversion = \"0.1.0\"\n").unwrap();
    let init_out = Command::new(cli)
        .args(["init", "--profile", "v2"])
        .args(["--manifest-path", man.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(init_out.status.success(), "{}", String::from_utf8_lossy(&init_out.stderr));
    assert!(fs::read_to_string(krate.join("proof/Spec.lean")).unwrap().contains("SpecsV2"));
    let init_proof = fs::read_to_string(krate.join("proof/Proof.lean")).unwrap();
    assert!(init_proof.contains("UnitTheoremV2") && init_proof.contains("BodyVerifiedV2"));

    write_lean("noncomputable def specs : Specs := ⟨fun _ _ => True, fun _ => True⟩", "  trivial");
    let v1_res = run_verify_strs(&staged, &["--request", crate_req.to_str().unwrap()]);
    crate::helpers::expect_failed(&v1_res, 1, "proof_failed", Some("audit"), "SpecsV2");
}
