// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Axiom policy, compiler-override and initializer metadata, and the
//! classification of proof versus operational failures.

use super::*;

#[path = "axiom_metadata_and_failure_gates/failure_gates.rs"]
mod failure_gates;
#[path = "axiom_metadata_and_failure_gates/metadata_overrides.rs"]
mod metadata_overrides;

/// The inspector pins the original foundation's axiom list itself. A request
/// that widens, narrows or relabels that list is refused before any closure.
#[test]
fn rejects_axiom_policy_other_than_the_original_foundation() {
    let f = Fixture::new(PROOF);
    let mut checker = f.accepted_checker();
    let original = checker.admitted().unwrap().axioms.clone();
    let mut widened = original.clone();
    widened.push(("Lean.ofReduceBool".into(), "Init.Core".into()));
    let relabeled: Vec<(String, String)> = original
        .iter()
        .map(|(name, _)| (name.clone(), "Proof".to_string()))
        .collect();
    for axioms in [widened, original[1..].to_vec(), relabeled] {
        checker.admitted_mut().unwrap().axioms = axioms;
        reject_inspected(
            &mut checker,
            f.request.clone(),
            "target axiom policy differs from the original foundation",
        );
    }
}

#[test]
fn rejects_axiom_and_sorry_through_opaque_helpers() {
    Fixture::new("prelude\nimport Expected\naxiom hidden : Expected.claim\nopaque helper : Expected.claim := hidden\ntheorem Proof.verify : Expected.claim := helper\n").reject("unapproved axiom");
    Fixture::new("prelude\nimport Expected\nopaque helper : Expected.claim := by sorry\ntheorem Proof.verify : Expected.claim := helper\n").reject("sorryAx");
}

/// Lean v4.34.1 elaborates `native_decide` and `decide +native` into fresh
/// `._native.*` auxiliary axioms rather than referencing `Lean.ofReduceBool`
/// directly. Because `Checker::run_target` elaborates authored target proofs
/// without repository syntactic preflight, the target audit's foundation-axiom
/// allowlist is the defense that rejects both direct and opaque-helper
/// native-evaluation proofs.
#[test]
fn rejects_native_evaluation_auxiliary_axioms() {
    let decidable_goal = "(BitVec.ofNat 8 7).toNat = 7 ∧ \
        BitVec.and (BitVec.ofNat 8 7) (BitVec.ofNat 8 7) = BitVec.ofNat 8 7";
    for (body, expected_aux_prefix) in [
        (
            format!(
                "theorem Proof.verify : Expected.claim := \
                 by change {decidable_goal}; native_decide\n"
            ),
            "Proof.verify._native.native_decide.",
        ),
        (
            format!(
                "theorem Proof.verify : Expected.claim := \
                 by change {decidable_goal}; decide +native\n"
            ),
            "Proof.verify._native.decide.",
        ),
        (
            format!(
                "opaque helper : Expected.claim := \
                 by change {decidable_goal}; native_decide\n\
                 theorem Proof.verify : Expected.claim := helper\n"
            ),
            "helper._native.native_decide.",
        ),
        (
            format!(
                "opaque helper : Expected.claim := \
                 by change {decidable_goal}; decide +native\n\
                 theorem Proof.verify : Expected.claim := helper\n"
            ),
            "helper._native.decide.",
        ),
    ] {
        let source = format!("prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\n{body}");
        let failure = Fixture::new(&source).run().unwrap_err();
        assert_eq!(failure.code, 1, "{failure}");
        assert_eq!(failure.phase, "target-audit", "{failure}");
        assert!(failure.message.contains("unapproved axiom"), "{failure}");
        assert!(
            failure.message.contains(expected_aux_prefix),
            "expected {expected_aux_prefix:?} in {failure}"
        );
    }
}

#[test]
fn rejects_authored_unchecked_compiler_override() {
    Fixture::new("prelude\nimport Expected\nimport Init.Data.BitVec.Lemmas\nunsafe def nativeHelper : Nat := 1\n@[implemented_by nativeHelper] def logicalHelper : Nat := 0\ntheorem Proof.verify : Expected.claim := And.intro rfl (by have h : logicalHelper = 0 := rfl; exact BitVec.and_self)\n")
        .reject("unchecked compiler override");
}

#[test]
fn records_proof_admit_metadata_and_rejects_non_proof_admit() {
    use serde_json::json;

    let clean = Fixture::new(PROOF).run().unwrap();
    assert_eq!(clean["sorryDeclarations"], json!([]), "{clean}");

    // `allow_sorry_in_proof` admits proof-only stubs, records `sorryAx` in
    // `axioms`, and returns sorted `sorryDeclarations`.
    let mut f_ok = Fixture::new(
        "prelude\nimport Expected\n\
         theorem zHelper : True := by admit\n\
         theorem aHelper : Expected.claim := by admit\n\
         theorem Proof.verify : Expected.claim := by have _ := zHelper; exact aHelper\n",
    );
    f_ok.request.allow_sorry_in_proof = true;
    let rep = f_ok.run().unwrap();
    assert_eq!((&rep["replay"], &rep["exactType"]), (&json!(true), &json!(true)));
    assert_eq!(rep["sorryDeclarations"], json!(["aHelper", "zHelper"]), "{rep}");
    let axs: Vec<&str> =
        rep["axioms"].as_array().unwrap().iter().map(|v| v.as_str().unwrap()).collect();
    assert!(axs.contains(&"sorryAx"), "{rep}");

    // Even with `allow_sorry_in_proof`, non-`Proof` targets still fail closed
    // on `sorryAx`.
    let mut f_cap = Fixture::new(PROOF);
    f_cap.request.allow_sorry_in_proof = true;
    f_cap.set(
        "Captured",
        TargetRole::Capture,
        "prelude\nimport Model\ntheorem capStub : True := by admit\n\
         def capFromStub (_ : True) : BitVec 8 := BitVec.ofNat 8 7\n\
         def Captured.program : BitVec 8 := capFromStub capStub\n",
    );
    f_cap.reject_audit("sorryAx from Init.Prelude");
}

#[test]
fn rejects_captured_and_module_private_compiler_overrides() {
    for (cap_body, expected) in [
        (
            "def capRaw : Nat := 7\n@[implemented_by capRaw] def capImpl : Nat := 7\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 capImpl\n",
            "unchecked compiler override on logical dependency capImpl",
        ),
        (
            "@[extern \"anneal_cap_ext\"] def capExt (n : Nat) : Nat := n\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 (capExt 7)\n",
            "unchecked compiler override on logical dependency capExt",
        ),
        (
            "def capSlow (n : Nat) : Nat := n\ndef capFast (n : Nat) : Nat := n\n\
             @[csimp] theorem capEq : @capSlow = @capFast := rfl\n\
             def Captured.program : BitVec 8 := BitVec.ofNat 8 (capSlow 7)\n",
            "authored compiler replacement on logical dependency capSlow",
        ),
    ] {
        let mut f = Fixture::new(PROOF);
        f.set("Captured", TargetRole::Capture, &format!("prelude\nimport Model\n{cap_body}"));
        f.reject_audit(expected);
    }

    // Private `@[export]` compiler hooks in a Lean `module` Proof must still
    // be rejected through `"target-export"` and `"target-audit"`.
    let mh = "module\nprelude\npublic import";
    let ms = "\n@[expose] public section\n";
    let mut f_mod = Fixture::new(&format!(
        "{mh} Expected\npublic import Init.Data.BitVec.Lemmas\n\
         @[export anneal_proof_priv_exp] private def proofPrivExp (n : Nat) : Nat := n{ms}\
         theorem Proof.verify : Expected.claim := And.intro rfl BitVec.and_self\nend\n"
    ));
    let m_b = format!(
        "{mh} Init.Data.BitVec.Basic{ms}namespace Trusted.MirSemantics\nstructure Crate where\n  \
         program : BitVec 8\n  specs : BitVec 8 → Prop\ndef UnitTheorem (c : Crate) : Prop := \
         c.program.toNat = 7 ∧ c.specs c.program\nend Trusted.MirSemantics\nend\n"
    );
    let c_b = format!("{mh} Model{ms}def Captured.program : BitVec 8 := BitVec.ofNat 8 7\nend\n");
    let s_b =
        format!("{mh} Model{ms}def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\nend\n");
    let e_b = format!(
        "{mh} Model\npublic import Captured\npublic import Spec{ms}def Expected.claim : Prop := \
         Trusted.MirSemantics.UnitTheorem (Trusted.MirSemantics.Crate.mk Captured.program Spec.specs)\nend\n"
    );
    f_mod.set("Model", TargetRole::Model, &m_b);
    f_mod.set("Captured", TargetRole::Capture, &c_b);
    f_mod.set("Spec", TargetRole::Specification, &s_b);
    f_mod.set("Expected", TargetRole::Expected, &e_b);
    f_mod.reject_audit("unchecked compiler export override on _private.Proof.0.proofPrivExp");
}

#[test]
fn rejects_spec_export_aliases_for_opaque_and_overrides() {
    let mut f = Fixture::new(PROOF);
    let model_base = fs::read_to_string(&f.request.modules[0].source).unwrap();
    f.set(
        "Model",
        TargetRole::Model,
        &format!(
            "{model_base}end Trusted.MirSemantics\nnamespace ModelHelpers\n\
             @[extern \"anneal_model_ext\"] def extFn (n : Nat) : Nat := n\n\
             def implTarget : Nat := 1\n@[implemented_by implTarget] def implFn : Nat := 0\n\
             opaque opaqueFn : Nat := 0\nend ModelHelpers\n"
        ),
    );
    let mut chk = f.cargo_checker();
    chk.run_target(&f.request).unwrap();

    let mut check_spec_export = |alias_src: &str| {
        let staged = chk.stage().join("ro/Spec.lean");
        #[cfg(unix)]
        for p in [&staged, &chk.stage().join("lib/Spec.olean")] {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(p, fs::Permissions::from_mode(0o600));
        }
        fs::write(
            &staged,
            format!(
                "prelude\nimport Model\nnamespace SpecAlias\n{alias_src}\nend SpecAlias\n\
                 def Spec.specs (p : BitVec 8) : Prop := BitVec.and p p = p\n"
            ),
        )
        .unwrap();
        let imp: anneal_audit::ImportEdge = serde_json::from_value(serde_json::json!({
            "module": "Model", "importAll": false, "isExported": true, "isMeta": false
        }))
        .unwrap();
        chk.compile_lean_module("Spec", &staged, vec![imp], false, "lib", false, true).unwrap();
        chk.inspect_target(&f.request)
    };

    check_spec_export("export System.Platform (getNumBits)").unwrap();
    for (item, needle) in [
        ("opaqueFn", "opaque declaration ModelHelpers.opaqueFn"),
        ("extFn", "compiler override declaration ModelHelpers.extFn"),
        ("implFn", "compiler override declaration ModelHelpers.implFn"),
    ] {
        let err = check_spec_export(&format!("export ModelHelpers ({item})")).unwrap_err();
        assert_eq!((err.code, err.phase.as_str()), (1, "target-audit"), "{item}: {err}");
        assert!(err.message.contains(needle), "{item}: {err}");
    }
}
