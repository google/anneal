// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Weakened correspondence, choice, wiring, and codec claims fail closed.

use super::*;
use crate::common::correspondence_dsl::VALID_PURE_PANIC_HOOKS_DEF;

pub(super) fn weakened_claims_fail_closed(harness: &mut CorrespondenceHarness) -> ProofsSpec {
    // 2a. Weakened `CorrespondenceClaim` (drops `WellFormed`).
    harness.compile_trusted(
        &[],
        "Trusted.Correspondence",
        "prelude\nimport Init.Core\n\
         namespace Trusted.Correspondence\n\
         def CorrespondenceClaim : Prop := True\n\
         end Trusted.Correspondence\n",
    );
    harness.compile_corr_proof(
        &["Trusted.Correspondence"],
        "Anneal.MirCorrespondenceProof",
        "prelude\nimport Trusted.Correspondence\n\
         namespace Anneal.MirCorrespondenceProof\n\
         theorem correspondence_claim_holds : Trusted.Correspondence.CorrespondenceClaim := True.intro\n\
         end Anneal.MirCorrespondenceProof\n",
    );
    harness.assert_default_rejected(
        "claim Trusted.Correspondence.CorrespondenceClaim body must reference Trusted.MirSemantics.WellFormed",
    );

    // 2a-ii. Weakened choices, wiring, and codec claims fail closed.
    let valid_proofs = ProofsSpec::valid();
    let claim_weakenings: Vec<(ClaimsSpec, ProofsSpec, &str)> = vec![
        (
            ClaimsSpec { corr_choices: Some("True".to_string()), ..ClaimsSpec::valid() },
            ProofsSpec { corr_choices: "True.intro".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.CorrespondenceAtChoicesClaim body must reference Trusted.MirSemantics.WellFormed",
        ),
        (
            ClaimsSpec { fault_choices: Some("True".to_string()), ..ClaimsSpec::valid() },
            ProofsSpec { fault_choices: "True.intro".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.FaultEquivalenceAtChoicesClaim body must reference Trusted.MirSemantics.ReachesResultAtChoices",
        ),
        (
            ClaimsSpec {
                wiring: Some(
                    "Miri.Interpreter.ExecutionMachine.step = Miri.Interpreter.ExecutionMachine.stepHooks ∧\n\
                     Miri.Interpreter.Step.step = Miri.Interpreter.ExecutionMachine.withValidation ∧\n\
                     Miri.Interpreter.ExecutionMachine.operandHooks = Miri.Interpreter.evalOperand ∧\n\
                     Miri.Interpreter.MachineHooks.takeLastPendingMoveDeinit = Miri.Interpreter.MachineHooks.recordPendingMoveDeinit ∧\n\
                     Miri.Interpreter.FnArg.copyFnArg = Miri.Interpreter.Call.deinitInPlaceArg"
                        .to_string(),
                ),
                ..ClaimsSpec::valid()
            },
            ProofsSpec {
                wiring: "⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩".to_string(),
                ..valid_proofs.clone()
            },
            "claim Trusted.Correspondence.MiriMoveDeinitWiringClaim body must reference Miri.Interpreter.OperandMachine.evalOperand",
        ),
        (
            ClaimsSpec { ref_step_allowed: Some("True".to_string()), ..ClaimsSpec::valid() },
            ProofsSpec { ref_step_allowed: "True.intro".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.RefStepSoundForAllowedStepClaim body must reference Trusted.Correspondence.RefStep",
        ),
        (
            ClaimsSpec::valid().with_replace(
                VALID_BYTES_CODEC_DEF,
                "def BytesCodecMatchesMiriClaim : Prop :=\n\
                 Miri.Memory.Allocation.writeScalar = Miri.Memory.Allocation.readScalar\n",
            ),
            ProofsSpec { bytes_codec: "Eq.refl _".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.BytesCodecMatchesMiriClaim body must reference Trusted.MirSemantics.encodeVal",
        ),
        (
            ClaimsSpec { hint_compaction: Some("True".to_string()), ..ClaimsSpec::valid() },
            ProofsSpec { hint_compaction: "True.intro".to_string(), ..valid_proofs.clone() },
            "claim Trusted.Correspondence.HintMarkerCompactionClaim body must reference Trusted.MirSemantics.evalStatementV2",
        ),
    ];
    for (claims, proofs, expected) in claim_weakenings {
        harness.publish(&claims, &proofs);
        harness.assert_default_rejected(expected);
    }

    // 2a-iii. Pinning and non-backsliding checks for
    // `PurePanicHooksNoInjectionClaim` (all 8 required constants, tautological
    // body, missing theorem, and wrong proof type).
    let valid_claims = ClaimsSpec::valid();
    for tok in [
        "PurePanicHooks",
        "PurePanicHooks.ofLangItem",
        "PurePanicHooks.toMiriHooks",
        "PanicLookupError.unsupported",
        "Miri.Interpreter.Panic.Hooks.langItem",
        "Miri.Interpreter.StepError.unsupported",
        "Miri.Interpreter.StepError.undefinedBehavior",
        "Miri.Interpreter.StepError.termination",
    ] {
        let (weakened, dropped) = if tok == "PurePanicHooks" {
            (
                VALID_PURE_PANIC_HOOKS_DEF
                    .replace("PurePanicHooks = PurePanicHooks", "Nat = Nat")
                    .replace(
                        "PurePanicHooks.ofLangItem = PurePanicHooks.ofLangItem",
                        "decodeProg = decodeProg",
                    ),
                "Trusted.Correspondence.PurePanicHooks".to_string(),
            )
        } else if tok == "PurePanicHooks.ofLangItem" {
            (
                VALID_PURE_PANIC_HOOKS_DEF.replace(
                    "PurePanicHooks.ofLangItem = PurePanicHooks.ofLangItem",
                    "decodeProg = decodeProg",
                ),
                "Trusted.Correspondence.PurePanicHooks.ofLangItem".to_string(),
            )
        } else {
            let dropped = if tok.starts_with("Miri.") {
                tok.to_string()
            } else {
                format!("Trusted.Correspondence.{tok}")
            };
            (VALID_PURE_PANIC_HOOKS_DEF.replace(tok, "decodeProg"), dropped)
        };
        harness.publish(
            &valid_claims.clone().with_replace(VALID_PURE_PANIC_HOOKS_DEF, weakened),
            &valid_proofs,
        );
        harness.assert_default_rejected(&format!(
            "claim Trusted.Correspondence.PurePanicHooksNoInjectionClaim body must reference {dropped}"
        ));
    }

    let claims_src = valid_claims.render();
    let proofs_src = valid_proofs.render();
    let pph_prf = "theorem purePanicHooks_no_injection : PurePanicHooksNoInjectionClaim :=\n\
             ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩\n";
    let mut check_raw = |c_src: &str, p_src: &str, expected: &str| {
        harness.compile_trusted(
            &crate::common::correspondence_dsl::CORR_DEPS,
            "Trusted.Correspondence",
            c_src,
        );
        harness.compile_corr_proof(
            &["Trusted.Correspondence"],
            "Anneal.MirCorrespondenceProof",
            p_src,
        );
        harness.assert_default_rejected(expected);
    };
    check_raw(
        &claims_src.replace(
            VALID_PURE_PANIC_HOOKS_DEF,
            "def PurePanicHooksNoInjectionClaim : Prop := True\n",
        ),
        &proofs_src.replace(
            pph_prf,
            "theorem purePanicHooks_no_injection : PurePanicHooksNoInjectionClaim := True.intro\n",
        ),
        "claim Trusted.Correspondence.PurePanicHooksNoInjectionClaim body must reference Trusted.Correspondence.PurePanicHooks",
    );
    check_raw(
        &claims_src,
        &proofs_src.replace(pph_prf, ""),
        "missing required theorem Anneal.MirCorrespondenceProof.purePanicHooks_no_injection",
    );
    check_raw(
        &claims_src,
        &proofs_src.replace(pph_prf, "theorem purePanicHooks_no_injection : True := True.intro\n"),
        "theorem Anneal.MirCorrespondenceProof.purePanicHooks_no_injection must prove Trusted.Correspondence.PurePanicHooksNoInjectionClaim directly",
    );

    valid_proofs
}
