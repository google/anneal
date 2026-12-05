// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! The `Anneal.MirCorrespondenceProof` proofs spec.

/// Declarative spec for `Anneal.MirCorrespondenceProof`.
#[derive(Clone, Debug)]
pub struct ProofsSpec {
    pub corr_choices: String,
    pub fault_choices: String,
    pub wiring: String,
    pub ref_step_allowed: String,
    pub bytes_codec: String,
    pub hint_compaction: String,
}

impl ProofsSpec {
    pub fn valid() -> Self {
        Self {
            corr_choices: "⟨True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, Eq.refl _⟩".to_string(),
            fault_choices: "⟨True.intro, True.intro, Eq.refl _⟩".to_string(),
            wiring: "⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩".to_string(),
            ref_step_allowed: "⟨True.intro, Eq.refl _⟩".to_string(),
            bytes_codec: "⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩".to_string(),
            hint_compaction: "⟨Eq.refl _, True.intro, True.intro, True.intro, True.intro, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, True.intro, True.intro, True.intro, True.intro, True.intro⟩".to_string(),
        }
    }

    pub fn render(&self) -> String {
        format!(
            "prelude\nimport Trusted.Correspondence\n\
             namespace Anneal.MirCorrespondenceProof\n\
             open Trusted.Correspondence\n\
             theorem correspondence_claim_holds : CorrespondenceClaim :=\n\
               ⟨True.intro, True.intro, True.intro, True.intro, True.intro, True.intro, Eq.refl _⟩\n\
             theorem fault_equivalence_claim_holds : FaultEquivalenceClaim :=\n\
               ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem correspondence_at_choices_claim_holds : CorrespondenceAtChoicesClaim :=\n\
               {corr_choices}\n\
             theorem fault_equivalence_at_choices_claim_holds : FaultEquivalenceAtChoicesClaim :=\n\
               {fault_choices}\n\
             theorem miri_move_deinit_wiring_claim_holds : MiriMoveDeinitWiringClaim :=\n\
               {wiring}\n\
             theorem decodeProg_encodeProg : DecodeProgEncodeProgClaim := Eq.refl _\n\
             theorem encodeProg_types_canonical : EncodeProgTypesCanonicalClaim := Eq.refl _\n\
             theorem encodeStmt_no_dormant_noops : EncodeStmtNoDormantNoopsClaim := Eq.refl _\n\
             theorem encodeRvalue_binaryOp_iff : EncodeRvalueBinaryOpIffClaim := Eq.refl _\n\
             theorem encodeRvalue_unaryOp_iff : EncodeRvalueUnaryOpIffClaim := Eq.refl _\n\
             theorem encodeStmt_assign_iff : EncodeStmtAssignIffClaim := ⟨Eq.refl _, Eq.refl _⟩\n\
             theorem state_unique_of_simulationInv : StateUniqueOfSimulationInvClaim := True.intro\n\
             theorem refState_unique_of_simulationInv : RefStateUniqueOfSimulationInvClaim := True.intro\n\
             theorem initRefState_sim : InitRefStateSimClaim := ⟨Eq.refl _, Eq.refl _, True.intro⟩\n\
             theorem evalRefStep_eq : EvalRefStepEqClaim := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩\n\
             theorem sim_of_refStep : SimOfRefStepClaim := ⟨Eq.refl _, True.intro, True.intro, True.intro⟩\n\
             theorem sim_of_refReaches : SimOfRefReachesClaim := ⟨Eq.refl _, True.intro, True.intro, True.intro⟩\n\
             theorem refWellFormed_of_wellFormed : RefWellFormedOfWellFormedClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem refBehavior_of_behavior : RefBehaviorOfBehaviorClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem behavior_of_refBehavior : BehaviorOfRefBehaviorClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem behavior_iff_refBehavior : BehaviorIffRefBehaviorClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem diverges_iff_refDiverges : DivergesIffRefDivergesClaim := ⟨True.intro, True.intro, Eq.refl _⟩\n\
             theorem refStep_sound_for_allowedStep_holds : RefStepSoundForAllowedStepClaim :=\n\
               {ref_step_allowed}\n\
             theorem bytes_codec_matches_miri : BytesCodecMatchesMiriClaim :=\n\
               {bytes_codec}\n\
             theorem purePanicHooks_no_injection : PurePanicHooksNoInjectionClaim :=\n\
               ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩\n\
             theorem hint_marker_compaction_claim_holds : HintMarkerCompactionClaim :=\n\
               {hint_compaction}\n\
             end Anneal.MirCorrespondenceProof\n",
            corr_choices = self.corr_choices,
            fault_choices = self.fault_choices,
            wiring = self.wiring,
            ref_step_allowed = self.ref_step_allowed,
            bytes_codec = self.bytes_codec,
            hint_compaction = self.hint_compaction,
        )
    }
}
