// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Module import isolation and evaluator placement checks.

use super::*;

pub(super) fn module_isolation_and_placement(harness: &mut CorrespondenceHarness) {
    // 2c. Module import isolation: dead import in `Correspondence.Eval` fails.
    harness.compile_trusted(
        &["Trusted.MirSemantics"],
        "Trusted.Correspondence.Eval",
        "prelude\nimport Init.Core\nimport Trusted.MirSemantics\n\
         namespace Trusted.Correspondence\ndef deadImportMarker : Nat := 0\nend Trusted.Correspondence\n",
    );
    let dead_req = CorrAuditRequestBuilder::empty(harness.search_paths.clone())
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.Eval")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    assert_policy_rejection(
        harness.run_audit(dead_req),
        "correspondence-audit",
        "reference evaluator module Trusted.Correspondence.Eval illegally imports disallowed module Trusted.MirSemantics",
    );

    // 2d. Transitive module import isolation via allowlisted module fails.
    harness.compile_trusted(
        &["Trusted.MirHelper"],
        "Trusted.MirAst.Decoy",
        "prelude\nimport Init.Core\nimport Trusted.MirHelper\n\
         namespace Trusted.MirAst\ndef decoyMarker : Nat := 0\nend Trusted.MirAst\n",
    );
    harness.compile_trusted(
        &["Trusted.MirAst.Decoy"],
        "Trusted.Correspondence.Eval",
        "prelude\nimport Init.Core\nimport Trusted.MirAst.Decoy\n\
         namespace Trusted.Correspondence\ndef transitiveDeadImportMarker : Nat := 0\nend Trusted.Correspondence\n",
    );
    let trans_req = CorrAuditRequestBuilder::empty(harness.search_paths.clone())
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirAst.Decoy")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.Eval")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    assert_policy_rejection(
        harness.run_audit(trans_req),
        "correspondence-audit",
        "reference evaluator module Trusted.Correspondence.Eval illegally imports disallowed module Trusted.MirHelper (via Trusted.MirAst.Decoy)",
    );

    // 2e. Placement check rejects `evalRefStep` in `Trusted.Correspondence`.
    harness.compile_trusted(
        &[],
        "Trusted.Correspondence.Eval",
        "prelude\nimport Init.Core\n\
         namespace Trusted.Correspondence\ndef cleanEvalMarker : Nat := 0\nend Trusted.Correspondence\n",
    );
    let misplaced_req = CorrAuditRequestBuilder::empty(harness.search_paths.clone())
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.Eval")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    assert_policy_rejection(
        harness.run_audit(misplaced_req),
        "correspondence-audit",
        "modular correspondence layout requires reference evaluator symbol Trusted.Correspondence.evalRefStep to be defined in an isolated evaluator module, found Trusted.Correspondence",
    );

    // 2f. Removed `CanaryFixtures` submodule is no longer exempt in
    // `isRefEvalSubmodule`: a synthetic `Trusted.Correspondence.CanaryFixtures`
    // module importing `Trusted.MirSemantics` fails evaluator import isolation.
    harness.compile_trusted(
        &["Trusted.MirSemantics"],
        "Trusted.Correspondence.CanaryFixtures",
        "prelude\nimport Init.Core\nimport Trusted.MirSemantics\n\
         namespace Trusted.Correspondence\ndef legacyCanaryMarker : Nat := 0\nend Trusted.Correspondence\n",
    );
    let legacy_canary_req = CorrAuditRequestBuilder::empty(harness.search_paths.clone())
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.CanaryFixtures")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    assert_policy_rejection(
        harness.run_audit(legacy_canary_req),
        "correspondence-audit",
        "reference evaluator module Trusted.Correspondence.CanaryFixtures illegally imports disallowed module Trusted.MirSemantics",
    );

    // 2g. `Trusted.Correspondence.HintCompaction` is allowed to import
    // `Trusted.MirSemantics` (non-evaluator bridge submodule), while an
    // isolated evaluator module still fails closed if it imports
    // `Trusted.Correspondence.HintCompaction`.
    harness.compile_trusted(
        &["Trusted.MirSemantics"],
        "Trusted.Correspondence.HintCompaction",
        "prelude\nimport Init.Core\nimport Trusted.MirSemantics\n\
         namespace Trusted.Correspondence\ndef hintCompactionBridgeMarker : Nat := 0\nend Trusted.Correspondence\n",
    );
    let hint_bridge_admitted_req = CorrAuditRequestBuilder::empty(harness.search_paths.clone())
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.HintCompaction")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    harness
        .run_audit(hint_bridge_admitted_req)
        .expect("Trusted.Correspondence.HintCompaction importing Trusted.MirSemantics should be admitted");
    harness.compile_trusted(
        &["Trusted.Correspondence.HintCompaction"],
        "Trusted.Correspondence.Eval",
        "prelude\nimport Init.Core\nimport Trusted.Correspondence.HintCompaction\n\
         namespace Trusted.Correspondence\ndef illegalHintBridgeImport : Nat := 0\nend Trusted.Correspondence\n",
    );
    let eval_imports_hint_req = CorrAuditRequestBuilder::empty(harness.search_paths.clone())
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.HintCompaction")
        .with_corr_trusted_candidate("Trusted.Correspondence.Eval")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    assert_policy_rejection(
        harness.run_audit(eval_imports_hint_req),
        "correspondence-audit",
        "reference evaluator module Trusted.Correspondence.Eval illegally imports disallowed module Trusted.Correspondence.HintCompaction",
    );

    // 2h. Placement check rejects `PurePanicHooks.toMiriHooks` and
    // `refPurePanicHooks` left in `Trusted.Correspondence` even when
    // `evalRefStep`, `initRefState`, and `RefAllowedStep` live in
    // `Trusted.Correspondence.Eval`.
    let all_miri_tuple = REQUIRED_MIRI_PRIMITIVES.join(", ");
    let base_claims = ClaimsSpec::valid().render();
    let search_paths = harness.search_paths.clone();
    let modular_req = || {
        CorrAuditRequestBuilder::empty(search_paths.clone())
            .with_trusted_vetted("Trusted")
            .with_trusted_candidate("Trusted.MirModel")
            .with_trusted_candidate("Trusted.MirHelper")
            .with_trusted_candidate("Trusted.MirSemantics")
            .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
            .with_corr_trusted_candidate("Trusted.Correspondence.Eval")
            .with_corr_trusted_candidate("Trusted.Correspondence")
            .with_corr_theory("Anneal.MirCorrespondenceProof")
            .with_vendor_miri("Miri.FakeStubs")
            .build()
    };

    // Case A: `evalRefStep`, `initRefState`, `RefAllowedStep` in `Eval`, but
    // `PurePanicHooks.toMiriHooks` remains in `Trusted.Correspondence`.
    harness.compile_trusted(
        &["Miri.FakeStubs"],
        "Trusted.Correspondence.Eval",
        &format!(
            "prelude\nimport Init.Core\nimport Miri.FakeStubs\n\
             namespace Trusted.Correspondence\n\
             structure PurePanicHooks where\n  \
               private mk ::\n  \
               dummy : Nat\n\
             def PurePanicHooks.ofLangItem : PurePanicHooks := PurePanicHooks.mk 0\n\
             def initRefState : Nat := 0\n\
             def evalRefStep : Nat := let _ := ({all_miri_tuple}); 0\n\
             def RefAllowedStep : Nat := Miri.Interpreter.ExecutionMachine.AllowedStep\n\
             end Trusted.Correspondence\n"
        ),
    );
    let hub_misplaced_to_miri = base_claims
        .replace(
            "import Miri.FakeStubs\n",
            "import Miri.FakeStubs\nimport Trusted.Correspondence.Eval\n",
        )
        .replace(
            "structure PurePanicHooks where\n  private mk ::\n  dummy : Nat\n\
             def PurePanicHooks.ofLangItem : PurePanicHooks := PurePanicHooks.mk 0\n",
            "",
        )
        .replace("def initRefState : Nat := 0\n", "")
        .replace("def evalRefStep : Nat := 0\n", "")
        .replace("def RefAllowedStep : Nat := Miri.Interpreter.ExecutionMachine.AllowedStep\n", "");
    harness.compile_trusted(
        &[
            "Miri.FakeStubs",
            "Trusted.MirModel",
            "Trusted.MirHelper",
            "Trusted.MirSemantics",
            "Trusted.MirSemantics.SubHelper",
            "Trusted.Correspondence.Eval",
        ],
        "Trusted.Correspondence",
        &hub_misplaced_to_miri,
    );
    harness.compile_corr_proof(
        &["Trusted.Correspondence"],
        "Anneal.MirCorrespondenceProof",
        &ProofsSpec::valid().render(),
    );
    assert_policy_rejection(
        harness.run_audit(modular_req()),
        "correspondence-audit",
        "modular correspondence layout requires reference evaluator symbol Trusted.Correspondence.PurePanicHooks.toMiriHooks to be defined in an isolated evaluator module, found Trusted.Correspondence",
    );

    // Case B: `PurePanicHooks.toMiriHooks` also moves into `Eval`, leaving
    // only `refPurePanicHooks` in `Trusted.Correspondence`.
    harness.compile_trusted(
        &["Miri.FakeStubs"],
        "Trusted.Correspondence.Eval",
        &format!(
            "prelude\nimport Init.Core\nimport Miri.FakeStubs\n\
             namespace Trusted.Correspondence\n\
             structure PurePanicHooks where\n  \
               private mk ::\n  \
               dummy : Nat\n\
             def PurePanicHooks.ofLangItem : PurePanicHooks := PurePanicHooks.mk 0\n\
             def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0\n\
             def initRefState : Nat := 0\n\
             def evalRefStep : Nat := let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks); 0\n\
             def RefAllowedStep : Nat := Miri.Interpreter.ExecutionMachine.AllowedStep\n\
             end Trusted.Correspondence\n"
        ),
    );
    let hub_misplaced_ref_hooks = hub_misplaced_to_miri.replace(
        "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0\n",
        "",
    );
    harness.compile_trusted(
        &[
            "Miri.FakeStubs",
            "Trusted.MirModel",
            "Trusted.MirHelper",
            "Trusted.MirSemantics",
            "Trusted.MirSemantics.SubHelper",
            "Trusted.Correspondence.Eval",
        ],
        "Trusted.Correspondence",
        &hub_misplaced_ref_hooks,
    );
    harness.compile_corr_proof(
        &["Trusted.Correspondence"],
        "Anneal.MirCorrespondenceProof",
        &ProofsSpec::valid().render(),
    );
    assert_policy_rejection(
        harness.run_audit(modular_req()),
        "correspondence-audit",
        "modular correspondence layout requires reference evaluator symbol Trusted.Correspondence.refPurePanicHooks to be defined in an isolated evaluator module, found Trusted.Correspondence",
    );

    // 2i. Spoofed `evalRefStep.match_<N>` defined in a different evaluator
    // submodule than `evalRefStep` must fail closed even when referenced only
    // by `evalRefStep`.
    harness.compile_trusted(
        &["Miri.FakeStubs"],
        "Trusted.Correspondence.Config",
        "prelude\nimport Init.Core\nimport Miri.FakeStubs\n\
         namespace Trusted.Correspondence\n\
         def evalRefStep.match_99 : Nat := Miri.Interpreter.StepError.termination\n\
         end Trusted.Correspondence\n",
    );
    harness.compile_trusted(
        &["Miri.FakeStubs", "Trusted.Correspondence.Config"],
        "Trusted.Correspondence.Eval",
        &format!(
            "prelude\nimport Init.Core\nimport Miri.FakeStubs\n\
             import Trusted.Correspondence.Config\n\
             namespace Trusted.Correspondence\n\
             structure PurePanicHooks where\n  \
               private mk ::\n  \
               dummy : Nat\n\
             def PurePanicHooks.ofLangItem : PurePanicHooks := PurePanicHooks.mk 0\n\
             def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0\n\
             def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem\n\
             def initRefState : Nat := 0\n\
             def evalRefStep : Nat := let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks, evalRefStep.match_99); 0\n\
             def RefAllowedStep : Nat := Miri.Interpreter.ExecutionMachine.AllowedStep\n\
             end Trusted.Correspondence\n"
        ),
    );
    let hub_spoofed_aux = hub_misplaced_ref_hooks
        .replace("def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem\n", "");
    harness.compile_trusted(
        &[
            "Miri.FakeStubs",
            "Trusted.MirModel",
            "Trusted.MirHelper",
            "Trusted.MirSemantics",
            "Trusted.MirSemantics.SubHelper",
            "Trusted.Correspondence.Config",
            "Trusted.Correspondence.Eval",
        ],
        "Trusted.Correspondence",
        &hub_spoofed_aux,
    );
    harness.compile_corr_proof(
        &["Trusted.Correspondence"],
        "Anneal.MirCorrespondenceProof",
        &ProofsSpec::valid().render(),
    );
    let spoofed_aux_req = CorrAuditRequestBuilder::empty(search_paths)
        .with_trusted_vetted("Trusted")
        .with_trusted_candidate("Trusted.MirModel")
        .with_trusted_candidate("Trusted.MirHelper")
        .with_trusted_candidate("Trusted.MirSemantics")
        .with_trusted_candidate("Trusted.MirSemantics.SubHelper")
        .with_corr_trusted_candidate("Trusted.Correspondence.Config")
        .with_corr_trusted_candidate("Trusted.Correspondence.Eval")
        .with_corr_trusted_candidate("Trusted.Correspondence")
        .with_corr_theory("Anneal.MirCorrespondenceProof")
        .with_vendor_miri("Miri.FakeStubs")
        .build();
    assert_policy_rejection(
        harness.run_audit(spoofed_aux_req),
        "correspondence-audit",
        "evalRefStep matcher auxiliary Trusted.Correspondence.evalRefStep.match_99 must be defined in the same module as Trusted.Correspondence.evalRefStep (Trusted.Correspondence.Eval), found Trusted.Correspondence.Config",
    );
}
