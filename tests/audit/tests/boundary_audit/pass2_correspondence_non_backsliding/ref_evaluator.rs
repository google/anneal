// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Reference-evaluator independence: required Miri primitives,
//! `RefAllowedStep` masking, and disallowed `Trusted` declarations.

use super::*;

pub(super) fn ref_evaluator_independence(
    harness: &mut CorrespondenceHarness,
    valid_proofs: ProofsSpec,
) {
    // 2b. `verifyRefEvaluatorIndependence` requires all 39 Miri primitives.
    harness.publish(&ClaimsSpec::valid(), &valid_proofs);
    harness.assert_default_rejected(
        "reference evaluator cone is missing required Miri primitive Miri.Interpreter.ExecutionMachine.step",
    );

    for missing_miri in [
        "Miri.Interpreter.ExecutionMachine.step",
        "Miri.Interpreter.OperandMachine.evalOperand",
        "Miri.Interpreter.ValidityVisitor.validatePlace",
        "Miri.Interpreter.Discriminant.readDiscriminant",
        "Miri.Interpreter.Discriminant.discriminantForVariant",
        "Miri.Interpreter.IntegerOps.binaryChar",
        "Miri.Interpreter.Cast.cast",
        "Miri.Interpreter.IntegerCast.cast",
        "Miri.Memory.ScalarInt.toChar",
        "Miri.Memory.ScalarInt.ofChar",
    ] {
        let kept = REQUIRED_MIRI_PRIMITIVES
            .iter()
            .copied()
            .filter(|prim| *prim != missing_miri)
            .collect::<Vec<_>>()
            .join(", ");
        harness.publish(
            &ClaimsSpec::valid().with_eval_ref_step(format!("let _ := ({kept}); 0")),
            &valid_proofs,
        );
        harness.assert_default_rejected(&format!(
            "reference evaluator cone is missing required Miri primitive {missing_miri}"
        ));
    }

    let all_miri_tuple = REQUIRED_MIRI_PRIMITIVES.join(", ");

    // 2b-ii. `RefAllowedStep` cannot mask omitting `ExecutionMachine.step`.
    harness.publish(
        &ClaimsSpec::valid().with_ref_allowed_step(format!(
            "let _ := ({all_miri_tuple}, Miri.Interpreter.ExecutionMachine.AllowedStep); 0"
        )),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator cone is missing required Miri primitive Miri.Interpreter.ExecutionMachine.step",
    );

    // 2b-iii. `RefAllowedStep` itself must reach `AllowedStep`.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            ))
            .with_ref_allowed_step("0"),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "RefAllowedStep cone is missing required Miri primitive Miri.Interpreter.ExecutionMachine.AllowedStep",
    );

    // 2b-iv. Reference evaluator cone must route panic hooks through
    // `PurePanicHooks.toMiriHooks` and `refPurePanicHooks`, reject direct
    // `Panic.Hooks.mk` and `Unwind.Hooks.mk` outside `toMiriHooks`, reject
    // `StepError.termination` anywhere in `refCone` outside `evalRefStep`, and
    // reject `StepError.{undefinedBehavior,termination}` inside `toMiriHooks`
    // and `refPurePanicHooks` (directly or via helpers).
    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!("let _ := ({all_miri_tuple}); 0")),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator cone is missing required panic-hook adapter Trusted.Correspondence.PurePanicHooks.toMiriHooks",
    );

    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!(
            "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks); 0"
        )),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator cone is missing required panic-hook instance Trusted.Correspondence.refPurePanicHooks",
    );

    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!(
            "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks, Miri.Interpreter.Panic.Hooks.mk); 0"
        )),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator declaration Trusted.Correspondence.evalRefStep illegally constructs Miri.Interpreter.Panic.Hooks.mk outside Trusted.Correspondence.PurePanicHooks.toMiriHooks",
    );

    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!(
            "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks, Miri.Interpreter.Unwind.Hooks.mk); 0"
        )),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator declaration Trusted.Correspondence.evalRefStep illegally constructs Miri.Interpreter.Unwind.Hooks.mk outside Trusted.Correspondence.PurePanicHooks.toMiriHooks",
    );

    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!(
            "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks, PurePanicHooks.ofLangItem); 0"
        )),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator declaration Trusted.Correspondence.evalRefStep illegally calls Trusted.Correspondence.PurePanicHooks.ofLangItem outside Trusted.Correspondence.refPurePanicHooks",
    );

    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!(
            "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks, PurePanicHooks.mk 0); 0"
        )),
        &valid_proofs,
    );
    harness.assert_default_rejected("outside Trusted.Correspondence.PurePanicHooks.ofLangItem");

    // An `opaque` declaration invoking `PurePanicHooks.mk` outside
    // `PurePanicHooks.ofLangItem` must also fail closed.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks, sneakyOpaqueHooks); 0"
            ))
            .with_replace(
                "def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem",
                "opaque sneakyOpaqueHooks : PurePanicHooks := PurePanicHooks.mk 0\n\
                 def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator declaration Trusted.Correspondence.sneakyOpaqueHooks illegally constructs",
    );

    // Replacing `structure PurePanicHooks` with a `def`/`abbrev` alias must
    // fail closed rather than silently disabling constructor isolation.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            ))
            .with_replace(
                "structure PurePanicHooks where\n  private mk ::\n  dummy : Nat\ndef PurePanicHooks.ofLangItem : PurePanicHooks := PurePanicHooks.mk 0",
                "structure RawPanicHooks where\n  dummy : Nat\nabbrev PurePanicHooks := RawPanicHooks\ndef PurePanicHooks.ofLangItem : PurePanicHooks := RawPanicHooks.mk 0",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.PurePanicHooks must be an inductive type (structure), not a definition or alias",
    );

    // Replacing `PurePanicHooks` with a zero-constructor `inductive` must also
    // fail closed rather than silently emptying `purePanicCtors`.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            ))
            .with_replace(
                "structure PurePanicHooks where\n  private mk ::\n  dummy : Nat\ndef PurePanicHooks.ofLangItem : PurePanicHooks := PurePanicHooks.mk 0\ndef PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0\ndef refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem",
                "inductive PurePanicHooks : Type\ndef PurePanicHooks.ofLangItem : Nat := 0\ndef PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0\ndef refPurePanicHooks : Nat := PurePanicHooks.ofLangItem",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.PurePanicHooks must be an inductive type with at least one constructor",
    );

    // Parameterizing `refPurePanicHooks` (directly or behind an `abbrev`
    // alias) must fail closed so callers outside `panicAdapterCone` (such as
    // `refExecutionConfig`) cannot pass higher-order `StepError` callbacks
    // through `driver.readImmediate`.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks (fun x => x)); 0"
            ))
            .with_replace(
                "def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem",
                "def refPurePanicHooks (_cb : Nat → Nat) : PurePanicHooks := PurePanicHooks.ofLangItem",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.refPurePanicHooks must be a closed nullary PurePanicHooks value",
    );

    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks (fun x => x)); 0"
            ))
            .with_replace(
                "def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem",
                "abbrev BadPanicFn := (Nat → Nat) → PurePanicHooks\n\
                 def refPurePanicHooks : BadPanicFn := fun _ => PurePanicHooks.ofLangItem",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.refPurePanicHooks must be a closed nullary PurePanicHooks value",
    );

    // Wrapping `refPurePanicHooks` in a non-`PurePanicHooks` nullary type
    // (e.g., a box structure that can embed callbacks) must fail closed.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            ))
            .with_replace(
                "def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem",
                "structure WrapPanicHooks where\n  inner : PurePanicHooks\n\
                 def refPurePanicHooks : WrapPanicHooks := ⟨PurePanicHooks.ofLangItem⟩",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.refPurePanicHooks must have WHNF type headed by Trusted.Correspondence.PurePanicHooks",
    );

    // Adding an extra (or defaulted `optParam`), polymorphic, or curried
    // return-type callback parameter to `PurePanicHooks.toMiriHooks` must fail
    // closed.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            ))
            .with_replace(
                "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
                "def PurePanicHooks.toMiriHooks (_override : Nat → Nat := fun x => x) : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.PurePanicHooks.toMiriHooks binder _override has disallowed domain",
    );

    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks (fun x => x), refPurePanicHooks); 0"
            ))
            .with_replace(
                "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
                "abbrev SneakyHooksRet := (Nat → Nat) → Miri.Interpreter.Panic.Hooks\n\
                 def PurePanicHooks.toMiriHooks : SneakyHooksRet := fun _ => let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected("Trusted.Correspondence.PurePanicHooks.toMiriHooks binder");

    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks (0 : Nat), refPurePanicHooks); 0"
            ))
            .with_replace(
                "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
                "def PurePanicHooks.toMiriHooks {α : Type} (_cb : α) : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
            )
            .with_replace(
                "PurePanicHooks.toMiriHooks = PurePanicHooks.toMiriHooks",
                "@PurePanicHooks.toMiriHooks Nat = @PurePanicHooks.toMiriHooks Nat",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.PurePanicHooks.toMiriHooks binder _cb has disallowed domain",
    );

    // Accepting more than one `PurePanicHooks` parameter on
    // `PurePanicHooks.toMiriHooks` must fail closed.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks refPurePanicHooks refPurePanicHooks); 0"
            ))
            .with_replace(
                "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
                "def PurePanicHooks.toMiriHooks (_a _b : PurePanicHooks) : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.PurePanicHooks.toMiriHooks may take at most one Trusted.Correspondence.PurePanicHooks parameter",
    );

    // Exceeding the 64-binder inspection fuel on `PurePanicHooks.toMiriHooks`
    // must fail closed rather than skipping validation of trailing binders.
    let many_type_binders =
        (0..65).map(|i| format!("(_t{i} : Type)")).collect::<Vec<_>>().join(" ");
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            ))
            .with_replace(
                "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
                format!(
                    "def PurePanicHooks.toMiriHooks {many_type_binders} : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0"
                ),
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.PurePanicHooks.toMiriHooks exceeded maximum binder inspection depth",
    );

    // Returning a wrapper structure (or `Prod`) that embeds a builder callback
    // instead of returning `Miri.Interpreter.Panic.Hooks` directly must fail
    // closed.
    harness.publish(
        &ClaimsSpec::valid()
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            ))
            .with_replace(
                "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
                "structure PanicHooksBox where\n  build : (Nat → Nat) → Miri.Interpreter.Panic.Hooks\n\
                 def PurePanicHooks.toMiriHooks : PanicHooksBox := ⟨fun _ => let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0⟩",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "Trusted.Correspondence.PurePanicHooks.toMiriHooks must have WHNF return type headed by Miri.Interpreter.Panic.Hooks",
    );

    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!(
            "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks, Miri.Input.EvalCallRuntime.panic); 0"
        )),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator cone illegally reaches vendored Miri panic/unwind hook constructor in Miri.Input.EvalCallRuntime.panic",
    );

    harness.publish(
        &ClaimsSpec::valid()
            .with_init_ref_state("Miri.Interpreter.StepError.termination")
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            )),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator declaration Trusted.Correspondence.initRefState illegally references Miri.Interpreter.StepError.termination outside Trusted.Correspondence.evalRefStep",
    );

    harness.publish(
        &ClaimsSpec::valid()
            .with_init_ref_state("Miri.Interpreter.StackError.localExpectedLive")
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            )),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator declaration Trusted.Correspondence.initRefState illegally references Miri.Interpreter.StackError.localExpectedLive outside Trusted.Correspondence.evalRefStep",
    );

    // Spoofed `evalRefStep.match_<N>` / `evalRefStep._sparseCasesOn_<N>`
    // auxiliaries cannot be called by `.repo` declarations outside
    // `evalRefStep` to bypass the `StepError.termination` /
    // `StackError.localExpectedLive` restriction.
    harness.publish(
        &ClaimsSpec::valid()
            .with_init_ref_state("evalRefStep.match_99")
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            ))
            .with_replace(
                "def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem",
                "def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem\n\
                 def evalRefStep.match_99 : Nat := Miri.Interpreter.StepError.termination",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator declaration Trusted.Correspondence.initRefState illegally calls evalRefStep matcher auxiliary Trusted.Correspondence.evalRefStep.match_99 outside Trusted.Correspondence.evalRefStep",
    );

    harness.publish(
        &ClaimsSpec::valid()
            .with_init_ref_state("evalRefStep._sparseCasesOn_99")
            .with_eval_ref_step(format!(
                "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
            ))
            .with_replace(
                "def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem",
                "def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem\n\
                 def evalRefStep._sparseCasesOn_99 : Nat := Miri.Interpreter.StackError.localExpectedLive",
            ),
        &valid_proofs,
    );
    harness.assert_default_rejected(
        "reference evaluator declaration Trusted.Correspondence.initRefState illegally calls evalRefStep matcher auxiliary Trusted.Correspondence.evalRefStep._sparseCasesOn_99 outside Trusted.Correspondence.evalRefStep",
    );

    for banned_err in [
        "Miri.Interpreter.StepError.undefinedBehavior",
        "Miri.Interpreter.StepError.termination",
        "Miri.Interpreter.StepError.stack",
        "Miri.Interpreter.StackError.localExpectedLive",
    ] {
        harness.publish(
            &ClaimsSpec::valid()
                .with_eval_ref_step(format!(
                    "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
                ))
                .with_replace(
                    "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
                    format!(
                        "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := ({banned_err}, Miri.Interpreter.Unwind.Hooks.mk); Miri.Interpreter.Panic.Hooks.mk 0"
                    ),
                ),
            &valid_proofs,
        );
        if banned_err == "Miri.Interpreter.StepError.termination"
            || banned_err == "Miri.Interpreter.StackError.localExpectedLive"
        {
            harness.assert_default_rejected(&format!(
                "reference evaluator declaration Trusted.Correspondence.PurePanicHooks.toMiriHooks illegally references {banned_err} outside Trusted.Correspondence.evalRefStep"
            ));
        } else {
            harness.assert_default_rejected(
                "Trusted.Correspondence.PurePanicHooks.toMiriHooks illegally references StepError.undefinedBehavior, StepError.termination, StepError.stack, or StackError.localExpectedLive",
            );
        }

        harness.publish(
            &ClaimsSpec::valid()
                .with_eval_ref_step(format!(
                    "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
                ))
                .with_replace(
                    "def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := Miri.Interpreter.Unwind.Hooks.mk; Miri.Interpreter.Panic.Hooks.mk 0",
                    format!(
                        "def sneakyPanicHelper : Nat := let _ := {banned_err}; 0\n\
                         def PurePanicHooks.toMiriHooks : Miri.Interpreter.Panic.Hooks := let _ := (sneakyPanicHelper, Miri.Interpreter.Unwind.Hooks.mk); Miri.Interpreter.Panic.Hooks.mk 0"
                    ),
                ),
            &valid_proofs,
        );
        if banned_err == "Miri.Interpreter.StepError.termination"
            || banned_err == "Miri.Interpreter.StackError.localExpectedLive"
        {
            harness.assert_default_rejected(&format!(
                "reference evaluator declaration Trusted.Correspondence.sneakyPanicHelper illegally references {banned_err} outside Trusted.Correspondence.evalRefStep"
            ));
        } else {
            harness.assert_default_rejected(
                "Trusted.Correspondence.PurePanicHooks.toMiriHooks illegally references StepError.undefinedBehavior, StepError.termination, StepError.stack, or StackError.localExpectedLive (via Trusted.Correspondence.sneakyPanicHelper)",
            );
        }

        harness.publish(
            &ClaimsSpec::valid()
                .with_eval_ref_step(format!(
                    "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); 0"
                ))
                .with_replace(
                    "def refPurePanicHooks : PurePanicHooks := PurePanicHooks.ofLangItem",
                    format!(
                        "def refPurePanicHooks : PurePanicHooks := let _ := {banned_err}; PurePanicHooks.ofLangItem"
                    ),
                ),
            &valid_proofs,
        );
        if banned_err == "Miri.Interpreter.StepError.termination"
            || banned_err == "Miri.Interpreter.StackError.localExpectedLive"
        {
            harness.assert_default_rejected(&format!(
                "reference evaluator declaration Trusted.Correspondence.refPurePanicHooks illegally references {banned_err} outside Trusted.Correspondence.evalRefStep"
            ));
        } else {
            harness.assert_default_rejected(
                "Trusted.Correspondence.PurePanicHooks.toMiriHooks illegally references StepError.undefinedBehavior, StepError.termination, StepError.stack, or StackError.localExpectedLive (via Trusted.Correspondence.refPurePanicHooks)",
            );
        }
    }

    // Reference evaluator cone must not reference disallowed `Trusted` decls.
    for (init_expr, step_expr, expected_const, expected_mod) in [
        (
            "0",
            "Trusted.MirSemantics.evalStep",
            "Trusted.MirSemantics.evalStep",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.evalArithOp",
            "Trusted.MirSemantics.evalArithOp",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.evalShiftOp",
            "Trusted.MirSemantics.evalShiftOp",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.jumpToBlock",
            "Trusted.MirSemantics.jumpToBlock",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.enumAdmitted",
            "Trusted.MirSemantics.enumAdmitted",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.tagBitsToDiscrBits",
            "Trusted.MirSemantics.tagBitsToDiscrBits",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.isZstEnumTy",
            "Trusted.MirSemantics.isZstEnumTy",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.findDiscrVariant?",
            "Trusted.MirSemantics.findDiscrVariant?",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.unlistedAnnealHelper",
            "Trusted.MirSemantics.unlistedAnnealHelper",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "Trusted.MirSemantics.subEvalHelper",
            "Trusted.MirSemantics.subEvalHelper",
            "Trusted.MirSemantics.SubHelper",
        ),
        (
            "0",
            "Trusted.MirHelper.siblingHelper",
            "Trusted.MirHelper.siblingHelper",
            "Trusted.MirHelper",
        ),
        (
            "Trusted.MirSemantics.initState",
            "0",
            "Trusted.MirSemantics.initState",
            "Trusted.MirSemantics",
        ),
        (
            "0",
            "transitiveSubHelper",
            "Trusted.MirSemantics.subEvalHelper",
            "Trusted.MirSemantics.SubHelper",
        ),
    ] {
        harness.publish(
            &ClaimsSpec::valid()
                .with_init_ref_state(init_expr)
                .with_eval_ref_step(format!(
                    "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); {step_expr}"
                )),
            &valid_proofs,
        );
        harness.assert_default_rejected(&format!(
            "reference evaluator cone illegally references disallowed Trusted declaration {expected_const} (defined in {expected_mod})"
        ));
    }

    // Referencing shared boundary data in `Trusted.MirModel` is admitted.
    harness.publish(
        &ClaimsSpec::valid().with_eval_ref_step(format!(
            "let _ := ({all_miri_tuple}, PurePanicHooks.toMiriHooks, refPurePanicHooks); Trusted.MirSemantics.sharedModelData"
        )),
        &valid_proofs,
    );
    let ok_req = harness.base_request().build();
    harness
        .run_audit(ok_req)
        .expect("Trusted.MirModel boundary data should be admitted in reference evaluator cone");
}
