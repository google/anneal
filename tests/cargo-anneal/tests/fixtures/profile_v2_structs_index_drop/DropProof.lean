-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Spec
import Expected
import Anneal.MirWp.Execution

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

/-! ## Body 0: `first::<u8>` -/

private theorem executes_first (b0 b1 : BitVec 128)
    (h0 : truncateBits .i8 b0 = b0)
    (h1 : truncateBits .i8 b1 = b1) :
    Executes Captured.body_0
      (mkState 0 0 (initLocalsLoop Captured.body_0
        [.scalar ⟨.i8, false, b0⟩, .scalar ⟨.i8, false, b1⟩] 0 Captured.body_0.locals))
      (.scalar ⟨.i8, false, b0⟩) := by
  have hInit :
      initLocalsLoop Captured.body_0
        [.scalar ⟨.i8, false, b0⟩, .scalar ⟨.i8, false, b1⟩] 0
        Captured.body_0.locals =
      [.immediate none,
       .immediate (some (.scalar ⟨.i8, false, b0⟩)),
       .immediate (some (.scalar ⟨.i8, false, b1⟩))] := rfl
  rw [hInit]
  have hCheck : checkVal (.scalar ⟨.i8, false, b0⟩) (.int .i8 false) = true :=
    checkVal_int_iff.mpr ⟨b0, rfl, h0⟩
  have hWrite :
      writePlace
        [.immediate none,
         .immediate none,
         .immediate (some (.scalar ⟨.i8, false, b1⟩))]
        entryMemory 0 (.int .i8 false) (.scalar ⟨.i8, false, b0⟩) =
      .ok ([.immediate (some (.scalar ⟨.i8, false, b0⟩)),
            .immediate none,
            .immediate (some (.scalar ⟨.i8, false, b1⟩))],
           entryMemory) := by
    unfold writePlace
    rw [ite_bool_false (by rw [hCheck]; rfl)]
    rfl
  -- bb0 stmt 0: `_0 = move _1`
  have hStep0 :
      evalStep (bodyProg Captured.body_0) 0
        (mkState 0 0
          [.immediate none,
           .immediate (some (.scalar ⟨.i8, false, b0⟩)),
           .immediate (some (.scalar ⟨.i8, false, b1⟩))]) =
      .step (mkState 0 1
        [.immediate (some (.scalar ⟨.i8, false, b0⟩)),
         .immediate none,
         .immediate (some (.scalar ⟨.i8, false, b1⟩))]) := by
    change
      (match writePlace
        [.immediate none,
         .immediate none,
         .immediate (some (.scalar ⟨.i8, false, b1⟩))]
        entryMemory 0 (.int .i8 false) (.scalar ⟨.i8, false, b0⟩)
       with
       | .error k => StepResult.fault k
       | .ok (ls, mem) =>
         StepResult.step
           ({ frames := [{ defId := 0, blockIdx := 0, stmtIdx := 1, locals := ls }]
              callerMem := ⟨[]⟩
              mem := mem } : State)) = _
    rw [hWrite]
    rfl
  -- bb0 terminator: elided `drop(_2)` -> `goto bb1`, then bb1: `return`
  have _ := h1
  exact .next hStep0 (.next rfl (.ret rfl))

/-! ## Top-Level Unit Verification Theorem -/

theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro id body found
    cases id with
    | zero =>
      injection found with hEq
      subst hEq
      refine bodyVerified_of_safe rfl rfl (fun args valid _ => ?_)
      unfold ValidEntryArgs at valid
      change checkArgsMatch args [.int .i8 false, .int .i8 false] = true at valid
      rw [checkArgsMatch_cons_iff] at valid
      let ⟨v0, rest, hCons0, hv0, hRest⟩ := valid
      rw [checkArgsMatch_cons_iff] at hRest
      let ⟨v1, rest2, hCons1, hv1, hNil⟩ := hRest
      rw [checkArgsMatch_nil_iff] at hNil
      subst hCons0; subst hCons1; subst hNil
      rw [checkVal_int_iff] at hv0
      rw [checkVal_int_iff] at hv1
      let ⟨b0, hv0Eq, h0⟩ := hv0
      let ⟨b1, hv1Eq, h1⟩ := hv1
      subst hv0Eq; subst hv1Eq
      exact executes_safe (executes_first b0 b1 h0 h1)
    | succ id => cases found
  · refine ⟨Captured.body_0, rfl, fun b0 b1 h0 h1 => ?_⟩
    exact behavior_of_returns rfl rfl
      (by
        unfold ValidEntryArgs
        change checkArgsMatch
          [.scalar ⟨.i8, false, b0⟩, .scalar ⟨.i8, false, b1⟩]
          [.int .i8 false, .int .i8 false] = true
        rw [checkArgsMatch_cons_iff]
        refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b0, rfl, h0⟩, ?_⟩
        rw [checkArgsMatch_cons_iff]
        exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b1, rfl, h1⟩, rfl⟩)
      (executes_returns (executes_first b0 b1 h0 h1))

end Proof
