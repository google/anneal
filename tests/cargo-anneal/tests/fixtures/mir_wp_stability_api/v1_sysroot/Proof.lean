-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Expected
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem args_inv {args : List Val}
    (hMatch : checkArgsMatch args [.int .i8 false, .int .i8 false] = true) :
    ∃ b₁ b₂ : BitVec 128,
      args = [.scalar ⟨.i8, false, b₁⟩, .scalar ⟨.i8, false, b₂⟩] ∧
      truncateBits .i8 b₁ = b₁ ∧
      truncateBits .i8 b₂ = b₂ := by
  rw [checkArgsMatch_cons_iff] at hMatch
  let ⟨v₁, r₁, hC₁, hv₁, hR₁⟩ := hMatch
  rw [checkArgsMatch_cons_iff] at hR₁
  let ⟨v₂, r₂, hC₂, hv₂, hR₂⟩ := hR₁
  rw [checkArgsMatch_nil_iff] at hR₂
  subst hC₁ hC₂ hR₂
  let ⟨b₁, hb₁, hT₁⟩ := checkVal_int_iff.mp hv₁
  let ⟨b₂, hb₂, hT₂⟩ := checkVal_int_iff.mp hv₂
  subst hb₁ hb₂
  exact ⟨b₁, b₂, rfl, hT₁, hT₂⟩

private noncomputable def wrapSum (b₁ b₂ : BitVec 128) : Val :=
  .scalar ⟨.i8, false,
    truncateBits .i8
      (bvOfInt 128
        (decodeScalar ⟨.i8, false, b₁⟩ + decodeScalar ⟨.i8, false, b₂⟩))⟩

private theorem write_i8_ok {ls ls' : List LocalSlot} {lid : LocalId}
    {v : Val} {old : Option Val}
    (hCheck : checkVal v (.int .i8 false) = true)
    (hOld : Trusted.MirSemantics.getElem? ls lid = some (.immediate old))
    (hSet : Trusted.MirSemantics.setElem? ls lid (.immediate (some v)) =
      some ls') :
    writePlace ls entryMemory lid (.int .i8 false) v = .ok (ls', entryMemory) := by
  unfold writePlace
  rw [ite_bool_false (by rw [hCheck]; rfl), hOld, hSet]

private theorem reaches_trans {p : Program} {s₁ s₂ s₃ : State}
    (h12 : Reaches p s₁ s₂) (h23 : Reaches p s₂ s₃) : Reaches p s₁ s₃ := by
  induction h23 with
  | refl => exact h12
  | tail _ hStep ih => exact .tail ih hStep

private theorem prefix_wrap_add (b₁ b₂ : BitVec 128)
    (hT₁ : truncateBits .i8 b₁ = b₁) (hT₂ : truncateBits .i8 b₂ = b₂) :
    let v₁ : Val := .scalar ⟨.i8, false, b₁⟩
    let v₂ : Val := .scalar ⟨.i8, false, b₂⟩
    let prg := entryProgForBody Captured.program 0
    let s₀ : State := {
      frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0,
                   locals := [.immediate none, .immediate (some v₁),
                              .immediate (some v₂), .dead, .dead] }]
      callerMem := ⟨[]⟩, mem := entryMemory }
    let s₁ : State := {
      frames := [{ defId := 0, blockIdx := 0, stmtIdx := 1,
                   locals := [.immediate none, .immediate (some v₁),
                              .immediate (some v₂), .immediate none, .dead] }]
      callerMem := ⟨[]⟩, mem := entryMemory }
    let s₂ : State := {
      frames := [{ defId := 0, blockIdx := 0, stmtIdx := 2,
                   locals := [.immediate none, .immediate (some v₁),
                              .immediate (some v₂), .immediate (some v₁),
                              .dead] }]
      callerMem := ⟨[]⟩, mem := entryMemory }
    let s₃ : State := {
      frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3,
                   locals := [.immediate none, .immediate (some v₁),
                              .immediate (some v₂), .immediate (some v₁),
                              .immediate none] }]
      callerMem := ⟨[]⟩, mem := entryMemory }
    let s₄ : State := {
      frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4,
                   locals := [.immediate none, .immediate (some v₁),
                              .immediate (some v₂), .immediate (some v₁),
                              .immediate (some v₂)] }]
      callerMem := ⟨[]⟩, mem := entryMemory }
    initState prg { args := [v₁, v₂] } = .ok s₀ ∧
    evalStep prg 0 s₀ = .step s₁ ∧
    evalStep prg 0 s₁ = .step s₂ ∧
    evalStep prg 0 s₂ = .step s₃ ∧
    evalStep prg 0 s₃ = .step s₄ := by
  let v₁ : Val := .scalar ⟨.i8, false, b₁⟩
  let v₂ : Val := .scalar ⟨.i8, false, b₂⟩
  have hCheck₁ : checkVal v₁ (.int .i8 false) = true :=
    checkVal_int_iff.mpr ⟨b₁, rfl, hT₁⟩
  have hCheck₂ : checkVal v₂ (.int .i8 false) = true :=
    checkVal_int_iff.mpr ⟨b₂, rfl, hT₂⟩
  have hValid : ValidEntryArgs Captured.body_0 [v₁, v₂] := by
    unfold ValidEntryArgs
    change checkArgsMatch [v₁, v₂] [.int .i8 false, .int .i8 false] = true
    rw [checkArgsMatch_cons_iff]
    refine ⟨v₁, [v₂], rfl, hCheck₁, ?_⟩
    rw [checkArgsMatch_cons_iff]
    exact ⟨v₂, [], rfl, hCheck₂, rfl⟩
  have hInit :=
    initState_entryProgForBody (p := Captured.program) (defId := 0)
      (body := Captured.body_0) (args := [v₁, v₂]) rfl rfl hValid
  have hStep1 :
      evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 1,
                       locals := [.immediate none, .immediate (some v₁),
                                  .immediate (some v₂), .immediate none,
                                  .dead] }]
          callerMem := ⟨[]⟩, mem := entryMemory } =
      .step {
        frames := [{ defId := 0, blockIdx := 0, stmtIdx := 2,
                     locals := [.immediate none, .immediate (some v₁),
                                .immediate (some v₂), .immediate (some v₁),
                                .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory } := by
    have hW := write_i8_ok hCheck₁
      (ls := [.immediate none, .immediate (some v₁), .immediate (some v₂),
              .immediate none, .dead])
      (lid := 3) (old := none)
      (ls' := [.immediate none, .immediate (some v₁), .immediate (some v₂),
               .immediate (some v₁), .dead]) rfl rfl
    change (match writePlace _ entryMemory 3 (.int .i8 false) v₁ with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({
          frames := [{ defId := 0, blockIdx := 0, stmtIdx := 2, locals := ls }]
          callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW]
  have hStep3 :
      evalStep (entryProgForBody Captured.program 0) 0
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 3,
                       locals := [.immediate none, .immediate (some v₁),
                                  .immediate (some v₂), .immediate (some v₁),
                                  .immediate none] }]
          callerMem := ⟨[]⟩, mem := entryMemory } =
      .step {
        frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4,
                     locals := [.immediate none, .immediate (some v₁),
                                .immediate (some v₂), .immediate (some v₁),
                                .immediate (some v₂)] }]
        callerMem := ⟨[]⟩, mem := entryMemory } := by
    have hW := write_i8_ok hCheck₂
      (ls := [.immediate none, .immediate (some v₁), .immediate (some v₂),
              .immediate (some v₁), .immediate none])
      (lid := 4) (old := none)
      (ls' := [.immediate none, .immediate (some v₁), .immediate (some v₂),
               .immediate (some v₁), .immediate (some v₂)]) rfl rfl
    change (match writePlace _ entryMemory 4 (.int .i8 false) v₂ with
      | .error k => StepResult.fault k
      | .ok (ls, m) => StepResult.step ({
          frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4, locals := ls }]
          callerMem := ⟨[]⟩, mem := m } : State)) = _
    rw [hW]
  exact ⟨hInit, rfl, hStep1, rfl, hStep3⟩

private theorem exec_wrap_add (b₁ b₂ : BitVec 128)
    (hT₁ : truncateBits .i8 b₁ = b₁) (hT₂ : truncateBits .i8 b₂ = b₂) :
    execProg (entryProgForBody Captured.program 0) 10
      { args := [.scalar ⟨.i8, false, b₁⟩, .scalar ⟨.i8, false, b₂⟩] }
      (fun out => out = .returned ⟨wrapSum b₁ b₂, ⟨[]⟩⟩) := by
  let v₁ : Val := .scalar ⟨.i8, false, b₁⟩
  let v₂ : Val := .scalar ⟨.i8, false, b₂⟩
  let vRes : Val := wrapSum b₁ b₂
  let ⟨hInit, hS0, hS1, hS2, hS3⟩ := prefix_wrap_add b₁ b₂ hT₁ hT₂
  unfold execProg
  rw [hInit]
  refine stepV1_exec_step hS0 (stepV1_exec_step hS1
    (stepV1_exec_step hS2 (stepV1_exec_step hS3 ?_)))
  have hBin : evalBinOp (sysrootNumBinOp .wrappingAdd) v₁ v₂ = .ok vRes :=
    evalBinOp_add_eq (w := .i8) (s := false) (b₁ := b₁) (b₂ := b₂)
  have hResChk : checkVal vRes (.int .i8 false) = true :=
    checkVal_int_iff.mpr ⟨_, rfl, truncateBits_idem .i8 _⟩
  refine stepV1_sysrootNum_exec_ok
    (body := Captured.body_0)
    (v1 := v₁) (v2 := v₂) (resVal := vRes)
    (callerLocals1 := [.immediate none, .immediate (some v₁),
                       .immediate (some v₂), .immediate none,
                       .immediate none])
    (callerLocals2 := [.immediate (some vRes), .immediate (some v₁),
                       .immediate (some v₂), .immediate none,
                       .immediate none])
    (oldOpt := none)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hBin hResChk rfl ?_
  refine stepV1_exec_step (s' := {
    frames := [{ defId := 0, blockIdx := 1, stmtIdx := 1,
                 locals := [.immediate (some vRes), .immediate (some v₁),
                            .immediate (some v₂), .immediate none, .dead] }]
    callerMem := ⟨[]⟩, mem := entryMemory }) rfl ?_
  refine stepV1_exec_step (s' := {
    frames := [{ defId := 0, blockIdx := 1, stmtIdx := 2,
                 locals := [.immediate (some vRes), .immediate (some v₁),
                            .immediate (some v₂), .dead, .dead] }]
    callerMem := ⟨[]⟩, mem := entryMemory }) rfl ?_
  exact stepV1_exec_done rfl rfl

private theorem sysroot_wp_and_reaches_api_check (b₁ b₂ : BitVec 128) :
    wpOutcomeState (entryProgForBody Captured.program 0)
        (fun out => out = .returned ⟨wrapSum b₁ b₂, ⟨[]⟩⟩) (fun _ => False) 6
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4,
                       locals := [.immediate none,
                                  .immediate (some (.scalar ⟨.i8, false, b₁⟩)),
                                  .immediate (some (.scalar ⟨.i8, false, b₂⟩)),
                                  .immediate (some (.scalar ⟨.i8, false, b₁⟩)),
                                  .immediate (some (.scalar ⟨.i8, false, b₂⟩))] }]
          callerMem := ⟨[]⟩
          mem := entryMemory } ∧
      Reaches (entryProgForBody Captured.program 0)
        { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4,
                       locals := [.immediate none,
                                  .immediate (some (.scalar ⟨.i8, false, b₁⟩)),
                                  .immediate (some (.scalar ⟨.i8, false, b₂⟩)),
                                  .immediate (some (.scalar ⟨.i8, false, b₁⟩)),
                                  .immediate (some (.scalar ⟨.i8, false, b₂⟩))] }]
          callerMem := ⟨[]⟩
          mem := entryMemory }
        { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 0,
                       locals := [.immediate (some (wrapSum b₁ b₂)),
                                  .immediate (some (.scalar ⟨.i8, false, b₁⟩)),
                                  .immediate (some (.scalar ⟨.i8, false, b₂⟩)),
                                  .immediate none, .immediate none] }]
          callerMem := ⟨[]⟩
          mem := entryMemory } := by
  let v₁ : Val := .scalar ⟨.i8, false, b₁⟩
  let v₂ : Val := .scalar ⟨.i8, false, b₂⟩
  let vRes : Val := wrapSum b₁ b₂
  have hBin : evalBinOp (sysrootNumBinOp .wrappingAdd) v₁ v₂ = .ok vRes :=
    evalBinOp_add_eq (w := .i8) (s := false) (b₁ := b₁) (b₂ := b₂)
  have hResChk : checkVal vRes (.int .i8 false) = true :=
    checkVal_int_iff.mpr ⟨_, rfl, truncateBits_idem .i8 _⟩
  refine ⟨?_, ?_⟩
  · refine stepV1_sysrootNum_ok
      (body := Captured.body_0)
      (v1 := v₁) (v2 := v₂) (resVal := vRes)
      (callerLocals1 := [.immediate none, .immediate (some v₁),
                         .immediate (some v₂), .immediate none,
                         .immediate none])
      (callerLocals2 := [.immediate (some vRes), .immediate (some v₁),
                         .immediate (some v₂), .immediate none,
                         .immediate none])
      (oldOpt := none)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hBin hResChk rfl
      (wpOutcomeState_of_execOutcomeState ?_)
    refine stepV1_exec_step rfl (stepV1_exec_step rfl ?_)
    exact stepV1_exec_done rfl rfl
  · exact stepV1_sysrootNum_reaches
      (body := Captured.body_0)
      (v1 := v₁) (v2 := v₂) (resVal := vRes)
      (callerLocals1 := [.immediate none, .immediate (some v₁),
                         .immediate (some v₂), .immediate none,
                         .immediate none])
      (callerLocals2 := [.immediate (some vRes), .immediate (some v₁),
                         .immediate (some v₂), .immediate none,
                         .immediate none])
      (oldOpt := none)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hBin hResChk rfl

private theorem wp_wrap_add (b₁ b₂ : BitVec 128)
    (hT₁ : truncateBits .i8 b₁ = b₁) (hT₂ : truncateBits .i8 b₂ = b₂) :
    wpProg (entryProgForBody Captured.program 0) 10
      { args := [.scalar ⟨.i8, false, b₁⟩, .scalar ⟨.i8, false, b₂⟩] }
      (fun out => out = .returned ⟨wrapSum b₁ b₂, ⟨[]⟩⟩) := by
  let ⟨hInit, hS0, hS1, hS2, hS3⟩ := prefix_wrap_add b₁ b₂ hT₁ hT₂
  have hExec : execProg (entryProgForBody Captured.program 0) 10
      { args := [.scalar ⟨.i8, false, b₁⟩, .scalar ⟨.i8, false, b₂⟩] }
      (fun out => out = .returned ⟨wrapSum b₁ b₂, ⟨[]⟩⟩) := by
    unfold execProg
    rw [hInit]
    exact stepV1_exec_step hS0 (stepV1_exec_step hS1
      (stepV1_exec_step hS2 (stepV1_exec_step hS3
        (execOutcomeState_of_wpOutcomeState
          (sysroot_wp_and_reaches_api_check b₁ b₂).1))))
  exact wpProg_of_execProg hExec

private theorem behavior_wrap_add (b₁ b₂ : BitVec 128)
    (hT₁ : truncateBits .i8 b₁ = b₁) (hT₂ : truncateBits .i8 b₂ = b₂) :
    Behavior (entryProgForBody Captured.program 0)
      { args := [.scalar ⟨.i8, false, b₁⟩, .scalar ⟨.i8, false, b₂⟩] }
      (.returned ⟨wrapSum b₁ b₂, ⟨[]⟩⟩) := by
  let v₁ : Val := .scalar ⟨.i8, false, b₁⟩
  let v₂ : Val := .scalar ⟨.i8, false, b₂⟩
  let vRes : Val := wrapSum b₁ b₂
  let ⟨hInit, hS0, hS1, hS2, hS3⟩ := prefix_wrap_add b₁ b₂ hT₁ hT₂
  unfold Behavior ReachesResult
  rw [hInit]
  have hPre : Reaches (entryProgForBody Captured.program 0)
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 0,
                     locals := [.immediate none, .immediate (some v₁),
                                .immediate (some v₂), .dead, .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory }
      { frames := [{ defId := 0, blockIdx := 0, stmtIdx := 4,
                     locals := [.immediate none, .immediate (some v₁),
                                .immediate (some v₂), .immediate (some v₁),
                                .immediate (some v₂)] }]
        callerMem := ⟨[]⟩, mem := entryMemory } :=
    .tail (.tail (.tail (.tail (.refl _)
      ⟨0, rfl, hS0⟩) ⟨0, rfl, hS1⟩) ⟨0, rfl, hS2⟩) ⟨0, rfl, hS3⟩
  have hPost : Reaches (entryProgForBody Captured.program 0)
      { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 0,
                     locals := [.immediate (some vRes), .immediate (some v₁),
                                .immediate (some v₂), .immediate none,
                                .immediate none] }]
        callerMem := ⟨[]⟩, mem := entryMemory }
      { frames := [{ defId := 0, blockIdx := 1, stmtIdx := 2,
                     locals := [.immediate (some vRes), .immediate (some v₁),
                                .immediate (some v₂), .dead, .dead] }]
        callerMem := ⟨[]⟩, mem := entryMemory } :=
    .tail (.tail (.refl _) ⟨0, rfl, rfl⟩) ⟨0, rfl, rfl⟩
  exact ⟨_, reaches_trans hPre
    (reaches_trans (sysroot_wp_and_reaches_api_check b₁ b₂).2 hPost),
    ⟨0, rfl, rfl⟩⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hBody
    cases defId with
    | zero =>
      injection hBody with hEq
      subst hEq
      refine ⟨rfl, rfl, fun args hValid _ => ?_⟩
      let ⟨b₁, b₂, hArgs, hT₁, hT₂⟩ := args_inv hValid
      subst hArgs
      have hWfExec :=
        (spec_and_behavior_of_wp_eq
          (wpProg_of_execProg (exec_wrap_add b₁ b₂ hT₁ hT₂))).1
      have hWfWp := (spec_and_behavior_of_wp_eq (wp_wrap_add b₁ b₂ hT₁ hT₂)).1
      exact ⟨hWfExec.1, hWfWp.2⟩
    | succ _ => cases hBody
  · refine ⟨Captured.body_0, rfl, fun b₁ b₂ hT₁ hT₂ => ?_⟩
    exact behavior_wrap_add b₁ b₂ hT₁ hT₂

end Proof
