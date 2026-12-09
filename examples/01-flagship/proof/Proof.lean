-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
import Init.Data.BitVec.Lemmas
import Init.Data.Nat.Lemmas
import Spec
public import Expected
import Anneal.MirWp
import Anneal.AiPcc.MirBridge

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirTotal Anneal.MirWp Anneal.AiPcc

private theorem execState_step {p : Program} {post : TerminalOut → Prop}
    {fuel : Nat} {s s' : State}
    (hStep : evalStep p 0 s = .step s')
    (hRest : execState p fuel s' post) :
    execState p (fuel + 1) s post := by
  unfold execState execOutcomeState Anneal.Framework.StepWp.execStepOutcome
    Anneal.Framework.StepWp.execStepPred
  dsimp only
  rw [hStep]
  exact hRest

private theorem execState_done {p : Program} {post : TerminalOut → Prop}
    {fuel : Nat} {s : State} {out : TerminalOut}
    (hDone : evalStep p 0 s = .done out) (hPost : post out) :
    execState p (fuel + 1) s post := by
  unfold execState execOutcomeState Anneal.Framework.StepWp.execStepOutcome
    Anneal.Framework.StepWp.execStepPred
  dsimp only
  rw [hDone]
  exact hPost

private theorem checkVal_u64_elim {v : Val}
    (h : checkVal v (.int .i64 false) = true) :
    ∃ b : BitVec 128,
      v = .scalar ⟨.i64, false, b⟩ ∧
      b.toNat < modPow2 (bitWidthComp .i64) := by
  cases v with
  | scalar sv =>
    cases sv with
    | mk w s b =>
      unfold checkVal Val.ty? ScalarVal.wf at h
      dsimp only at h
      cases hWf : (truncateBits w b == b) with
      | false =>
        rw [hWf] at h
        cases h
      | true =>
        rw [hWf] at h
        cases w with
        | i64 =>
          cases s with
          | false =>
            have hTrunc : truncateBits .i64 b = b := of_decide_eq_true hWf
            have hEq := truncateBits_eq_ofNat_wrapVal .i64 b
            rw [hTrunc] at hEq
            have hWrapLt : wrapVal (bitWidthComp .i64) b.toNat < modPow2 (bitWidthComp .i64) := by
              dsimp only [wrapVal]
              exact Nat.mod_lt _ (by decide)
            have h128 : wrapVal (bitWidthComp .i64) b.toNat < Nat.pow 2 128 :=
              Nat.lt_of_lt_of_le hWrapLt (modPow2_bitWidth_le_128 .i64)
            have hToNat : b.toNat = wrapVal (bitWidthComp .i64) b.toNat := by
              have hN := congrArg BitVec.toNat hEq
              rw [bitVec_toNat_ofNat_lt h128] at hN
              exact hN
            refine ⟨b, rfl, ?_⟩
            rw [hToNat]
            exact hWrapLt
          | true => cases h
        | i8 | i16 | i32 | i128 | isize => cases h
  | enumVal ety v =>
    unfold checkVal Val.ty? at h
    dsimp only at h
    cases hE : (enumAdmitted ety && v.blt ety.discriminants.length) <;>
      rw [hE] at h <;> cases h
  | tuple fields =>
    unfold checkVal Val.ty? at h
    cases fields with
    | nil => cases h
    | cons f1 r1 =>
      cases f1 <;> try cases h
      cases r1 with
      | nil => cases h
      | cons f2 r2 =>
        cases f2 <;> try cases h
        cases r2 with
        | cons _ _ => cases h
        | nil =>
          dsimp only at h
          rename_i sv _
          cases hWf : sv.wf <;> rw [hWf] at h <;> cases h
  | unit | bool _ | char _ | ordering _
  | ptr _ | slicePtr _ _ | array _ | bytes _ | rangeTo _ | rangeFrom _
  | range _ _ | optionVal _ | vec _ _ _ | boxPtr _ _ | adtVal _ _
  | dynPtr _ _ | dynMeta _ => cases h

private theorem exec_unchecked_sub (a b : BitVec 128)
    (hA : a.toNat < modPow2 (bitWidthComp .i64))
    (hB : b.toNat < modPow2 (bitWidthComp .i64))
    (hLe : b.toNat ≤ a.toNat) :
    execProg (entryProgForBody Captured.program 0) 10
      { args := [.scalar ⟨.i64, false, a⟩, .scalar ⟨.i64, false, b⟩] }
      (fun out =>
        out = .returned
          ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (a.toNat - b.toNat)⟩, ⟨[]⟩⟩) := by
  let entry := entryProgForBody Captured.program 0
  let va : Val := .scalar ⟨.i64, false, a⟩
  let vb : Val := .scalar ⟨.i64, false, b⟩
  let diff : BitVec 128 := BitVec.ofNat 128 (a.toNat - b.toNat)
  let vdiff : Val := .scalar ⟨.i64, false, diff⟩
  let op : SysrootNumOp := ⟨.uncheckedSub, .i64, false⟩
  have hDiffLt : a.toNat - b.toNat < modPow2 (bitWidthComp .i64) :=
    Nat.lt_of_le_of_lt (Nat.sub_le a.toNat b.toNat) hA
  have hDiff128 : a.toNat - b.toNat < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hDiffLt (modPow2_bitWidth_le_128 .i64)
  have hDiffToNat : diff.toNat = a.toNat - b.toNat :=
    bitVec_toNat_ofNat_lt hDiff128
  have hCheckA : checkVal va (.int .i64 false) = true := checkVal_uint_of_lt hA
  have hCheckB : checkVal vb (.int .i64 false) = true := checkVal_uint_of_lt hB
  have hCheckDiff : checkVal vdiff (.int .i64 false) = true := by
    apply checkVal_uint_of_lt
    rw [hDiffToNat]
    exact hDiffLt
  have hArgsMatch : checkArgsMatch [va, vb] [.int .i64 false, .int .i64 false] = true := by
    change (checkVal va (.int .i64 false) && (checkVal vb (.int .i64 false) && true)) = true
    rw [hCheckA, hCheckB]
    rfl
  have hSub : evalBinOp .subUnchecked va vb = .ok vdiff := by
    have hRaw := evalBinOp_uint_subUnchecked hA hB hLe
    have hWrap :
        wrapVal (bitWidthComp .i64) (modPow2 (bitWidthComp .i64) + a.toNat - b.toNat) =
          a.toNat - b.toNat := by
      dsimp only [wrapVal]
      rw [Nat.add_sub_assoc hLe (modPow2 (bitWidthComp .i64)),
          nat_add_mod_self_left, nat_mod_eq_of_lt hDiffLt]
    rw [hWrap] at hRaw
    exact hRaw
  let mkF (bi si : Nat) (locs : List LocalSlot) : FrameState :=
    { defId := 0, blockIdx := bi, stmtIdx := si, locals := locs }
  let mkS (fs : List FrameState) : State :=
    { frames := fs, callerMem := ⟨[]⟩, mem := entryMemory }
  let s0 := mkS [mkF 0 0 [.immediate none, .immediate (some va), .immediate (some vb), .dead, .dead]]
  let s1 := mkS [mkF 0 1 [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .dead]]
  let s2 := mkS [mkF 0 2 [.immediate none, .immediate (some va), .immediate (some vb), .immediate (some va), .dead]]
  let s3 := mkS [mkF 0 3 [.immediate none, .immediate (some va), .immediate (some vb), .immediate (some va), .immediate none]]
  let s4 := mkS [mkF 0 4 [.immediate none, .immediate (some va), .immediate (some vb), .immediate (some va), .immediate (some vb)]]
  let caller4 := mkF 0 4 [.immediate none, .immediate (some va), .immediate (some vb), .immediate none, .immediate none]
  let callee0 : FrameState :=
    { defId := 0, blockIdx := 0, stmtIdx := 0,
      locals := [.immediate none, .immediate (some va), .immediate (some vb)],
      sysrootOp? := some op, retDst? := some ⟨0, []⟩, retTarget? := some 1 }
  let callee1 : FrameState :=
    { callee0 with stmtIdx := 1, locals := [.immediate (some vdiff), .immediate (some va), .immediate (some vb)] }
  let s5 := mkS [callee0, caller4]
  let s6 := mkS [callee1, caller4]
  let s7 := mkS [mkF 1 0 [.immediate (some vdiff), .immediate (some va), .immediate (some vb), .immediate none, .immediate none]]
  let s8 := mkS [mkF 1 1 [.immediate (some vdiff), .immediate (some va), .immediate (some vb), .immediate none, .dead]]
  let s9 := mkS [mkF 1 2 [.immediate (some vdiff), .immediate (some va), .immediate (some vb), .dead, .dead]]
  have hInit : initState entry { args := [va, vb] } = .ok s0 := by
    change (if (!checkArgsMatch [va, vb] [.int .i64 false, .int .i64 false]) = true then
      Except.error FaultKind.unsupported else Except.ok s0) = Except.ok s0
    rw [hArgsMatch]
    rfl
  have hStep1 : evalStep entry 0 s0 = .step s1 := rfl
  have hStep2 : evalStep entry 0 s1 = .step s2 := by
    change attachCallers [] (match (if (!checkVal va (.int .i64 false)) = true then
        Except.error FaultKind.unsupported
      else Except.ok (([LocalSlot.immediate none, LocalSlot.immediate (some va), LocalSlot.immediate (some vb), LocalSlot.immediate (some va), LocalSlot.dead] : List LocalSlot), entryMemory)) with
      | .error k => StepResult.fault k
      | .ok (locs, m) => StepResult.step ({ frames := [mkF 0 2 locs], callerMem := ⟨[]⟩, mem := m } : State)) = .step s2
    rw [hCheckA]
    rfl
  have hStep3 : evalStep entry 0 s2 = .step s3 := rfl
  have hStep4 : evalStep entry 0 s3 = .step s4 := by
    change attachCallers [] (match (if (!checkVal vb (.int .i64 false)) = true then
        Except.error FaultKind.unsupported
      else Except.ok (([LocalSlot.immediate none, LocalSlot.immediate (some va), LocalSlot.immediate (some vb), LocalSlot.immediate (some va), LocalSlot.immediate (some vb)] : List LocalSlot), entryMemory)) with
      | .error k => StepResult.fault k
      | .ok (locs, m) => StepResult.step ({ frames := [mkF 0 4 locs], callerMem := ⟨[]⟩, mem := m } : State)) = .step s4
    rw [hCheckB]
    rfl
  have hStep5 : evalStep entry 0 s4 = .step s5 := rfl
  have hStep6 : evalStep entry 0 s5 = .step s6 := by
    change attachCallers [caller4] (match (match evalBinOp .subUnchecked va vb with
      | .error k => Except.error k
      | .ok res => Except.ok (res, ([LocalSlot.immediate none, LocalSlot.immediate (some va), LocalSlot.immediate (some vb)] : List LocalSlot), entryMemory)) with
      | .error k => StepResult.fault k
      | .ok (val, locsAfterRval, memAfterRval) =>
        match writePlace locsAfterRval memAfterRval 0 (.int .i64 false) val with
        | .error k => StepResult.fault k
        | .ok (locs, m) => StepResult.step ({ frames := [{ callee0 with stmtIdx := 1, locals := locs }], callerMem := ⟨[]⟩, mem := m } : State)) = .step s6
    rw [hSub]
    change attachCallers [caller4] (match (if (!checkVal vdiff (.int .i64 false)) = true then
        Except.error FaultKind.unsupported
      else Except.ok (([LocalSlot.immediate (some vdiff), LocalSlot.immediate (some va), LocalSlot.immediate (some vb)] : List LocalSlot), entryMemory)) with
      | .error k => StepResult.fault k
      | .ok (locs, m) => StepResult.step ({ frames := [{ callee0 with stmtIdx := 1, locals := locs }], callerMem := ⟨[]⟩, mem := m } : State)) = .step s6
    rw [hCheckDiff]
    rfl
  have hStep7 : evalStep entry 0 s6 = .step s7 := by
    change (match (if (!checkVal vdiff (.int .i64 false)) = true then
        Except.error FaultKind.unsupported
      else Except.ok (([LocalSlot.immediate (some vdiff), LocalSlot.immediate (some va), LocalSlot.immediate (some vb), LocalSlot.immediate none, LocalSlot.immediate none] : List LocalSlot), entryMemory)) with
      | .error k => StepResult.fault k
      | .ok (locs, m) => StepResult.step ({ frames := [mkF 1 0 locs], callerMem := ⟨[]⟩, mem := m } : State)) = .step s7
    rw [hCheckDiff]
    rfl
  have hStep8 : evalStep entry 0 s7 = .step s8 := rfl
  have hStep9 : evalStep entry 0 s8 = .step s9 := rfl
  have hStep10 : evalStep entry 0 s9 = .done (.returned ⟨vdiff, ⟨[]⟩⟩) := rfl
  unfold execProg
  rw [hInit]
  exact execState_step hStep1 <|
    execState_step hStep2 <|
    execState_step hStep3 <|
    execState_step hStep4 <|
    execState_step hStep5 <|
    execState_step hStep6 <|
    execState_step hStep7 <|
    execState_step hStep8 <|
    execState_step hStep9 <|
    execState_done hStep10 rfl

private theorem unchecked_sub_core (lhs rhs : ScalarVal)
    (hValid : ValidEntryArgs Captured.body_0 [.scalar lhs, .scalar rhs])
    (hSafe : rhs.bits.toNat ≤ lhs.bits.toNat) :
    let expected : TerminalOut :=
      .returned
        ⟨.scalar ⟨.i64, false, BitVec.ofNat 128 (lhs.bits.toNat - rhs.bits.toNat)⟩, ⟨[]⟩⟩
    let entry := entryProgForBody Captured.program 0
    WellFormed entry { args := [.scalar lhs, .scalar rhs] } ∧
      SatisfiesPost entry { args := [.scalar lhs, .scalar rhs] } (fun out => out = expected) ∧
      (¬ Diverges entry { args := [.scalar lhs, .scalar rhs] }) ∧
      Behavior entry { args := [.scalar lhs, .scalar rhs] } expected := by
  have hArgs :
      (checkVal (.scalar lhs) (.int .i64 false) &&
        (checkVal (.scalar rhs) (.int .i64 false) && true)) = true := hValid
  cases hC1 : checkVal (.scalar lhs) (.int .i64 false) with
  | false => rw [hC1] at hArgs; cases hArgs
  | true =>
    rw [hC1] at hArgs
    cases hC2 : checkVal (.scalar rhs) (.int .i64 false) with
    | false => rw [hC2] at hArgs; cases hArgs
    | true =>
      have ⟨a, hV1, hA⟩ := checkVal_u64_elim hC1
      have ⟨b, hV2, hB⟩ := checkVal_u64_elim hC2
      have hLhs : lhs = ⟨.i64, false, a⟩ := Val.scalar.inj hV1
      have hRhs : rhs = ⟨.i64, false, b⟩ := Val.scalar.inj hV2
      subst hLhs hRhs
      have hExec := exec_unchecked_sub a b hA hB hSafe
      have ⟨hPost, hTerm, out, hBeh, hEq⟩ :=
        wellFormed_and_spec_of_wp (entryProgForBody Captured.program 0)
          { args := [.scalar ⟨.i64, false, a⟩, .scalar ⟨.i64, false, b⟩] } 10 _
          (wpProg_of_execProg hExec)
      exact ⟨hPost.1, hPost, hTerm, hEq ▸ hBeh⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro defId body hFound
    cases defId with
    | zero =>
      have hEq : Captured.body_0 = body := Option.some.inj hFound
      subst hEq
      refine ⟨hFound, rfl, fun args hValid hSafe => ?_⟩
      have hS : Spec.uncheckedSubSafety args := hSafe rfl
      cases args with
      | nil => exact False.elim hS
      | cons v1 rest =>
        cases rest with
        | nil => cases v1 <;> exact False.elim hS
        | cons v2 tail =>
          cases tail with
          | cons _ _ => cases v1 <;> cases v2 <;> exact False.elim hS
          | nil =>
            cases v1 with
            | scalar lhs =>
              cases v2 with
              | scalar rhs => exact (unchecked_sub_core lhs rhs hValid hS).1
              | _ => exact False.elim hS
            | _ => exact False.elim hS
    | succ _ => cases hFound
  · intro args hValid hSafe
    cases args with
    | nil => exact False.elim hSafe
    | cons v1 rest =>
      cases rest with
      | nil => cases v1 <;> exact False.elim hSafe
      | cons v2 tail =>
        cases tail with
        | cons _ _ => cases v1 <;> cases v2 <;> exact False.elim hSafe
        | nil =>
          cases v1 with
          | scalar lhs =>
            cases v2 with
            | scalar rhs => exact (unchecked_sub_core lhs rhs hValid hSafe).2
            | _ => exact False.elim hSafe
          | _ => exact False.elim hSafe

end Proof
