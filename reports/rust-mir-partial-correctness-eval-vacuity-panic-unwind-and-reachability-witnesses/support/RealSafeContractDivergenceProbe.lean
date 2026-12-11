module
public import Trusted.MirSemantics

@[expose] public section

namespace RealSafeContractDivergenceProbe

open Trusted.MirAst Trusted.MirSemantics

/-- Real MIR `Body` for `pub fn div_loop(_a: usize, _b: usize) -> usize { loop {} }`:
a single basic block with empty statements and `TerminatorKind.goto 0`. -/
noncomputable def loopBody : Body := {
  argumentCount := 2
  locals := [.int .isize false, .int .isize false, .int .isize false]
  basicBlocks := [{ statements := [], terminator := .goto 0, cleanup := false }]
  isUnsafe := false
  identity := "rust-path-v1::div_loop"
  isExternal := false
  abi := .rust
}

/-- Real Profile v2 `Program` wrapping `loopBody` under `--panic abort`. -/
noncomputable def loopProg : Program := {
  bodies := [loopBody]
  entryDefId := 0
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit
  overflowChecks := false
  panicStrategy := .abort
  hasLocalPanicHandler := false
}

/-- A strict `SafeContractV2` with `EffectMaskV2.noAbort` (`allowAbort := false`,
`noUnwind := true`) and an IMPOSSIBLE `postReturn := fun _ _ => False`! -/
noncomputable def strictNoAbortFalseContract : SafeContractV2 := {
  behaviorPre := fun _ => True
  effects := EffectMaskV2.noAbort
  postReturn := fun _ _ => False
  postAbort := fun _ _ => False
  postUnwind := fun _ _ => False
}

private def hasLoopFrame (s : State) : Prop :=
  ∃ locals, s.frames = [{ defId := 0, blockIdx := 0, stmtIdx := 0, locals := locals }]

private theorem validChoice_zero {s : State} (hF : hasLoopFrame s) :
    ValidChoiceV2 loopProg s 0 := by
  rcases hF with ⟨locals, hEq⟩
  cases s with
  | mk frames callerMem mem =>
    dsimp only at hEq
    subst hEq
    rfl

private theorem validChoice_eq_zero {s : State} {c : Choice}
    (hF : hasLoopFrame s) (hVc : ValidChoiceV2 loopProg s c) : c = 0 := by
  rcases hF with ⟨locals, hEq⟩
  cases s with
  | mk frames callerMem mem =>
    dsimp only at hEq
    subst hEq
    exact hVc

private theorem step_self {s : State} (hF : hasLoopFrame s) :
    evalStepV2Choice loopProg 0 s = .step s := by
  rcases hF with ⟨locals, hEq⟩
  cases s with
  | mk frames callerMem mem =>
    dsimp only at hEq
    subst hEq
    rfl

private theorem stepV2_self {s : State} {res : StepResult State TerminalOut}
    (hF : hasLoopFrame s) (hStep : StepV2 loopProg s res) : res = .step s := by
  rcases hStep with ⟨c, hVc, hEval⟩
  have hEq0 := validChoice_eq_zero hF hVc
  subst hEq0
  have hS : evalStepV2Choice loopProg 0 s = .step s := step_self hF
  rw [hS] at hEval
  exact hEval.symm

private theorem reaches_self {s₀ s : State}
    (hF : hasLoopFrame s₀) (hR : ReachesV2 loopProg s₀ s) : s = s₀ := by
  induction hR with
  | refl => rfl
  | tail _ hStep ih =>
    rw [ih] at hStep
    have hEq := stepV2_self hF hStep
    cases hEq
    rfl

private theorem init_ok_of_valid (q : Query) (hVal : ValidEntryArgsV2 loopBody q) :
    ∃ s₀ : State, initStateV2 loopProg q = .ok s₀ ∧ hasLoopFrame s₀ := by
  rcases hVal with ⟨hMem, hArgs, hRefs, hDisj, _⟩
  have hParams : ((loopBody.locals.drop 1).take loopBody.argumentCount) =
      [.int .isize false, .int .isize false] := rfl
  have hEntryMem :
      entryMemoryForArgsV2 q.callerMem [.int .isize false, .int .isize false] q.args =
      entryMemoryWithCaller q.callerMem := rfl
  have hInit :
      initStateV2 loopProg q =
        if !validCallerMemory q.callerMem then .error .unsupported
        else if !checkArgsMatchV2 q.args [.int .isize false, .int .isize false] then
          .error .unsupported
        else if !refsValidInMemList (entryMemoryWithCaller q.callerMem)
              [.int .isize false, .int .isize false] q.args ||
            !spansPairwiseDisjoint
              (valueAccessSpansList (entryMemoryWithCaller q.callerMem)
                [.int .isize false, .int .isize false] q.args) then
          .error .undefined
        else
          .ok {
            frames := [{
              defId := 0
              blockIdx := 0
              stmtIdx := 0
              locals := initLocalsLoop loopBody q.args 0 loopBody.locals
            }]
            callerMem := q.callerMem
            mem := entryMemoryWithCaller q.callerMem
          } := rfl
  rw [hInit]
  change validCallerMemory q.callerMem = true at hMem
  change checkArgsMatchV2 q.args [.int .isize false, .int .isize false] = true at hArgs
  change refsValidInMemList (entryMemoryWithCaller q.callerMem)
      [.int .isize false, .int .isize false] q.args = true at hRefs
  change spansPairwiseDisjoint
      (valueAccessSpansList (entryMemoryWithCaller q.callerMem)
        [.int .isize false, .int .isize false] q.args) = true at hDisj
  rw [hMem, hArgs, hRefs, hDisj]
  exact ⟨_, rfl, _, rfl⟩

/-- `loopProg` literally satisfies `Trusted.MirSemantics.BodySatisfiesSafeContractV2`
against `strictNoAbortFalseContract` (`EffectMaskV2.noAbort`, `postReturn := False`)! -/
theorem real_BodySatisfiesSafeContractV2_vacuous_on_loop :
    BodySatisfiesSafeContractV2 loopProg 0 loopBody strictNoAbortFalseContract := by
  refine ⟨rfl, rfl, ?_⟩
  intro q hVal _
  rcases init_ok_of_valid q hVal with ⟨s₀, hInit, hF⟩
  have hWF : WellFormedV2 (entryProgForBody loopProg 0) q := by
    change WellFormedV2 loopProg q
    refine ⟨⟨s₀, hInit, ?_⟩, ?_⟩
    · intro s hR
      rw [reaches_self hF hR]
      exact ⟨0, validChoice_zero hF⟩
    · intro k hFault
      unfold ReachesResultV2 at hFault
      rw [hInit] at hFault
      rcases hFault with ⟨s, hR, hStep⟩
      rw [reaches_self hF hR] at hStep
      have hEq := stepV2_self hF hStep
      cases hEq
  refine ⟨hWF, ?_⟩
  intro out hBeh
  change ReachesResultV2 loopProg q (.done out) at hBeh
  unfold ReachesResultV2 at hBeh
  rw [hInit] at hBeh
  rcases hBeh with ⟨s, hR, hStep⟩
  rw [reaches_self hF hR] at hStep
  have hEq := stepV2_self hF hStep
  cases hEq

/-- And `loopProg` ALSO satisfies `UnitTheoremV2` with `property := BodySatisfiesSafeContractV2 ...`! -/
theorem real_UnitTheoremV2_vacuous_on_loop :
    UnitTheoremV2 {
      program := loopProg
      specs := {
        safety := fun _ _ => True
        property := fun p =>
          match Trusted.MirSemantics.getElem? p.bodies 0 with
          | some b => BodySatisfiesSafeContractV2 p 0 b strictNoAbortFalseContract
          | none => False
      }
    } := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, real_BodySatisfiesSafeContractV2_vacuous_on_loop⟩
  intro defId body hGet
  cases defId with
  | zero =>
    cases hGet
    refine ⟨rfl, rfl, ?_⟩
    intro q hVal _
    exact (real_BodySatisfiesSafeContractV2_vacuous_on_loop.2.2 q hVal trivial).1
  | succ n =>
    cases n <;> cases hGet

#print axioms real_BodySatisfiesSafeContractV2_vacuous_on_loop
#print axioms real_UnitTheoremV2_vacuous_on_loop

end RealSafeContractDivergenceProbe

end
