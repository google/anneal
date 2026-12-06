-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module

prelude
public import Anneal.MirSymExec.V2
public import Anneal.MirSymExec.V2.Canaries.Common

/-!
# `BinTreeLocals`, Auto-Cuts, Loops & Mid-Block `cutSites` Canaries (`Anneal.MirSymExec.V2.Canaries.LoopsAndCuts`)

Exercises 64-local `BinTreeLocals` scaling, `auto_cut_blocks` diamond and
loop-header detection, modular counted loop verification, mid-block
`cutSites` pausing/continuation, and `.zeroSized` constant evaluation
(Canaries 14–15).
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2

/-! ## Canary 14: `BinTreeLocals` 64 Locals, `auto_cut_blocks`, & Loop Proof -/

@[expose] def bigFrameBody : Body :=
  mkCanaryBody "canary::big_64_locals"
    (List.replicate 64 u32Ty) 1
    [ { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))]
        terminator := .return_ } ]

private theorem canary_64_locals_ok :
    symExecTreeV2 bigFrameBody SymCutConfigV2.empty 10
        (initSymFrameV2 0 bigFrameBody) [] =
      .ok (.ret u32Ty (.arg 0) [.checkVal (.arg 0) u32Ty] .entry) := rfl

@[expose] noncomputable def mkDiamondBlocks (n : Nat) : Nat → List BasicBlock :=
  Nat.rec (motive := fun _ => Nat → List BasicBlock)
    (fun _ => [{ statements := [], terminator := .return_ }])
    (fun _ ih base =>
      let bSplit : BasicBlock :=
        { statements := []
        , terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, base + 1)], base + 2⟩ }
      let bL : BasicBlock := { statements := [], terminator := .goto (base + 3) }
      let bR : BasicBlock := { statements := [], terminator := .goto (base + 3) }
      bSplit :: bL :: bR :: ih (base + 3))
    n

@[expose] noncomputable def diamond5Body : Body :=
  mkCanaryBody "canary::diamond_32_paths" [u32Ty, .bool] 1
    ({ statements := [.assign ⟨0, []⟩ (.use (.constant ⟨u32Ty, .scalar (BitVec.ofNat 128 0)⟩))]
       terminator := .goto 1 } :: mkDiamondBlocks 5 1)

/-- Pin the exact join-cut output of `auto_cut_blocks` on `diamond5Body` at
threshold `16` (terminal join `16` exceeds `16` paths) and threshold `2`
(interior joins `7` and `13` are cut, exercising the reset-to-1 flow twice). -/
private theorem canary_auto_cut_diamond_exact :
    auto_cut_blocks diamond5Body 16 true = [16] ∧
    auto_cut_blocks diamond5Body 2 true = [7, 13] :=
  ⟨rfl, rfl⟩

@[expose] def loopCountBody : Body :=
  mkCanaryBody "canary::countdown_loop"
    [u16Ty, u16Ty, .bool] 1
    [ { statements := [.storageLive 2]
        terminator := .goto 1 }
    , { statements :=
          [.assign ⟨2, []⟩ (.binaryOp .gt (.copy ⟨1, []⟩)
            (.constant ⟨u16Ty, .scalar (BitVec.ofNat 128 0)⟩))]
        terminator := .switchInt (.move ⟨2, []⟩) ⟨[(0, 3)], 2⟩ }
    , { statements :=
          [.assign ⟨1, []⟩ (.binaryOp .sub (.copy ⟨1, []⟩)
            (.constant ⟨u16Ty, .scalar (BitVec.ofNat 128 1)⟩))]
        terminator := .goto 1 }
    , { statements :=
          [.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩)), .storageDead 2]
        terminator := .return_ } ]

@[expose] def loopCountProg : Program := mkCanaryProg loopCountBody

private theorem canary_auto_cut_loop_detects_hdr :
    auto_cut_blocks loopCountBody 64 true = [1] := rfl

private def countdownInv (cm0 : CallerMemory) (n : Nat) (s : State) : Prop :=
  n ≤ 65535 ∧
  LoopHeadV2 [] (frameV2 0 0 0 []) 1
    (fun ls cm m =>
      cm = cm0 ∧
      m = entryMemoryWithCaller cm0 ∧
      ls = [.immediate none,
            .immediate (some (.scalar ⟨.i16, false, BitVec.ofNat 128 n⟩)),
            .immediate none])
    s

@[expose] noncomputable def countdownSymFrame (sv : SymValV2) : SymFrameV2 :=
  { defId := 0
    blockIdx := 1
    stmtIdx := 0
    locals := binTreeOfList [.uninit u16Ty, .val sv, .uninit .bool]
    mem := .entry }

private theorem canary_countdown_step_tree (sv : SymValV2) :
    symExecFromCutStepV2 loopCountBody { cutBlocks := [1], cutCalls := [] } 10
        (countdownSymFrame sv) [] =
      .ok (.splitBool
        (.binOp .gt sv (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩)))
        [ .checkVal
            (.binOp .gt sv (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩)))
            .bool ]
        (.ret u16Ty sv [.checkVal sv u16Ty] .entry)
        (.cutBlock 1
          (countdownSymFrame
            (.binOp .sub sv (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 1⟩))))
          [ .checkVal
              (.binOp .sub sv (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 1⟩)))
              u16Ty ])) :=
  rfl

private theorem u16_ofNat_trunc {k : Nat} (hLe : k ≤ 65535) :
    truncateBits .i16 (BitVec.ofNat 128 k) = BitVec.ofNat 128 k := by
  apply truncateBits_of_toNat_lt
  have hLt128 : k < Nat.pow 2 128 := Nat.lt_trans (Nat.lt_succ_of_le hLe) (by decide)
  rw [bv_toNat_ofNat_of_lt hLt128]
  exact Nat.lt_succ_of_le hLe

private theorem u16_ofNat_decode {k : Nat} (hLe : k ≤ 65535) :
    decodeScalar ⟨.i16, false, BitVec.ofNat 128 k⟩ = Int.ofNat k := by
  unfold decodeScalar
  dsimp only
  have hLt128 : k < Nat.pow 2 128 := Nat.lt_trans (Nat.lt_succ_of_le hLe) (by decide)
  rw [u16_ofNat_trunc hLe, bv_toNat_ofNat_of_lt hLt128, ite_bool_false rfl]

theorem canary_countdown_loop_verified (q : Query)
    (hValid : ValidEntryArgsV2 loopCountBody q)
    (sv : ScalarVal) (hArgs : q.args = [.scalar sv]) :
    WellFormedV2 (entryProgForBody loopCountProg 0) q ∧
    SatisfiesPostV2 (entryProgForBody loopCountProg 0) q
      (fun o => o = .returned ⟨.scalar ⟨.i16, false, 0⟩, q.callerMem⟩) ∧
    ¬ DivergesV2 (entryProgForBody loopCountProg 0) q ∧
    ∃ out, BehaviorV2 (entryProgForBody loopCountProg 0) q out ∧
      out = .returned ⟨.scalar ⟨.i16, false, 0⟩, q.callerMem⟩ := by
  have hMatch : checkArgsMatchV2 [.scalar sv] [u16Ty] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  let ⟨sv', hSvEq, hSvW, hSvS, hSvWf⟩ :=
    checkValV2_int_inv ((Bool.and_eq_true _ _).mp hMatch).1
  cases hSvEq
  have hTruncSv : truncateBits .i16 sv.bits = sv.bits := by
    unfold ScalarVal.wf at hSvWf; rw [hSvW] at hSvWf; exact eq_of_beq hSvWf
  have hLe65535 : sv.bits.toNat ≤ 65535 := by
    have hLt : sv.bits.toNat < intWidthModulus .i16 := by
      rw [← hTruncSv, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
    exact Nat.le_of_lt_succ hLt
  have hArgLen : ∀ k, k < loopCountBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.scalar sv, rfl⟩
    | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
  have hEntryTree :
      symExecTreeV2 loopCountBody (SymCutConfigV2.auto loopCountBody) 10
          (initSymFrameV2 0 loopCountBody) [] =
        .ok (.cutBlock 1
          { defId := 0
            blockIdx := 1
            stmtIdx := 0
            locals := binTreeOfList [.uninit u16Ty, .val (.arg 0), .uninit .bool]
            mem := .entry }
          []) := rfl
  have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
      some (.scalar sv) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hBvSv : BitVec.ofNat 128 sv.bits.toNat = sv.bits := by
    apply bitVec_eq_of_toNat_eq; exact bv_toNat_ofNat_of_lt sv.bits.isLt
  have hFrConc0 :
      ({ defId := 0, blockIdx := 1, stmtIdx := 0
         locals := binTreeOfList [.uninit u16Ty, .val (.arg 0), .uninit .bool]
         mem := .entry } : SymFrameV2).concretize q.args q.callerMem =
        some (frameV2 0 1 0 [.immediate none, .immediate (some (.scalar sv)),
          .immediate none]) := by
    dsimp only [SymFrameV2.concretize, SymFrameV2.concretizeFrom, concretizeLocalsV2, concretizeLocalsV2From]
    rw [binTreeToListMapOpt_ofList]
    dsimp only [listMapOpt, List.foldr, SymSlotV2.concretize, SymSlotV2.concretizeFrom]
    rw [show (SymValV2.arg 0).evalFrom q.args (entryMemoryWithCaller q.callerMem) =
      some (.scalar sv) from hEv0]; rfl
  let loopPost : TerminalOut → Prop :=
    fun o => o = .returned ⟨.scalar ⟨.i16, false, 0⟩, q.callerMem⟩
  let loopExit : State → Prop :=
    fun s =>
      s = stateV2 (frameV2 0 1 0 [.immediate none,
        .immediate (some (.scalar ⟨.i16, false, 0⟩)), .immediate none])
        q.callerMem (entryMemoryWithCaller q.callerMem)
  have hEntryHolds :
      SymTreeHoldsV2 (entryProgForBody loopCountProg 0) q loopPost
        (fun _ fr ms =>
          countdownInv q.callerMem sv.bits.toNat (stateV2 fr q.callerMem ms) ∨
          loopExit (stateV2 fr q.callerMem ms))
        (fun _ _ _ _ _ _ => False)
        (.cutBlock 1
          { defId := 0
            blockIdx := 1
            stmtIdx := 0
            locals := binTreeOfList [.uninit u16Ty, .val (.arg 0), .uninit .bool]
            mem := .entry }
          []) := by
    refine ⟨trivial, entryMemoryWithCaller q.callerMem, _, rfl, hFrConc0, ?_⟩
    refine Or.inl ⟨hLe65535, ?_⟩
    refine loopHeadV2_of_symCut rfl rfl rfl ⟨rfl, rfl, ?_⟩
    cases sv with
    | mk sw ss sb =>
      dsimp only at hSvW hSvS hBvSv
      subst hSvW; subst hSvS
      change [LocalSlot.immediate none, .immediate (some (.scalar ⟨.i16, false, sb⟩)),
          .immediate none] =
        [.immediate none, .immediate (some (.scalar ⟨.i16, false,
            BitVec.ofNat 128 sb.toNat⟩)), .immediate none]
      rw [hBvSv]
  have hExitRuns : ∀ s, loopExit s →
      RunsV2 (entryProgForBody loopCountProg 0) loopPost s := by
    intro s hS
    rw [hS]
    let sv0 : SymValV2 := .conc (.scalar ⟨.i16, false, 0⟩)
    have hCond0 :
        (SymValV2.binOp .gt sv0 (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩))).evalInMem
            q.args q.callerMem = some (.bool false) := by
      rw [SymValV2.evalInMem_binOp, SymValV2.evalInMem_conc, SymValV2.evalInMem_conc]
      dsimp only [sv0, valBinOp?, evalBinOp]
      rw [u16_ofNat_decode (Nat.zero_le 65535)]
      rfl
    have hHoldsExit :
        SymTreeHoldsV2 (entryProgForBody loopCountProg 0) q loopPost
          (fun _ _ _ => False) (fun _ _ _ _ _ _ => False)
          (.splitBool
            (.binOp .gt sv0 (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩)))
            [ .checkVal
                (.binOp .gt sv0 (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩)))
                .bool ]
            (.ret u16Ty sv0 [.checkVal sv0 u16Ty] .entry)
            (.cutBlock 1
              (countdownSymFrame
                (.binOp .sub sv0 (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 1⟩))))
              [ .checkVal
                  (.binOp .sub sv0 (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 1⟩)))
                  u16Ty ])) := by
      refine ⟨⟨⟨.bool false, hCond0, rfl⟩, trivial⟩, false, hCond0, ?_, fun hT => by cases hT⟩
      intro _
      refine ⟨⟨⟨.scalar ⟨.i16, false, 0⟩, rfl, rfl⟩, trivial⟩,
        entryMemoryWithCaller q.callerMem, _, rfl, rfl, rfl, rfl, ?_⟩
      change TerminalOut.returned
          ⟨.scalar ⟨.i16, false, 0⟩,
           extractCallerMemory q.callerMem (entryMemoryWithCaller q.callerMem)⟩ =
        TerminalOut.returned ⟨.scalar ⟨.i16, false, 0⟩, q.callerMem⟩
      rw [extractCallerMemory_entry q.callerMem hValid.1]
    have hConcExit :
        concretizeLocalsV2 q.args q.callerMem (countdownSymFrame sv0).locals =
          some [.immediate none,
            .immediate (some (.scalar ⟨.i16, false, 0⟩)), .immediate none] := by
      dsimp only [countdownSymFrame, concretizeLocalsV2, concretizeLocalsV2From]
      rw [binTreeToListMapOpt_ofList]
      dsimp only [listMapOpt, List.foldr, SymSlotV2.concretize, SymSlotV2.concretizeFrom]
      rfl
    let ⟨fExit, hWpExit⟩ := symExecFromCutStepV2_wpUntilOkV2
      (p := entryProgForBody loopCountProg 0) (body := loopCountBody) (q := q)
      (cuts := { cutBlocks := [1], cutCalls := [] }) (stop := fun _ => False)
      (post := loopPost) hValid.1
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      rfl rfl rfl hConcExit (canary_countdown_step_tree sv0) hHoldsExit
    exact wpUntilV2_to_runsV2 ⟨fExit, hWpExit⟩ (fun _ hF => False.elim hF)
  have hBase : ∀ s, countdownInv q.callerMem 0 s → loopExit s := by
    intro s ⟨_, hHead⟩
    let ⟨ls, cm, m, hEqS, hEqCm, hEqMs, hLs⟩ := hHead.elim
    subst hEqCm; subst hEqMs; subst hLs; rw [hEqS]
    rfl
  have hStep : ∀ n s, countdownInv q.callerMem (n + 1) s →
      ∃ fStep, wpUntilOkV2 (entryProgForBody loopCountProg 0)
        (fun s' => countdownInv q.callerMem n s' ∨ loopExit s') loopPost fStep s := by
    intro n s ⟨hLeN1, hHead⟩
    let ⟨ls, cm, m, hEqS, hEqCm, hEqMs, hLs⟩ := hHead.elim
    subst hEqCm; subst hEqMs; subst hLs; rw [hEqS]
    have hNLe : n ≤ 65535 := Nat.le_trans (Nat.le_succ n) hLeN1
    have h0Le : 0 ≤ 65535 := Nat.zero_le 65535
    have h1Le : 1 ≤ 65535 := by decide
    let svN : SymValV2 := .conc (.scalar ⟨.i16, false, BitVec.ofNat 128 (n + 1)⟩)
    let subSv : SymValV2 := .binOp .sub svN (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 1⟩))
    have hCondTrue :
        (SymValV2.binOp .gt svN (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩))).evalInMem
            q.args q.callerMem = some (.bool true) := by
      rw [SymValV2.evalInMem_binOp, SymValV2.evalInMem_conc, SymValV2.evalInMem_conc]
      dsimp only [svN, valBinOp?, evalBinOp]
      rw [u16_ofNat_decode hLeN1, u16_ofNat_decode h0Le]
      have hShift : BinOp.gt.isShift = false := rfl
      have hTyOk : (!(IntWidth.beq .i16 .i16 && (false == false))) = false := rfl
      rw [ite_bool_false hShift, ite_bool_false hTyOk]
      have hGt : Int.ofNat (n + 1) > Int.ofNat 0 :=
        (int_ofNat_lt_iff 0 (n + 1)).mpr (Nat.zero_lt_succ n)
      dsimp only
      rw [decide_eq_true hGt]
    have hEvSub :
        subSv.evalInMem q.args q.callerMem =
          some (.scalar ⟨.i16, false, BitVec.ofNat 128 n⟩) := by
      dsimp only [subSv, svN]
      rw [SymValV2.evalInMem_binOp, SymValV2.evalInMem_conc,
        SymValV2.evalInMem_conc]
      dsimp only [valBinOp?, evalBinOp]
      rw [u16_ofNat_decode hLeN1, u16_ofNat_decode h1Le]
      have hShift : BinOp.sub.isShift = false := rfl
      have hTyOk : (!(IntWidth.beq .i16 .i16 && (false == false))) = false := rfl
      rw [ite_bool_false hShift, ite_bool_false hTyOk]
      dsimp only [evalArithOp, truncateScalar]
      have hDiv : (false && (Int.ofNat 1 == 0)) = false := rfl
      have hMin : (false && false &&
          (Int.ofNat (n + 1) == signedMinInt .i16 &&
           Int.ofNat 1 == Neg.neg 1)) = false := rfl
      rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
      dsimp only
      have hSubEq : Int.ofNat (n + 1) - Int.ofNat 1 = Int.ofNat n := by
        rw [int_ofNat_sub_of_le (Nat.succ_pos n)]
        rfl
      have hGe0 : ¬ (Int.ofNat n < 0) :=
        fun h => Nat.not_lt_zero n ((int_ofNat_lt_iff n 0).mp h)
      have hLt128N : n < Nat.pow 2 128 := Nat.lt_trans (Nat.lt_succ_of_le hNLe) (by decide)
      have hLt128I : ¬ (Int.ofNat n ≥ HPow.hPow (2 : Int) 128) := by
        intro hGe
        have hLePow : Nat.pow 2 128 ≤ n := (int_ofNat_le_iff (Nat.pow 2 128) n).mp hGe
        exact Nat.not_le_of_gt hLt128N hLePow
      have hBvNat : bvOfInt 128 (Int.ofNat n) = BitVec.ofNat 128 n :=
        bitVec_eq_of_toNat_eq (bvOfInt_ofNat_toNat 128 n)
      have hTruncN := u16_ofNat_trunc hNLe
      have hUnchk : BinOp.sub.isUnchecked = false := rfl
      have hOv : BinOp.sub.isOverflowing = false := rfl
      rw [hSubEq, hBvNat, hTruncN, decide_eq_false hGe0, decide_eq_false hLt128I,
        hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_false hOv]
    have hChkSub : checkValV2 (.scalar ⟨.i16, false, BitVec.ofNat 128 n⟩) u16Ty = true := by
      have hWf : ScalarVal.wf ⟨.i16, false, BitVec.ofNat 128 n⟩ = true := by
        unfold ScalarVal.wf
        dsimp only
        rw [u16_ofNat_trunc hNLe]
        exact beq_refl_of_iff (fun a b => a == b)
          (fun a b => ⟨eq_of_beq, fun h => by subst h; exact beq_self_eq_true a⟩) _
      dsimp only [u16Ty, checkValV2, checkVal, Val.ty?]
      rw [hWf, ite_bool_true rfl]
      rfl
    have hFrConcSub :
        (countdownSymFrame subSv).concretize q.args q.callerMem =
          some (frameV2 0 1 0 [.immediate none,
            .immediate (some (.scalar ⟨.i16, false, BitVec.ofNat 128 n⟩)),
            .immediate none]) := by
      dsimp only [countdownSymFrame, SymFrameV2.concretize, SymFrameV2.concretizeFrom, concretizeLocalsV2, concretizeLocalsV2From]
      rw [binTreeToListMapOpt_ofList]
      dsimp only [listMapOpt, List.foldr, SymSlotV2.concretize, SymSlotV2.concretizeFrom]
      rw [show subSv.evalFrom q.args (entryMemoryWithCaller q.callerMem) =
        some (.scalar ⟨.i16, false, BitVec.ofNat 128 n⟩) from hEvSub]
      rfl
    have hHoldsStep :
        SymTreeHoldsV2 (entryProgForBody loopCountProg 0) q loopPost
          (fun _ fr ms =>
            countdownInv q.callerMem n (stateV2 fr q.callerMem ms) ∨
            loopExit (stateV2 fr q.callerMem ms))
          (fun _ _ _ _ _ _ => False)
          (.splitBool
            (.binOp .gt svN (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩)))
            [ .checkVal
                (.binOp .gt svN (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 0⟩)))
                .bool ]
            (.ret u16Ty svN [.checkVal svN u16Ty] .entry)
            (.cutBlock 1 (countdownSymFrame subSv) [.checkVal subSv u16Ty])) := by
      refine ⟨⟨⟨.bool true, hCondTrue, rfl⟩, trivial⟩, true, hCondTrue,
        (fun hF => by cases hF), ?_⟩
      intro _
      refine ⟨⟨⟨_, hEvSub, hChkSub⟩, trivial⟩,
        entryMemoryWithCaller q.callerMem, _, rfl, hFrConcSub, ?_⟩
      exact Or.inl ⟨hNLe, loopHeadV2_of_symCut rfl rfl rfl ⟨rfl, rfl, rfl⟩⟩
    have hConcIn :
        concretizeLocalsV2 q.args q.callerMem (countdownSymFrame svN).locals =
          some [.immediate none,
            .immediate (some (.scalar ⟨.i16, false, BitVec.ofNat 128 (n + 1)⟩)),
            .immediate none] := by
      dsimp only [countdownSymFrame, concretizeLocalsV2, concretizeLocalsV2From]
      rw [binTreeToListMapOpt_ofList]
      dsimp only [listMapOpt, List.foldr, SymSlotV2.concretize, SymSlotV2.concretizeFrom]
      rfl
    exact symExecFromCutStepV2_wpUntilOkV2
      (p := entryProgForBody loopCountProg 0) (body := loopCountBody) (q := q)
      (cuts := { cutBlocks := [1], cutCalls := [] })
      (stop := fun s' => countdownInv q.callerMem n s' ∨ loopExit s')
      (post := loopPost) hValid.1
      (fun _ _ _ h => ⟨0, wpUntilV2_stop h⟩) (fun _ _ _ _ _ _ h => False.elim h)
      rfl rfl rfl hConcIn (canary_countdown_step_tree svN) hHoldsStep
  exact runsV2_of_symCutLoop_countdown
    (p := loopCountProg) (defId := 0) (body := loopCountBody) (q := q)
    (cuts := SymCutConfigV2.auto loopCountBody) (entryFuel := 10)
    (n0 := sv.bits.toNat) (Inv := countdownInv q.callerMem) (Exit := loopExit)
    (post := loopPost)
    (onCutBlock := fun _ fr ms =>
      countdownInv q.callerMem sv.bits.toNat (stateV2 fr q.callerMem ms) ∨
      loopExit (stateV2 fr q.callerMem ms))
    (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen hEntryTree
    (fun _ _ _ h => h) (fun _ _ _ _ _ _ h => False.elim h)
    hEntryHolds hBase hStep hExitRuns

/-! ## Canary 15: Mid-Block `cutSites` and `.zeroSized` Constants -/

@[expose] def zstCutBody : Body :=
  mkCanaryBody "canary::zst_cut" [u32Ty, u32Ty, .unit] 1
    [ { statements :=
          [ .storageLive 2
          , .assign ⟨2, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))
          , .assign ⟨0, []⟩ (.use (.copy ⟨1, []⟩))
          , .storageDead 2 ]
        terminator := .return_ } ]

@[expose] def zstCutProg : Program := mkCanaryProg zstCutBody

@[expose] noncomputable def zstCutMidFrame : SymFrameV2 :=
  { defId := 0
  , blockIdx := 0
  , stmtIdx := 2
  , locals := binTreeOfList [.uninit u32Ty, .val (.arg 0), .val (.conc .unit)]
  , mem := .entry }

theorem canary_zst_unit_returns :
    symExecTreeV2 zstCutBody SymCutConfigV2.empty 10
        (initSymFrameV2 0 zstCutBody) [] =
      .ok (.ret u32Ty (.arg 0)
        [ .checkVal (.conc .unit) .unit
        , .checkVal (.arg 0) u32Ty ] .entry) := rfl

theorem canary_cutSites_midblock :
    symExecTreeV2 zstCutBody { cutSites := [(0, 2)] } 10
        (initSymFrameV2 0 zstCutBody) [] =
      .ok (.cutBlock 0 zstCutMidFrame [ .checkVal (.conc .unit) .unit ]) := rfl

private theorem canary_cutSites_midblock_tail :
    symExecTreeV2 zstCutBody SymCutConfigV2.empty 10 zstCutMidFrame [] =
      .ok (.ret u32Ty (.arg 0) [ .checkVal (.arg 0) u32Ty ] .entry) := rfl

theorem canary_cutSites_midblock_verified (q : Query)
    (hValid : ValidEntryArgsV2 zstCutBody q) :
    ∃ v : Val, q.args = [v] ∧
      WellFormedV2 (entryProgForBody zstCutProg 0) q ∧
      BehaviorV2 (entryProgForBody zstCutProg 0) q (.returned ⟨v, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody zstCutProg 0) q
        (fun o => o = .returned ⟨v, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  have hArgLen : ∀ k, k < zstCutBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨v, rfl⟩
    | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
  have hEv : (SymValV2.arg 0).evalInMem q.args q.callerMem = some v := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hRefV : refsValidInMem (entryMemoryWithCaller q.callerMem) u32Ty v = true := by
    have h := hValid.2.2.1; rw [hArgs] at h; exact ((Bool.and_eq_true _ _).mp h).1
  have hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller q.callerMem) u32Ty v) = true := by
    cases v <;> rfl
  have hMidConc :
      concretizeLocalsV2 q.args q.callerMem zstCutMidFrame.locals =
        some [liveUninitSlot u32Ty, .immediate (some v), .immediate (some .unit)] := by
    dsimp only [zstCutMidFrame, concretizeLocalsV2, concretizeLocalsV2From]
    rw [binTreeToListMapOpt_ofList]
    dsimp only [listMapOpt, List.foldr, SymSlotV2.concretize, SymSlotV2.concretizeFrom]
    rw [show (SymValV2.arg 0).evalFrom q.args (entryMemoryWithCaller q.callerMem) =
      some v from hEv]
    rfl
  have hCutCont : ∀ bb fr ms,
      (bb = 0 ∧ ms = entryMemoryWithCaller q.callerMem ∧
       fr = frameV2 0 0 2
        [liveUninitSlot u32Ty, .immediate (some v), .immediate (some .unit)]) →
      RunsV2 (entryProgForBody zstCutProg 0) (fun o => o = .returned ⟨v, q.callerMem⟩)
        (stateV2 fr q.callerMem ms) := by
    intro bb fr ms ⟨hBb, hMs, hFr⟩
    subst hBb; subst hMs; subst hFr
    exact symExecTreeV2_sound (p := entryProgForBody zstCutProg 0)
      (body := zstCutBody) (q := q)
      (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
      hValid.1 (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      rfl rfl rfl hMidConc canary_cutSites_midblock_tail
      (SymTreeHoldsV2.ret_entry ⟨⟨v, hEv, hCheck⟩, trivial⟩ hValid.1 hEv hRefV hDisj rfl)
  have hFrConc :
      zstCutMidFrame.concretize q.args q.callerMem =
        some (frameV2 0 0 2
          [liveUninitSlot u32Ty, .immediate (some v), .immediate (some .unit)]) := by
    dsimp only [SymFrameV2.concretize, SymFrameV2.concretizeFrom]
    rw [show concretizeLocalsV2From q.args (entryMemoryWithCaller q.callerMem)
        zstCutMidFrame.locals =
        some [liveUninitSlot u32Ty, .immediate (some v), .immediate (some .unit)]
      from hMidConc]
    rfl
  have hRes := symExecV2_exact_of_tree
    (p := zstCutProg) (defId := 0) (body := zstCutBody) (q := q)
    (onCutBlock := fun bb fr ms =>
      bb = 0 ∧ ms = entryMemoryWithCaller q.callerMem ∧
      fr = frameV2 0 0 2
        [liveUninitSlot u32Ty, .immediate (some v), .immediate (some .unit)])
    (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_cutSites_midblock
    hCutCont (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨.unit, rfl, rfl⟩, trivial⟩,
      entryMemoryWithCaller q.callerMem,
      frameV2 0 0 2
        [liveUninitSlot u32Ty, .immediate (some v), .immediate (some .unit)],
      rfl, hFrConc, rfl, rfl, rfl⟩
  exact ⟨v, hArgs, hRes⟩

theorem canary_zst_unit_eval_ok :
    symEvalOperandWithTreesV2 (binTreeOfList [.unit])
        (binTreeOfList [.uninit .unit]) .entry (.constant ⟨.unit, .zeroSized⟩) =
      some (.unit, .conc .unit, binTreeOfList [.uninit .unit], []) := rfl

theorem canary_neg_zst_bool_rejected :
    symEvalOperandWithTreesV2 (binTreeOfList [.bool])
        (binTreeOfList [.uninit .bool]) .entry (.constant ⟨.bool, .zeroSized⟩) =
      none := rfl

theorem canary_zst_struct_eval_ok :
    symEvalOperandWithTreesV2 (binTreeOfList [.struct_ ⟨0, 0, 0, []⟩ []])
        (binTreeOfList [.uninit (.struct_ ⟨0, 0, 0, []⟩ [])]) .entry
        (.constant ⟨.struct_ ⟨0, 0, 0, []⟩ [], .zeroSized⟩) =
      some (.struct_ ⟨0, 0, 0, []⟩ [], .conc (.tuple []),
        binTreeOfList [.uninit (.struct_ ⟨0, 0, 0, []⟩ [])], []) := rfl

end Anneal.MirSymExec.V2.Canaries

end
