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

/-!
# Canaries for `Anneal.MirSymExec.V2`

Exercises:
1. Straight-line memory-copy aggregate construction (`(u8, u32)` tuple) with
   `StorageLive`/`StorageDead`/`Nop`/`Goto`/`Return`.
2. Shared reference reborrow (`Rvalue.ref .shared ⟨1, [.deref]⟩`) and
   `Rvalue.useRetag` over arbitrary `CallerMemory`.
3. Boolean control flow (`switchInt` -> `splitBool`, `unaryOp .not`, and
   `assert` -> `assertGuard`).
4. Modular block cutpoint (`SymCutConfigV2.cutBlocks := [1]`) composed with an
   independent `RunsV2` continuation.
5. Fail-closed negative canaries (`.outOfFuel`, `.unsupportedStmt`,
   `.unsupportedTerm`).
6. Pure wire-codec encoder (`encode_header`: three `u32::to_le_bytes` calls,
   twelve `.constantIndex` byte reads, and `.aggregateArray` `[u8; 12]`).
7. Pure wire-codec decoder and bit-packer (`.field` tuple projections,
   `u16::from_le_bytes`, `.cast .intToInt`, `.binaryOp .shl`/`.bitOr`).
8. Overflow-checked arithmetic (`.binaryOp .addWithOverflow`, single-level
   tuple `.field` moves via `SymSlotV2.partialTuple`, and `.assert`).
9. Fail-closed negative canaries for unsupported binary ops (`.offset`),
   casts (non-pointer & `*const -> *mut`), core calls (`.vecPush`), and
   out-of-bounds `.constantIndex` projections.
10. `SymMemV2` store + load-after-store (`*p = x; *p + *q`) verified via
    `readMemPtrV2_writeMemPtrV2_int_same` and
    `readMemPtrV2_writeMemPtrV2_disjoint`.
11. Compound `.struct_` aggregates (`SymValV2.structVal`), `.field` copy
    projections, `.zeroSized` empty struct, and fail-closed `.move` of a
    `.struct_` `.field`.
12. Integer multi-branch `SwitchInt` (`.splitInt`), `.discriminant` on `.enum`,
    `.coreCall .sliceLen`, and `.sysrootCall .wrappingAdd`.
13. Pointer arithmetic (`.coreCall .ptrAdd`, `.cast .ptrToPtr`,
    `.fakeAddressOf`, `.unaryOp .ptrMetadata`), slice-element
    `[.deref, .index]` / `[.deref, .constantIndex]` deref trees, and negative
    controls (promoted `.indirect` slot and non-aliasing violation).
14. `BinTreeLocals` 64-local scaling, `auto_cut_blocks` loop + DAG join
    detection, and modular counted loop verification via
    `runsV2_of_symCutLoop_countdown` + `symExecFromCutStepV2`.
15. Mid-block `SymCutConfigV2.cutSites` pausing/continuation and `.zeroSized`
    unit and empty-struct constant evaluation (with fail-closed rejection of
    `.bool` `.zeroSized` constants).
-/

public section

namespace Anneal.MirSymExec.V2.Canaries

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.LoopInvV2 Anneal.MirSymExec.V2

@[expose] def mkCanaryBody (name : String) (locals : List MirTy)
    (argCount : Nat) (bbs : List BasicBlock) : Body :=
  { identity := name
    isUnsafe := false
    locals := locals
    argumentCount := argCount
    basicBlocks := bbs }

@[expose] def mkCanaryProg (b : Body) : Program :=
  { bodies := [b]
    pointerWidthBits := 64
    mirProfileVersion := 2
    scope := .unit }

/-! ## Canary 1: Straight-line Memory-Copy Aggregate Tuple `(u8, u32)` -/

@[expose] def tupleTy : MirTy := .tuple [.int .i8 false, .int .i32 false]

@[expose] def tupleBody : Body :=
  mkCanaryBody "canary::mk_pair"
    [tupleTy, .int .i8 false, .int .i32 false, .int .i8 false] 2
    [ { statements :=
          [ .storageLive 3
          , .nop
          , .assign ⟨3, []⟩ (.use (.copy ⟨1, []⟩))
          , .assign ⟨0, []⟩ (.aggregateTuple [.move ⟨3, []⟩, .copy ⟨2, []⟩])
          , .storageDead 3 ]
        terminator := .goto 1 }
    , { statements := []
        terminator := .return_ } ]

@[expose] def tupleProg : Program := mkCanaryProg tupleBody

private theorem canary_tuple_tree :
    symExecTreeV2 tupleBody SymCutConfigV2.empty 10
        (initSymFrameV2 0 tupleBody) [] =
      .ok (.ret tupleTy (.tuple [.arg 0, .arg 1])
        [ .checkVal (.arg 0) (.int .i8 false)
        , .checkVal (.arg 0) (.int .i8 false)
        , .checkVal (.arg 1) (.int .i32 false)
        , .checkVal (.tuple [.arg 0, .arg 1]) tupleTy ] .entry) := rfl

theorem canary_tuple_verified (q : Query) (hValid : ValidEntryArgsV2 tupleBody q) :
    ∃ a b : Val, q.args = [a, b] ∧
      WellFormedV2 (entryProgForBody tupleProg 0) q ∧
      BehaviorV2 (entryProgForBody tupleProg 0) q
        (.returned ⟨.tuple [a, b], q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody tupleProg 0) q
        (fun o => o = .returned ⟨.tuple [a, b], q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 q.args [.int .i8 false, .int .i32 false] = true :=
    hValid.2.1
  cases hArgs : q.args with
  | nil => rw [hArgs] at hMatch; cases hMatch
  | cons a rest =>
    rw [hArgs] at hMatch
    have hCa : checkValV2 a (.int .i8 false) = true :=
      ((Bool.and_eq_true _ _).mp hMatch).1
    have hMatchRest : checkArgsMatchV2 rest [.int .i32 false] = true :=
      ((Bool.and_eq_true _ _).mp hMatch).2
    let ⟨b, hRestEq, hCb⟩ := checkArgsMatchV2_singleton_inv hMatchRest
    rw [hRestEq] at hArgs
    have hCt : checkValV2 (.tuple [a, b]) tupleTy = true := by
      dsimp only [tupleTy, checkValV2, checkValV2List]
      rw [hCa, hCb]; rfl
    have hArgLen : ∀ k, k < tupleBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨a, rfl⟩
      | succ k1 =>
        cases k1 with
        | zero => rw [hArgs]; exact ⟨b, rfl⟩
        | succ k2 =>
          exact False.elim (Nat.not_lt_zero k2
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
    have hEvA : (SymValV2.arg 0).evalInMem q.args q.callerMem = some a := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    have hEvB : (SymValV2.arg 1).evalInMem q.args q.callerMem = some b := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    have hEvT : (SymValV2.tuple [.arg 0, .arg 1]).evalInMem q.args q.callerMem =
        some (.tuple [a, b]) := by
      rw [SymValV2.evalInMem_tuple]
      dsimp only [evalSymValsV2InMem, evalSymValsV2From, List.foldr]
      rw [SymValV2.evalFrom_arg, SymValV2.evalFrom_arg, hArgs]; rfl
    have hRefT : refsValidInMem (entryMemoryWithCaller q.callerMem) tupleTy
        (.tuple [a, b]) = true := by
      cases a <;> cases b <;> rfl
    have hDisjT : spansPairwiseDisjoint
        (valueAccessSpans (entryMemoryWithCaller q.callerMem) tupleTy
          (.tuple [a, b])) = true := by
      cases a <;> cases b <;> rfl
    have hRes := symExecV2_exact_of_tree
      (p := tupleProg) (defId := 0) (body := tupleBody) (q := q)
      (onCutBlock := fun _ _ _ => False)
      (onCutCall := fun _ _ _ _ _ _ => False)
      rfl (by decide) hValid rfl hArgLen canary_tuple_tree
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      (SymTreeHoldsV2.ret_entry
        ⟨⟨a, hEvA, hCa⟩, ⟨a, hEvA, hCa⟩, ⟨b, hEvB, hCb⟩,
          ⟨.tuple [a, b], hEvT, hCt⟩, trivial⟩
        hValid.1 hEvT hRefT hDisjT rfl)
    exact ⟨a, b, by rw [hRestEq], hRes⟩

/-! ## Canary 2: Reference Reborrow (`Rvalue.ref` deref) & `Rvalue.useRetag` -/

@[expose] def refU8Ty : MirTy := .ref .shared (.int .i8 false)

@[expose] def reborrowBody : Body :=
  mkCanaryBody "canary::reborrow_u8" [refU8Ty, refU8Ty, refU8Ty] 1
    [ { statements :=
          [ .assign ⟨2, []⟩ (.ref .shared ⟨1, [.deref]⟩)
          , .assign ⟨0, []⟩ (.useRetag (.move ⟨2, []⟩)) ]
        terminator := .return_ } ]

@[expose] def reborrowProg : Program := mkCanaryProg reborrowBody

private theorem canary_reborrow_tree :
    symExecTreeV2 reborrowBody SymCutConfigV2.empty 10
        (initSymFrameV2 0 reborrowBody) [] =
      .ok (.ret refU8Ty (.arg 0)
        [ .reborrowValid .entry .shared (.int .i8 false) (.arg 0)
        , .checkVal (.arg 0) refU8Ty
        , .refsValid (.arg 0) refU8Ty .entry
        , .checkVal (.arg 0) refU8Ty ] .entry) := rfl

theorem canary_reborrow_verified (q : Query)
    (hValid : ValidEntryArgsV2 reborrowBody q) :
    ∃ v : Val, q.args = [v] ∧
      WellFormedV2 (entryProgForBody reborrowProg 0) q ∧
      BehaviorV2 (entryProgForBody reborrowProg 0) q (.returned ⟨v, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody reborrowProg 0) q
        (fun o => o = .returned ⟨v, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  have hRV : refsValidInMem (entryMemoryWithCaller q.callerMem) refU8Ty v = true := by
    have h := hValid.2.2.1
    rw [hArgs] at h
    exact ((Bool.and_eq_true _ _).mp h).1
  have hRefOk : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.int .i8 false) v = .ok () := by
    unfold refU8Ty refsValidInMem at hRV
    cases hR : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.int .i8 false) v with
    | ok u => cases u; rfl
    | error _ => rw [hR] at hRV; cases hRV
  have hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller q.callerMem) refU8Ty v) = true := by
    have h := hValid.2.2.2.1
    rw [hArgs] at h
    change spansPairwiseDisjoint (refAccessSpans refU8Ty v ++ []) = true at h
    rw [List.append_nil] at h
    exact h
  have hArgLen : ∀ k, k < reborrowBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨v, rfl⟩
    | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
  have hEv : (SymValV2.arg 0).evalInMem q.args q.callerMem = some v := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hRes := symExecV2_exact_of_tree
    (p := reborrowProg) (defId := 0) (body := reborrowBody) (q := q)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_reborrow_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (SymTreeHoldsV2.ret_entry
      ⟨⟨entryMemoryWithCaller q.callerMem, v, rfl, hEv, hRefOk⟩,
        ⟨v, hEv, hCheck⟩,
        ⟨entryMemoryWithCaller q.callerMem, v, rfl, hEv, hRV⟩,
        ⟨v, hEv, hCheck⟩, trivial⟩
      hValid.1 hEv hRV hDisj rfl)
  exact ⟨v, hArgs, hRes⟩

/-! ## Canary 3: Boolean `switchInt`, `unaryOp .not`, and `assert` -/

@[expose] def boolBranchBody : Body :=
  mkCanaryBody "canary::not_via_branch" [.bool, .bool, .bool] 1
    [ { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 1)], 2⟩ }
    , { statements := [.assign ⟨2, []⟩ (.unaryOp .not (.copy ⟨1, []⟩))]
        terminator := .assert (.copy ⟨2, []⟩) true .boundsCheck 3 .continue_ }
    , { statements := [.assign ⟨2, []⟩ (.unaryOp .not (.copy ⟨1, []⟩))]
        terminator := .assert (.copy ⟨2, []⟩) false .boundsCheck 3 .continue_ }
    , { statements := [.assign ⟨0, []⟩ (.use (.move ⟨2, []⟩))]
        terminator := .return_ } ]

@[expose] def boolBranchProg : Program := mkCanaryProg boolBranchBody

private theorem canary_bool_branch_tree :
    symExecTreeV2 boolBranchBody SymCutConfigV2.empty 10
        (initSymFrameV2 0 boolBranchBody) [] =
      .ok (.splitBool (.arg 0) []
        (.assertGuard (.boolNot (.arg 0)) true
          [.checkVal (.arg 0) .bool, .checkVal (.boolNot (.arg 0)) .bool]
          (.ret .bool (.boolNot (.arg 0))
            [.checkVal (.boolNot (.arg 0)) .bool] .entry))
        (.assertGuard (.boolNot (.arg 0)) false
          [.checkVal (.arg 0) .bool, .checkVal (.boolNot (.arg 0)) .bool]
          (.ret .bool (.boolNot (.arg 0))
            [.checkVal (.boolNot (.arg 0)) .bool] .entry))) := rfl

theorem canary_bool_branch_verified (q : Query)
    (hValid : ValidEntryArgsV2 boolBranchBody q) :
    ∃ b : Bool, q.args = [.bool b] ∧
      WellFormedV2 (entryProgForBody boolBranchProg 0) q ∧
      BehaviorV2 (entryProgForBody boolBranchProg 0) q
        (.returned ⟨.bool (!b), q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody boolBranchProg 0) q
        (fun o => o = .returned ⟨.bool (!b), q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  cases hV : v with
  | bool b =>
    rw [hV] at hArgs
    have hArgLen : ∀ k, k < boolBranchBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨.bool b, rfl⟩
      | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
    have hEvB : (SymValV2.arg 0).evalInMem q.args q.callerMem = some (.bool b) := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    have hEvNot : (SymValV2.boolNot (.arg 0)).evalInMem q.args q.callerMem =
        some (.bool (!b)) := by
      rw [SymValV2.evalInMem_boolNot, hEvB]; rfl
    have hRes := symExecV2_exact_of_tree
      (p := boolBranchProg) (defId := 0) (body := boolBranchBody) (q := q)
      (out := .returned ⟨.bool (!b), q.callerMem⟩)
      (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
      rfl (by decide) hValid rfl hArgLen canary_bool_branch_tree
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      ⟨trivial, b, hEvB,
        fun hF => by
          subst hF
          refine ⟨⟨⟨.bool false, hEvB, rfl⟩, ⟨.bool true, hEvNot, rfl⟩, trivial⟩,
            hEvNot, ?_⟩
          refine ⟨⟨⟨.bool true, hEvNot, rfl⟩, trivial⟩,
            entryMemoryWithCaller q.callerMem, .bool (!false), rfl, hEvNot,
            rfl, rfl, ?_⟩
          rw [extractCallerMemory_entry q.callerMem hValid.1],
        fun hT => by
          subst hT
          refine ⟨⟨⟨.bool true, hEvB, rfl⟩, ⟨.bool false, hEvNot, rfl⟩, trivial⟩,
            hEvNot, ?_⟩
          refine ⟨⟨⟨.bool false, hEvNot, rfl⟩, trivial⟩,
            entryMemoryWithCaller q.callerMem, .bool (!true), rfl, hEvNot,
            rfl, rfl, ?_⟩
          rw [extractCallerMemory_entry q.callerMem hValid.1]⟩
    exact ⟨b, hArgs, hRes⟩
  | optionVal o => rw [hV] at hCheck; cases o <;> cases hCheck
  | boxPtr _ o => rw [hV] at hCheck; cases o <;> cases hCheck
  | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | tuple _ | array _ | rangeTo _ | rangeFrom _
  | range _ _ | vec _ _ _ | adtVal _ _ | bytes _ =>
    rw [hV] at hCheck; cases hCheck

/-! ## Canary 4: Modular Block Cutpoint Composition (`cutBlocks := [1]`) -/

@[expose] def cutBody : Body :=
  mkCanaryBody "canary::cut_id" [.bool, .bool] 1
    [ { statements := [.assign ⟨0, []⟩ (.use (.move ⟨1, []⟩))]
        terminator := .goto 1 }
    , { statements := []
        terminator := .return_ } ]

@[expose] def cutProg : Program := mkCanaryProg cutBody

private theorem canary_cut_tree :
    symExecTreeV2 cutBody { cutBlocks := [1] } 10
        (initSymFrameV2 0 cutBody) [] =
      .ok (.cutBlock 1
        { defId := 0
          blockIdx := 1
          stmtIdx := 0
          locals := binTreeOfList [.val (.arg 0), .uninit .bool]
          mem := .entry }
        [.checkVal (.arg 0) .bool]) := rfl

theorem canary_cut_verified (q : Query) (hValid : ValidEntryArgsV2 cutBody q) :
    ∃ v : Val, q.args = [v] ∧
      WellFormedV2 (entryProgForBody cutProg 0) q ∧
      BehaviorV2 (entryProgForBody cutProg 0) q (.returned ⟨v, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody cutProg 0) q
        (fun o => o = .returned ⟨v, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  have hArgLen : ∀ k, k < cutBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨v, rfl⟩
    | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
  have hEv : (SymValV2.arg 0).evalInMem q.args q.callerMem = some v := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hRefV : refsValidInMem (entryMemoryWithCaller q.callerMem) .bool v = true := by
    have h := hValid.2.2.1; rw [hArgs] at h; exact ((Bool.and_eq_true _ _).mp h).1
  have hDisj : spansPairwiseDisjoint
      (valueAccessSpans (entryMemoryWithCaller q.callerMem) .bool v) = true := by
    cases v <;> rfl
  have hCutCont : ∀ bb fr memState,
      (bb = 1 ∧ fr = frameV2 0 1 0 [.immediate (some v), liveUninitSlot .bool] ∧
       memState = entryMemoryWithCaller q.callerMem) →
      RunsV2 (entryProgForBody cutProg 0) (fun o => o = .returned ⟨v, q.callerMem⟩)
        (stateV2 fr q.callerMem memState) := by
    intro bb fr memState ⟨hBb, hFr, hMem⟩
    subst hBb; subst hFr; subst hMem
    exact runsV2_done
      (evalStepV2_return_entry_any hValid.1 rfl rfl rfl rfl rfl rfl rfl rfl
        hRefV hDisj)
      rfl
  have hFrConc :
      ({ defId := 0, blockIdx := 1, stmtIdx := 0,
         locals := binTreeOfList [.val (.arg 0), .uninit .bool]
         mem := .entry } : SymFrameV2).concretize q.args q.callerMem =
        some (frameV2 0 1 0 [.immediate (some v), liveUninitSlot .bool]) := by
    dsimp only [SymFrameV2.concretize, SymFrameV2.concretizeFrom, concretizeLocalsV2, concretizeLocalsV2From]
    rw [binTreeToListMapOpt_ofList]
    dsimp only [listMapOpt, List.foldr, SymSlotV2.concretize, SymSlotV2.concretizeFrom]
    rw [show (SymValV2.arg 0).evalFrom q.args (entryMemoryWithCaller q.callerMem) =
      some v from hEv]
  have hRes := symExecV2_exact_of_tree
    (p := cutProg) (defId := 0) (body := cutBody) (q := q)
    (onCutBlock := fun bb fr ms =>
      bb = 1 ∧ fr = frameV2 0 1 0 [.immediate (some v), liveUninitSlot .bool] ∧
      ms = entryMemoryWithCaller q.callerMem)
    (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_cut_tree
    hCutCont (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨v, hEv, hCheck⟩, trivial⟩,
      entryMemoryWithCaller q.callerMem,
      frameV2 0 1 0 [.immediate (some v), liveUninitSlot .bool], rfl, hFrConc,
      ⟨rfl, rfl, rfl⟩⟩
  exact ⟨v, hArgs, hRes⟩

/-! ## Canary 5: Fail-Closed Negative Canaries -/

theorem canary_neg_outOfFuel :
    symExecTreeV2 tupleBody SymCutConfigV2.empty 0
        (initSymFrameV2 0 tupleBody) [] =
      .error .outOfFuel := rfl

@[expose] def badStmtBody : Body :=
  mkCanaryBody "canary::bad_stmt" [.bool] 0
    [ { statements := [.unsupported]
        terminator := .return_ } ]

theorem canary_neg_unsupportedStmt :
    symExecTreeV2 badStmtBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badStmtBody) [] =
      .error (.unsupportedStmt .unsupported) := rfl

@[expose] def badTermBody : Body :=
  mkCanaryBody "canary::bad_term" [.bool] 0
    [ { statements := []
        terminator := .unreachable } ]

theorem canary_neg_unsupportedTerm :
    symExecTreeV2 badTermBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badTermBody) [] =
      .error (.unsupportedTerm .unreachable) := rfl

/-! ## Canary 6: Wire-Codec Header Encoder (`to_le_bytes` + `.constantIndex`) -/

@[expose] def u8Ty : MirTy := .int .i8 false
@[expose] def u16Ty : MirTy := .int .i16 false
@[expose] def u32Ty : MirTy := .int .i32 false
@[expose] def arr2Ty : MirTy := .array u8Ty 2
@[expose] def arr4Ty : MirTy := .array u8Ty 4
@[expose] def arr12Ty : MirTy := .array u8Ty 12

@[expose] def encodeHeaderBody : Body :=
  mkCanaryBody "canary::encode_header"
    [arr12Ty, u32Ty, u32Ty, u32Ty, arr4Ty, arr4Ty, arr4Ty] 3
    [ { statements := [.storageLive 4]
        terminator := .coreCall (.intToLeBytes .i32 false) [.copy ⟨1, []⟩]
          ⟨4, []⟩ (some 1) .continue_ }
    , { statements := [.storageLive 5]
        terminator := .coreCall (.intToLeBytes .i32 false) [.copy ⟨2, []⟩]
          ⟨5, []⟩ (some 2) .continue_ }
    , { statements := [.storageLive 6]
        terminator := .coreCall (.intToLeBytes .i32 false) [.copy ⟨3, []⟩]
          ⟨6, []⟩ (some 3) .continue_ }
    , { statements :=
          [ .assign ⟨0, []⟩ (.aggregateArray u8Ty
              [ .copy ⟨4, [.constantIndex 0 4 false]⟩
              , .copy ⟨4, [.constantIndex 1 4 false]⟩
              , .copy ⟨4, [.constantIndex 2 4 false]⟩
              , .copy ⟨4, [.constantIndex 3 4 false]⟩
              , .copy ⟨5, [.constantIndex 0 4 false]⟩
              , .copy ⟨5, [.constantIndex 1 4 false]⟩
              , .copy ⟨5, [.constantIndex 2 4 false]⟩
              , .copy ⟨5, [.constantIndex 3 4 false]⟩
              , .copy ⟨6, [.constantIndex 0 4 false]⟩
              , .copy ⟨6, [.constantIndex 1 4 false]⟩
              , .copy ⟨6, [.constantIndex 2 4 false]⟩
              , .copy ⟨6, [.constantIndex 3 4 false]⟩ ])
          , .storageDead 6
          , .storageDead 5
          , .storageDead 4 ]
        terminator := .return_ } ]

@[expose] def encodeHeaderProg : Program := mkCanaryProg encodeHeaderBody

@[expose] def hdrSvT : SymValV2 := .intToBytes .little .i32 false (.arg 0)
@[expose] def hdrSvL : SymValV2 := .intToBytes .little .i32 false (.arg 1)
@[expose] def hdrSvF : SymValV2 := .intToBytes .little .i32 false (.arg 2)

@[expose] def hdrBytesSym : List SymValV2 :=
  [ .projIndex 4 0 hdrSvT, .projIndex 4 1 hdrSvT
  , .projIndex 4 2 hdrSvT, .projIndex 4 3 hdrSvT
  , .projIndex 4 0 hdrSvL, .projIndex 4 1 hdrSvL
  , .projIndex 4 2 hdrSvL, .projIndex 4 3 hdrSvL
  , .projIndex 4 0 hdrSvF, .projIndex 4 1 hdrSvF
  , .projIndex 4 2 hdrSvF, .projIndex 4 3 hdrSvF ]

private theorem canary_encode_header_tree :
    symExecTreeV2 encodeHeaderBody SymCutConfigV2.empty 20
      (initSymFrameV2 0 encodeHeaderBody) [] =
      .ok (.ret arr12Ty (.array hdrBytesSym)
        ([ .checkVal hdrSvT arr4Ty
         , .checkVal hdrSvL arr4Ty
         , .checkVal hdrSvF arr4Ty ] ++
         hdrBytesSym.map (fun b => SymObligationV2.checkVal b u8Ty) ++
         [.checkVal (.array hdrBytesSym) arr12Ty]) .entry) := rfl

private theorem byteValOf (b : UInt8) :
    checkValV2 (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) u8Ty = true :=
  checkValV2_byte_scalar b

private theorem u32ToLeBytes_eval {args : List Val} {cm : CallerMemory}
    {k : Nat} {sv : ScalarVal}
    (hGet : Trusted.MirSemantics.getElem? args k = some (.scalar sv))
    (hW : sv.width = .i32) (hS : sv.signed = false) (hWf : sv.wf = true) :
    (SymValV2.intToBytes .little .i32 false (.arg k)).evalInMem args cm =
      some (.array ((leBytesOfNat 4 sv.bits.toNat).map
        (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩))) := by
  rw [SymValV2.evalInMem_intToBytes, SymValV2.evalInMem_arg, hGet]
  dsimp only [valIntToBytes?, encodeUInt]
  rw [hW, hS, hWf]
  rfl

private theorem u32ToLeBytes_proj {args : List Val} {cm : CallerMemory}
    {k idx : Nat} {sv : ScalarVal}
    (hEv : (SymValV2.intToBytes .little .i32 false (.arg k)).evalInMem args cm =
      some (.array ((leBytesOfNat 4 sv.bits.toNat).map
        (fun b => .scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩))))
    {b : UInt8}
    (hB : Trusted.MirSemantics.getElem? (leBytesOfNat 4 sv.bits.toNat) idx =
      some b) :
    (SymValV2.projIndex 4 idx
        (.intToBytes .little .i32 false (.arg k))).evalInMem args cm =
      some (.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩) := by
  rw [SymValV2.evalInMem_projIndex, hEv]
  dsimp only [valProjIndex?]
  cases idx with
  | zero => cases hB; rfl
  | succ i1 =>
    cases i1 with
    | zero => cases hB; rfl
    | succ i2 =>
      cases i2 with
      | zero => cases hB; rfl
      | succ i3 =>
        cases i3 with
        | zero => cases hB; rfl
        | succ _ => cases hB

theorem canary_encode_header_verified (q : Query)
    (hValid : ValidEntryArgsV2 encodeHeaderBody q) :
    ∃ t l f : ScalarVal,
      q.args = [.scalar t, .scalar l, .scalar f] ∧
      let outBytes :=
        (leBytesOfNat 4 t.bits.toNat ++
         leBytesOfNat 4 l.bits.toNat ++
         leBytesOfNat 4 f.bits.toNat).map
          (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
      WellFormedV2 (entryProgForBody encodeHeaderProg 0) q ∧
      BehaviorV2 (entryProgForBody encodeHeaderProg 0) q
        (.returned ⟨.array outBytes, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody encodeHeaderProg 0) q
        (fun o => o = .returned ⟨.array outBytes, q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 q.args [u32Ty, u32Ty, u32Ty] = true :=
    hValid.2.1
  cases hArgs : q.args with
  | nil => rw [hArgs] at hMatch; cases hMatch
  | cons vt r1 =>
    rw [hArgs] at hMatch
    have hCt : checkValV2 vt u32Ty = true := ((Bool.and_eq_true _ _).mp hMatch).1
    have hM1 : checkArgsMatchV2 r1 [u32Ty, u32Ty] = true :=
      ((Bool.and_eq_true _ _).mp hMatch).2
    cases r1 with
    | nil => cases hM1
    | cons vl r2 =>
      have hCl : checkValV2 vl u32Ty = true := ((Bool.and_eq_true _ _).mp hM1).1
      have hM2 : checkArgsMatchV2 r2 [u32Ty] = true :=
        ((Bool.and_eq_true _ _).mp hM1).2
      let ⟨vf, hR2, hCf⟩ := checkArgsMatchV2_singleton_inv hM2
      subst hR2
      let ⟨t, hVt, hTw, hTs, hTwf⟩ := checkValV2_int_inv hCt
      let ⟨l, hVl, hLw, hLs, hLwf⟩ := checkValV2_int_inv hCl
      let ⟨f, hVf, hFw, hFs, hFwf⟩ := checkValV2_int_inv hCf
      subst hVt; subst hVl; subst hVf
      have hArgLen : ∀ k, k < encodeHeaderBody.argumentCount →
          ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
        intro k hk
        cases k with
        | zero => rw [hArgs]; exact ⟨.scalar t, rfl⟩
        | succ k1 =>
          cases k1 with
          | zero => rw [hArgs]; exact ⟨.scalar l, rfl⟩
          | succ k2 =>
            cases k2 with
            | zero => rw [hArgs]; exact ⟨.scalar f, rfl⟩
            | succ k3 =>
              exact False.elim (Nat.not_lt_zero k3
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                  (Nat.lt_of_succ_lt_succ hk))))
      have hEvT := u32ToLeBytes_eval (args := q.args) (cm := q.callerMem)
        (k := 0) (by rw [hArgs]; rfl) hTw hTs hTwf
      have hEvL := u32ToLeBytes_eval (args := q.args) (cm := q.callerMem)
        (k := 1) (by rw [hArgs]; rfl) hLw hLs hLwf
      have hEvF := u32ToLeBytes_eval (args := q.args) (cm := q.callerMem)
        (k := 2) (by rw [hArgs]; rfl) hFw hFs hFwf
      let ⟨tb, hTb, hChkTb⟩ := checkValV2_valIntToLeBytes hCt
      let ⟨lb, hLb, hChkLb⟩ := checkValV2_valIntToLeBytes hCl
      let ⟨fb, hFb, hChkFb⟩ := checkValV2_valIntToLeBytes hCf
      have hTbEq : hdrSvT.evalInMem q.args q.callerMem = some tb := by
        rw [hdrSvT, SymValV2.evalInMem_intToBytes, SymValV2.evalInMem_arg,
          hArgs]
        exact hTb
      have hLbEq : hdrSvL.evalInMem q.args q.callerMem = some lb := by
        rw [hdrSvL, SymValV2.evalInMem_intToBytes, SymValV2.evalInMem_arg,
          hArgs]
        exact hLb
      have hFbEq : hdrSvF.evalInMem q.args q.callerMem = some fb := by
        rw [hdrSvF, SymValV2.evalInMem_intToBytes, SymValV2.evalInMem_arg,
          hArgs]
        exact hFb
      have hT0 := u32ToLeBytes_proj hEvT (idx := 0) rfl
      have hT1 := u32ToLeBytes_proj hEvT (idx := 1) rfl
      have hT2 := u32ToLeBytes_proj hEvT (idx := 2) rfl
      have hT3 := u32ToLeBytes_proj hEvT (idx := 3) rfl
      have hL0 := u32ToLeBytes_proj hEvL (idx := 0) rfl
      have hL1 := u32ToLeBytes_proj hEvL (idx := 1) rfl
      have hL2 := u32ToLeBytes_proj hEvL (idx := 2) rfl
      have hL3 := u32ToLeBytes_proj hEvL (idx := 3) rfl
      have hF0 := u32ToLeBytes_proj hEvF (idx := 0) rfl
      have hF1 := u32ToLeBytes_proj hEvF (idx := 1) rfl
      have hF2 := u32ToLeBytes_proj hEvF (idx := 2) rfl
      have hF3 := u32ToLeBytes_proj hEvF (idx := 3) rfl
      let outBytes :=
        (leBytesOfNat 4 t.bits.toNat ++
         leBytesOfNat 4 l.bits.toNat ++
         leBytesOfNat 4 f.bits.toNat).map
          (fun b => Val.scalar ⟨.i8, false, BitVec.ofNat 128 b.toNat⟩)
      have hEvArr : (SymValV2.array hdrBytesSym).evalInMem q.args q.callerMem =
          some (.array outBytes) := by
        rw [SymValV2.evalInMem_array]
        dsimp only [hdrBytesSym, hdrSvT, hdrSvL, hdrSvF, evalSymValsV2InMem,
          evalSymValsV2From, List.foldr]
        dsimp only [SymValV2.evalInMem] at hT0 hT1 hT2 hT3 hL0 hL1 hL2 hL3
        dsimp only [SymValV2.evalInMem] at hF0 hF1 hF2 hF3
        rw [hT0, hT1, hT2, hT3, hL0, hL1, hL2, hL3, hF0, hF1, hF2, hF3]
        rfl
      have hChkOut : checkValV2 (.array outBytes) arr12Ty = true := by
        dsimp only [outBytes, arr12Ty, checkValV2, checkValUniformV2, leBytesOfNat]
        change (true &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty &&
          (checkValV2 _ u8Ty && (checkValV2 _ u8Ty && true))))))))))))) = true
        rw [byteValOf, byteValOf, byteValOf, byteValOf,
            byteValOf, byteValOf, byteValOf, byteValOf,
            byteValOf, byteValOf, byteValOf, byteValOf]
        rfl
      have hRes := symExecV2_exact_of_tree
        (p := encodeHeaderProg) (defId := 0) (body := encodeHeaderBody) (q := q)
        (out := .returned ⟨.array outBytes, q.callerMem⟩)
        (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
        rfl (by decide) hValid rfl hArgLen canary_encode_header_tree
        (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
        (SymTreeHoldsV2.ret_entry
          ⟨⟨tb, hTbEq, hChkTb⟩, ⟨lb, hLbEq, hChkLb⟩, ⟨fb, hFbEq, hChkFb⟩,
            ⟨_, hT0, byteValOf _⟩, ⟨_, hT1, byteValOf _⟩,
            ⟨_, hT2, byteValOf _⟩, ⟨_, hT3, byteValOf _⟩,
            ⟨_, hL0, byteValOf _⟩, ⟨_, hL1, byteValOf _⟩,
            ⟨_, hL2, byteValOf _⟩, ⟨_, hL3, byteValOf _⟩,
            ⟨_, hF0, byteValOf _⟩, ⟨_, hF1, byteValOf _⟩,
            ⟨_, hF2, byteValOf _⟩, ⟨_, hF3, byteValOf _⟩,
            ⟨.array outBytes, hEvArr, hChkOut⟩, trivial⟩
          hValid.1 hEvArr
          (refsValidInMem_array_int _ .i8 false 12 outBytes)
          (spansPairwiseDisjoint_array_int _ .i8 false 12 outBytes) rfl)
      exact ⟨t, l, f, rfl, hRes⟩

/-! ## Canary 7: Decoder (`from_le_bytes`, `.field`, `.cast`, `.binaryOp`) -/

@[expose] def packPairTy : MirTy := .tuple [arr2Ty, u16Ty]

@[expose] def decodePackBody : Body :=
  mkCanaryBody "canary::decode_and_pack"
    [u32Ty, packPairTy, arr2Ty, u16Ty, u32Ty, u32Ty, u32Ty] 1
    [ { statements :=
          [ .storageLive 2
          , .assign ⟨2, []⟩ (.use (.copy ⟨1, [.field 0 arr2Ty]⟩))
          , .storageLive 3 ]
        terminator := .coreCall (.intFromLeBytes .i16 false) [.move ⟨2, []⟩]
          ⟨3, []⟩ (some 1) .continue_ }
    , { statements :=
          [ .storageDead 2
          , .storageLive 4
          , .assign ⟨4, []⟩ (.cast .intToInt (.move ⟨3, []⟩) u32Ty)
          , .storageDead 3
          , .storageLive 5
          , .assign ⟨5, []⟩ (.cast .intToInt (.copy ⟨1, [.field 1 u16Ty]⟩) u32Ty)
          , .storageLive 6
          , .assign ⟨6, []⟩ (.binaryOp .shl (.move ⟨5, []⟩)
              (.constant ⟨u32Ty, .scalar (BitVec.ofNat 128 16)⟩))
          , .storageDead 5
          , .assign ⟨0, []⟩ (.binaryOp .bitOr (.move ⟨6, []⟩) (.move ⟨4, []⟩))
          , .storageDead 6
          , .storageDead 4 ]
        terminator := .return_ } ]

@[expose] def decodePackProg : Program := mkCanaryProg decodePackBody

@[expose] def dpLoArr : SymValV2 := .projField 0 (.arg 0)
@[expose] def dpLoU16 : SymValV2 := .intFromBytes .little .i16 false dpLoArr
@[expose] def dpLoU32 : SymValV2 := .intCast u32Ty dpLoU16
@[expose] def dpHiU32 : SymValV2 := .intCast u32Ty (.projField 1 (.arg 0))
@[expose] def dpShl : SymValV2 :=
  .binOp .shl dpHiU32 (.conc (.scalar ⟨.i32, false, BitVec.ofNat 128 16⟩))
@[expose] def dpOut : SymValV2 := .binOp .bitOr dpShl dpLoU32

private theorem canary_decode_pack_tree :
    symExecTreeV2 decodePackBody SymCutConfigV2.empty 24
      (initSymFrameV2 0 decodePackBody) [] =
      .ok (.ret u32Ty dpOut
        [ .checkVal dpLoArr arr2Ty
        , .checkVal dpLoU16 u16Ty
        , .checkVal dpLoU32 u32Ty
        , .checkVal dpHiU32 u32Ty
        , .checkVal dpShl u32Ty
        , .checkVal dpOut u32Ty ] .entry) := rfl

theorem canary_decode_pack_verified (q : Query)
    (hValid : ValidEntryArgsV2 decodePackBody q) :
    ∃ (arrV hiV outV : Val),
      q.args = [.tuple [arrV, hiV]] ∧
      dpOut.evalInMem q.args q.callerMem = some outV ∧
      WellFormedV2 (entryProgForBody decodePackProg 0) q ∧
      BehaviorV2 (entryProgForBody decodePackProg 0) q
        (.returned ⟨outV, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody decodePackProg 0) q
        (fun o => o = .returned ⟨outV, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  let ⟨arrV, hProj0, hChkArr⟩ :=
    checkValV2_valProjField (idx := 0) (elemTy := arr2Ty) hCheck rfl
  let ⟨hiV, hProj1, hChkHi⟩ :=
    checkValV2_valProjField (idx := 1) (elemTy := u16Ty) hCheck rfl
  cases v with
  | tuple vs =>
    cases vs with
    | nil => cases hProj0
    | cons a r1 =>
      cases r1 with
      | nil => cases hProj1
      | cons b r2 =>
        cases r2 with
        | cons _ _ =>
          dsimp only [packPairTy, checkValV2, checkValV2List] at hCheck
          rw [Bool.and_eq_true] at hCheck
          have h2 := hCheck.2
          rw [Bool.and_eq_true] at h2
          cases h2.2
        | nil =>
          dsimp only [valProjField?] at hProj0 hProj1
          cases hProj0; cases hProj1
          let ⟨loU16V, hFromLe, hChkLoU16⟩ :=
            checkValV2_valIntFromLeBytes (w := .i16) (s := false) hChkArr
          let ⟨loSv, hLoEq, hLoW, hLoS, hLoWf⟩ := checkValV2_int_inv hChkLoU16
          let ⟨hiSv, hHiEq, hHiW, hHiS, hHiWf⟩ := checkValV2_int_inv hChkHi
          subst hLoEq; subst hHiEq
          have hArgLen : ∀ k, k < decodePackBody.argumentCount →
              ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
            intro k hk
            cases k with
            | zero => rw [hArgs]; exact ⟨.tuple [arrV, .scalar hiSv], rfl⟩
            | succ k' =>
              exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
          have hEv0 : dpLoArr.evalInMem q.args q.callerMem = some arrV := by
            rw [dpLoArr, SymValV2.evalInMem_projField, SymValV2.evalInMem_arg,
              hArgs]
            rfl
          have hEvLo16 : dpLoU16.evalInMem q.args q.callerMem =
              some (.scalar loSv) := by
            rw [dpLoU16, SymValV2.evalInMem_intFromBytes, hEv0]; exact hFromLe
          have hEvHi16 : (SymValV2.projField 1 (.arg 0)).evalInMem q.args
              q.callerMem = some (.scalar hiSv) := by
            rw [SymValV2.evalInMem_projField, SymValV2.evalInMem_arg, hArgs]; rfl
          let lo32Bits := truncateBits .i32 (BitVec.ofNat 128
            (truncateBits loSv.width loSv.bits).toNat)
          let hi32Bits := truncateBits .i32 (BitVec.ofNat 128
            (truncateBits hiSv.width hiSv.bits).toNat)
          have hEvLo32 : dpLoU32.evalInMem q.args q.callerMem =
              some (.scalar ⟨.i32, false, lo32Bits⟩) := by
            rw [dpLoU32, SymValV2.evalInMem_intCast, hEvLo16]
            dsimp only [valIntCast?, evalIntToIntCast, intLikeBits, u32Ty]
            rw [hLoS, ite_bool_false rfl]
          have hEvHi32 : dpHiU32.evalInMem q.args q.callerMem =
              some (.scalar ⟨.i32, false, hi32Bits⟩) := by
            rw [dpHiU32, SymValV2.evalInMem_intCast, hEvHi16]
            dsimp only [valIntCast?, evalIntToIntCast, intLikeBits, u32Ty]
            rw [hHiS, ite_bool_false rfl]
          have hChkLo32 : checkValV2 (.scalar ⟨.i32, false, lo32Bits⟩) u32Ty =
              true := by
            dsimp only [u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          have hChkHi32 : checkValV2 (.scalar ⟨.i32, false, hi32Bits⟩) u32Ty =
              true := by
            dsimp only [u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          let shlAmt := (intEmod (decodeScalar ⟨.i32, false, BitVec.ofNat 128 16⟩)
            (Int.ofNat IntWidth.i32.bitWidth)).toNat
          let shlBits := truncateBits .i32 (bvOfInt 128
            (intShiftLeft (decodeScalar ⟨.i32, false, hi32Bits⟩) shlAmt))
          have hEvShl : dpShl.evalInMem q.args q.callerMem =
              some (.scalar ⟨.i32, false, shlBits⟩) := by
            rw [dpShl, SymValV2.evalInMem_binOp, hEvHi32,
              SymValV2.evalInMem_conc]
            dsimp only [valBinOp?, evalBinOp, evalShiftOp, truncateScalar,
              BinOp.isShift, BinOp.isUnchecked]
            rfl
          have hChkShl : checkValV2 (.scalar ⟨.i32, false, shlBits⟩) u32Ty =
              true := by
            dsimp only [u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          let outBits := truncateBits .i32 (bvOr
            (truncateBits .i32 shlBits) (truncateBits .i32 lo32Bits))
          let outV : Val := .scalar ⟨.i32, false, outBits⟩
          have hEvOut : dpOut.evalInMem q.args q.callerMem = some outV := by
            rw [dpOut, SymValV2.evalInMem_binOp, hEvShl, hEvLo32]
            dsimp only [valBinOp?, evalBinOp, BinOp.isShift, IntWidth.beq]
            rfl
          have hChkOut : checkValV2 outV u32Ty = true := by
            dsimp only [outV, u32Ty, checkValV2, checkVal, Val.ty?]
            rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
          have hRes := symExecV2_exact_of_tree
            (p := decodePackProg) (defId := 0) (body := decodePackBody) (q := q)
            (out := .returned ⟨outV, q.callerMem⟩)
            (onCutBlock := fun _ _ _ => False)
            (onCutCall := fun _ _ _ _ _ _ => False)
            rfl (by decide) hValid rfl hArgLen canary_decode_pack_tree
            (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
            (SymTreeHoldsV2.ret_entry
              ⟨⟨arrV, hEv0, hChkArr⟩, ⟨.scalar loSv, hEvLo16, hChkLoU16⟩,
                ⟨_, hEvLo32, hChkLo32⟩, ⟨_, hEvHi32, hChkHi32⟩,
                ⟨_, hEvShl, hChkShl⟩, ⟨outV, hEvOut, hChkOut⟩, trivial⟩
              hValid.1 hEvOut rfl rfl rfl)
          exact ⟨arrV, .scalar hiSv, outV, hArgs, hEvOut, hRes⟩
  | optionVal o => cases o <;> cases hCheck
  | boxPtr _ o => cases o <;> cases hCheck
  | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | slicePtr _ _ | array _ | rangeTo _ | rangeFrom _ | range _ _
  | vec _ _ _ | adtVal _ _ | bytes _ => cases hCheck

/-! ## Canary 8: Checked Add (`addWithOverflow` + Partial-Tuple Moves) -/

@[expose] def addOvTy : MirTy := .tuple [u16Ty, .bool]

@[expose] def checkedAddBody : Body :=
  mkCanaryBody "canary::checked_add_u16"
    [u16Ty, u16Ty, u16Ty, addOvTy, .bool] 2
    [ { statements :=
          [ .storageLive 3
          , .assign ⟨3, []⟩ (.binaryOp .addWithOverflow (.copy ⟨1, []⟩) (.copy ⟨2, []⟩))
          , .storageLive 4
          , .assign ⟨4, []⟩ (.use (.move ⟨3, [.field 1 .bool]⟩)) ]
        terminator := .assert (.move ⟨4, []⟩) false (.overflow .add) 1 .continue_ }
    , { statements :=
          [ .storageDead 4
          , .assign ⟨0, []⟩ (.use (.move ⟨3, [.field 0 u16Ty]⟩))
          , .storageDead 3 ]
        terminator := .return_ } ]

@[expose] def checkedAddProg : Program := mkCanaryProg checkedAddBody

@[expose] def addOvSv : SymValV2 := .binOp .addWithOverflow (.arg 0) (.arg 1)

private theorem canary_checked_add_tree :
    symExecTreeV2 checkedAddBody SymCutConfigV2.empty 16
      (initSymFrameV2 0 checkedAddBody) [] =
      .ok (.assertGuard (.projField 1 addOvSv) false
        [ .checkVal addOvSv addOvTy
        , .checkVal addOvSv addOvTy
        , .checkVal (.projField 1 addOvSv) .bool ]
        (.ret u16Ty (.projField 0 addOvSv)
          [.checkVal (.projField 0 addOvSv) u16Ty] .entry)) := rfl

theorem canary_checked_add_verified (q : Query)
    (hValid : ValidEntryArgsV2 checkedAddBody q)
    (a b : ScalarVal)
    (hArgs : q.args = [.scalar a, .scalar b])
    (hNoOv : a.bits.toNat + b.bits.toNat < 65536) :
    let sumV : Val := .scalar ⟨.i16, false,
      truncateBits .i16 (BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat))⟩
    WellFormedV2 (entryProgForBody checkedAddProg 0) q ∧
    BehaviorV2 (entryProgForBody checkedAddProg 0) q
      (.returned ⟨sumV, q.callerMem⟩) ∧
    SatisfiesPostV2 (entryProgForBody checkedAddProg 0) q
      (fun o => o = .returned ⟨sumV, q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 [.scalar a, .scalar b] [u16Ty, u16Ty] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hCa : checkValV2 (.scalar a) u16Ty = true :=
    ((Bool.and_eq_true _ _).mp hMatch).1
  have hCb : checkValV2 (.scalar b) u16Ty = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
  let ⟨a', hAEq, hAw, hAs, hAwf⟩ := checkValV2_int_inv hCa
  let ⟨b', hBEq, hBw, hBs, hBwf⟩ := checkValV2_int_inv hCb
  cases hAEq; cases hBEq
  have hArgLen : ∀ k, k < checkedAddBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.scalar a, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar b, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  let sumBits := truncateBits .i16 (BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat))
  let sumV : Val := .scalar ⟨.i16, false, sumBits⟩
  have hTruncA : truncateBits .i16 a.bits = a.bits := by
    unfold ScalarVal.wf at hAwf; rw [hAw] at hAwf; exact eq_of_beq hAwf
  have hTruncB : truncateBits .i16 b.bits = b.bits := by
    unfold ScalarVal.wf at hBwf; rw [hBw] at hBwf; exact eq_of_beq hBwf
  have hSumLt128 : a.bits.toNat + b.bits.toNat < Nat.pow 2 128 :=
    Nat.lt_of_lt_of_le hNoOv (by decide)
  have hMod128 : (BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat)).toNat =
      a.bits.toNat + b.bits.toNat :=
    Nat.mod_eq_of_lt hSumLt128
  have hTruncSum : sumBits = BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat) := by
    apply truncateBits_of_toNat_lt
    rw [hMod128]
    exact hNoOv
  have hEvOv : addOvSv.evalInMem q.args q.callerMem =
      some (.tuple [sumV, .bool false]) := by
    rw [addOvSv, SymValV2.evalInMem_binOp, SymValV2.evalInMem_arg,
      SymValV2.evalInMem_arg, hArgs]
    dsimp only [Trusted.MirSemantics.getElem?, valBinOp?, evalBinOp, decodeScalar]
    rw [hAw, hBw, hAs, hBs]
    rw [ite_bool_false rfl, ite_bool_false rfl, hTruncA, hTruncB]
    have hGe0 : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) < 0) :=
      fun h => by cases h
    have hLt128I : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) ≥
        HPow.hPow (2 : Int) 128) := by
      intro hGe
      have hPos : 0 < Nat.pow 2 128 - (a.bits.toNat + b.bits.toNat) :=
        Nat.sub_pos_of_lt hSumLt128
      change Int.NonNeg (Int.subNatNat (a.bits.toNat + b.bits.toNat) (Nat.pow 2 128)) at hGe
      dsimp only [Int.subNatNat] at hGe
      cases hD : Nat.pow 2 128 - (a.bits.toNat + b.bits.toNat) with
      | zero => rw [hD] at hPos; exact Nat.not_lt_zero 0 hPos
      | succ k => rw [hD] at hGe; cases hGe
    have hBvNat : bvOfInt 128 (Int.ofNat (a.bits.toNat + b.bits.toNat)) =
        BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat) :=
      bitVec_eq_of_toNat_eq (bvOfInt_ofNat_toNat 128 _)
    have hNeqFalse : (sumBits != BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat)) =
        false := by
      rw [hTruncSum]; exact bne_self_eq_false _
    have hShift : BinOp.addWithOverflow.isShift = false := rfl
    have hTyBad : (!(IntWidth.beq .i16 .i16 && (false == false))) = false := rfl
    rw [ite_bool_false hShift, ite_bool_false hTyBad]
    dsimp only [evalArithOp, truncateScalar]
    have hDiv : (false && (Int.ofNat b.bits.toNat == 0)) = false := rfl
    have hMin : (false && false &&
        (Int.ofNat a.bits.toNat == signedMinInt .i16 &&
         Int.ofNat b.bits.toNat == Neg.neg 1)) = false := rfl
    rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
    dsimp only
    have hAddInt :
        Int.ofNat a.bits.toNat + Int.ofNat b.bits.toNat =
          Int.ofNat (a.bits.toNat + b.bits.toNat) := rfl
    rw [hAddInt, hBvNat, decide_eq_false hGe0, decide_eq_false hLt128I]
    have hUnchk : BinOp.addWithOverflow.isUnchecked = false := rfl
    have hOv : BinOp.addWithOverflow.isOverflowing = true := rfl
    rw [hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_true hOv,
      ite_bool_false rfl]
    change some (Val.tuple [sumV, .bool ((false || false) ||
      (sumBits != BitVec.ofNat 128 (a.bits.toNat + b.bits.toNat)))]) =
      some (Val.tuple [sumV, .bool false])
    rw [hNeqFalse]
    rfl
  have hChkSum : checkValV2 sumV u16Ty = true := by
    dsimp only [sumV, u16Ty, checkValV2, checkVal, Val.ty?]
    rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
  have hChkOv : checkValV2 (.tuple [sumV, .bool false]) addOvTy = true := by
    dsimp only [addOvTy, checkValV2, checkValV2List]
    rw [hChkSum]; rfl
  have hEvF1 : (SymValV2.projField 1 addOvSv).evalInMem q.args q.callerMem =
      some (.bool false) := by
    rw [SymValV2.evalInMem_projField, hEvOv]; rfl
  have hEvF0 : (SymValV2.projField 0 addOvSv).evalInMem q.args q.callerMem =
      some sumV := by
    rw [SymValV2.evalInMem_projField, hEvOv]; rfl
  exact symExecV2_exact_of_tree
    (p := checkedAddProg) (defId := 0) (body := checkedAddBody) (q := q)
    (out := .returned ⟨sumV, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_checked_add_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨_, hEvOv, hChkOv⟩, ⟨_, hEvOv, hChkOv⟩, ⟨.bool false, hEvF1, rfl⟩, trivial⟩,
      hEvF1,
      ⟨⟨⟨sumV, hEvF0, hChkSum⟩, trivial⟩,
        entryMemoryWithCaller q.callerMem, sumV, rfl, hEvF0, rfl, rfl,
        by rw [extractCallerMemory_entry q.callerMem hValid.1]⟩⟩

/-! ## Canary 9: Fail-Closed Negative Canaries for Unsupported Ops -/

@[expose] def badOffsetBody : Body :=
  mkCanaryBody "canary::bad_offset" [u32Ty, u32Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨1, []⟩))]
        terminator := .return_ } ]

theorem canary_neg_binop_offset :
    symExecTreeV2 badOffsetBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badOffsetBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.binaryOp .offset (.copy ⟨1, []⟩) (.copy ⟨1, []⟩)))) := rfl

@[expose] def badCastBody : Body :=
  mkCanaryBody "canary::bad_cast" [u32Ty, u32Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) u32Ty)]
        terminator := .return_ } ]

theorem canary_neg_cast_ptrToPtr :
    symExecTreeV2 badCastBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badCastBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) u32Ty))) := rfl

@[expose] def badCastConstToMutBody : Body :=
  mkCanaryBody "canary::bad_const_to_mut"
    [.rawPtr .mut u8Ty, .rawPtr .shared u8Ty] 1
    [ { statements :=
          [.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr .mut u8Ty))]
        terminator := .return_ } ]

theorem canary_neg_cast_constToMut :
    symExecTreeV2 badCastConstToMutBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badCastConstToMutBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩)
          (.rawPtr .mut u8Ty)))) := rfl

@[expose] def badCoreCallBody : Body :=
  mkCanaryBody "canary::bad_core_call"
    [.unit, .ref .mut (.vec u8Ty), u8Ty] 2
    [ { statements := []
        terminator := .coreCall .vecPush [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_ }
    , { statements := []
        terminator := .return_ } ]

theorem canary_neg_coreCall_vecPush :
    symExecTreeV2 badCoreCallBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badCoreCallBody) [] =
      .error (.unsupportedTerm
        (.coreCall .vecPush [.copy ⟨1, []⟩, .copy ⟨2, []⟩]
          ⟨0, []⟩ (some 1) .continue_)) := rfl

@[expose] def badIndexOobBody : Body :=
  mkCanaryBody "canary::bad_index_oob" [u8Ty, arr4Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨1, [.constantIndex 4 4 false]⟩))]
        terminator := .return_ } ]

theorem canary_neg_constIndex_oob :
    symExecTreeV2 badIndexOobBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badIndexOobBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.use (.copy ⟨1, [.constantIndex 4 4 false]⟩)))) := rfl

/-! ## Canary 10: `SymMemV2` Store & Read-After-Write (`*p = v; *p + *q`) -/

@[expose] def ptrMutU32Ty : MirTy := .rawPtr .mut u32Ty
@[expose] def ptrConstU32Ty : MirTy := .rawPtr .shared u32Ty

@[expose] def derefWriteReadBody : Body :=
  mkCanaryBody "canary::deref_write_read"
    [u32Ty, ptrMutU32Ty, ptrConstU32Ty, u32Ty, u32Ty, u32Ty] 3
    [ { statements :=
          [ .storageLive 4
          , .storageLive 5
          , .assign ⟨1, [.deref]⟩ (.use (.copy ⟨3, []⟩))
          , .assign ⟨4, []⟩ (.use (.copy ⟨1, [.deref]⟩))
          , .assign ⟨5, []⟩ (.use (.copy ⟨2, [.deref]⟩))
          , .assign ⟨0, []⟩ (.binaryOp .add (.move ⟨4, []⟩) (.move ⟨5, []⟩))
          , .storageDead 5
          , .storageDead 4 ]
        terminator := .return_ } ]

@[expose] def derefWriteReadProg : Program := mkCanaryProg derefWriteReadBody

@[expose] def dwrMem1 : SymMemV2 := .store .entry (.arg 0) u32Ty (.arg 2)
@[expose] def dwrLoad1 : SymValV2 := .load dwrMem1 (.arg 0) u32Ty
@[expose] def dwrLoad2 : SymValV2 := .load dwrMem1 (.arg 1) u32Ty
@[expose] def dwrSum : SymValV2 := .binOp .add dwrLoad1 dwrLoad2

private theorem canary_deref_write_read_tree :
    symExecTreeV2 derefWriteReadBody SymCutConfigV2.empty 16
        (initSymFrameV2 0 derefWriteReadBody) [] =
      .ok (.ret u32Ty dwrSum
        [ .writable .entry (.arg 0) u32Ty (.arg 2)
        , .readable dwrMem1 (.arg 0) u32Ty
        , .checkVal dwrLoad1 u32Ty
        , .readable dwrMem1 (.arg 1) u32Ty
        , .checkVal dwrLoad2 u32Ty
        , .checkVal dwrSum u32Ty ] dwrMem1) := rfl

theorem canary_deref_write_read_verified
    (q : Query) (hValid : ValidEntryArgsV2 derefWriteReadBody q)
    (p1 p2 : PtrVal) (sv1 sv2 : ScalarVal) (mem1 : MemoryState)
    (hArgs : q.args = [.ptr p1, .ptr p2, .scalar sv1])
    (hWrite : writeMemPtrV2
      (entryMemoryForArgsV2 q.callerMem
        [ptrMutU32Ty, ptrConstU32Ty, u32Ty] q.args)
      u32Ty p1 (.scalar sv1) = .ok mem1)
    (hDisj :
      match p1.allocId, p2.allocId with
      | none, _ => True
      | some _, none => True
      | some a1, some a2 =>
        a1 ≠ a2 ∨
        p1.offsetBytes.toNat + 4 ≤ p2.offsetBytes.toNat ∨
        p2.offsetBytes.toNat + 4 ≤ p1.offsetBytes.toNat)
    (hRead2 : readMemPtrV2
      (entryMemoryForArgsV2 q.callerMem
        [ptrMutU32Ty, ptrConstU32Ty, u32Ty] q.args)
      u32Ty p2 = .ok (.scalar sv2))
    (hChk2 : checkValV2 (.scalar sv2) u32Ty = true) :
    let sumV : Val := .scalar ⟨.i32, false, truncateBits .i32 (bvOfInt 128
      (Int.ofNat sv1.bits.toNat + Int.ofNat sv2.bits.toNat))⟩
    let out : TerminalOut := .returned ⟨sumV, extractCallerMemory q.callerMem mem1⟩
    WellFormedV2 (entryProgForBody derefWriteReadProg 0) q ∧
      BehaviorV2 (entryProgForBody derefWriteReadProg 0) q out ∧
      SatisfiesPostV2 (entryProgForBody derefWriteReadProg 0) q (fun o => o = out) := by
  let base := entryMemoryForArgsV2 q.callerMem
    [ptrMutU32Ty, ptrConstU32Ty, u32Ty] q.args
  have hMatch :
      checkArgsMatchV2 [.ptr p1, .ptr p2, .scalar sv1]
        [ptrMutU32Ty, ptrConstU32Ty, u32Ty] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hChk1 : checkValV2 (.scalar sv1) u32Ty = true :=
    ((Bool.and_eq_true _ _).mp
      ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).2).1
  let ⟨sv1', hEq1, hW1, hS1, hWf1⟩ := checkValV2_int_inv hChk1
  let ⟨sv2', hEq2, hW2, hS2, hWf2⟩ := checkValV2_int_inv hChk2
  cases hEq1; cases hEq2
  have hArgLen : ∀ k, k < derefWriteReadBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.ptr p1, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.ptr p2, rfl⟩
      | succ k2 =>
        cases k2 with
        | zero => rw [hArgs]; exact ⟨.scalar sv1, rfl⟩
        | succ k3 =>
          exact False.elim (Nat.not_lt_zero k3
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ hk))))
  have hEv0 : (SymValV2.arg 0).evalFrom q.args base = some (.ptr p1) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).evalFrom q.args base = some (.ptr p2) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hEv2 : (SymValV2.arg 2).evalFrom q.args base =
      some (.scalar sv1) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hMem1 : dwrMem1.evalFrom q.args base = some mem1 := by
    rw [dwrMem1, SymMemV2.evalFrom_store]
    change (match (SymMemV2.entry).evalFrom q.args base with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalFrom q.args base with
        | none => none
        | some pv =>
          match (SymValV2.arg 2).evalFrom q.args base with
          | none => none
          | some v => valStoreMem? ms u32Ty pv v) = some mem1
    rw [show (SymMemV2.entry).evalFrom q.args base = some base from rfl,
      hEv0, hEv2]
    dsimp only [valStoreMem?]
    rw [hWrite]
  have hReadSame : readMemPtrV2 mem1 u32Ty p1 = .ok (.scalar sv1) :=
    readMemPtrV2_writeMemPtrV2_int_same hWrite
  let ⟨wBs, hWEnc, hWLen, _⟩ := decodeValV2_encodeValV2_int hChk1
  have hDisj' :
      match p1.allocId, p2.allocId with
      | none, _ => True
      | some _, none => True
      | some a1, some a2 =>
        a1 ≠ a2 ∨
        p1.offsetBytes.toNat + wBs.length ≤ p2.offsetBytes.toNat ∨
        p2.offsetBytes.toNat + (intLayout .i32).size ≤ p1.offsetBytes.toNat := by
    rw [hWLen]; exact hDisj
  have hReadOther : readMemPtrV2 mem1 u32Ty p2 = .ok (.scalar sv2) := by
    rw [readMemPtrV2_writeMemPtrV2_disjoint (rLay := intLayout .i32)
      rfl rfl hWEnc hDisj' hWrite, hRead2]
  have hEvLoad1 : dwrLoad1.evalFrom q.args base = some (.scalar sv1) := by
    rw [dwrLoad1, SymValV2.evalFrom_load, hMem1, hEv0]
    dsimp only [valLoadMem?]; rw [hReadSame]
  have hEvLoad2 : dwrLoad2.evalFrom q.args base = some (.scalar sv2) := by
    rw [dwrLoad2, SymValV2.evalFrom_load, hMem1, hEv1]
    dsimp only [valLoadMem?]; rw [hReadOther]
  have hTrunc1 : truncateBits .i32 sv1.bits = sv1.bits := by
    unfold ScalarVal.wf at hWf1; rw [hW1] at hWf1; exact eq_of_beq hWf1
  have hTrunc2 : truncateBits .i32 sv2.bits = sv2.bits := by
    unfold ScalarVal.wf at hWf2; rw [hW2] at hWf2; exact eq_of_beq hWf2
  let sumBits := truncateBits .i32 (bvOfInt 128
    (Int.ofNat sv1.bits.toNat + Int.ofNat sv2.bits.toNat))
  let sumV : Val := .scalar ⟨.i32, false, sumBits⟩
  have hEvSum : dwrSum.evalFrom q.args base = some sumV := by
    rw [dwrSum, SymValV2.evalFrom_binOp, hEvLoad1, hEvLoad2]
    dsimp only [valBinOp?, evalBinOp, decodeScalar]
    rw [hW1, hW2, hS1, hS2]
    rw [ite_bool_false rfl, ite_bool_false rfl, hTrunc1, hTrunc2]
    have hSumLt128 : sv1.bits.toNat + sv2.bits.toNat < Nat.pow 2 128 := by
      have h1 : sv1.bits.toNat < intWidthModulus .i32 := by
        rw [← hTrunc1, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
      have h2 : sv2.bits.toNat < intWidthModulus .i32 := by
        rw [← hTrunc2, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add h1 h2) (by decide)
    have hGe0 : ¬ (Int.ofNat (sv1.bits.toNat + sv2.bits.toNat) < 0) :=
      fun h => by cases h
    have hLt128I : ¬ (Int.ofNat (sv1.bits.toNat + sv2.bits.toNat) ≥
        HPow.hPow (2 : Int) 128) := by
      intro hGe
      exact Nat.not_le_of_gt hSumLt128
        ((int_ofNat_le_iff (Nat.pow 2 128) (sv1.bits.toNat + sv2.bits.toNat)).mp hGe)
    have hShift : BinOp.add.isShift = false := rfl
    have hTyBad : (!(IntWidth.beq .i32 .i32 && (false == false))) = false := rfl
    rw [ite_bool_false hShift, ite_bool_false hTyBad]
    dsimp only [evalArithOp, truncateScalar]
    have hDiv : (false && (Int.ofNat sv2.bits.toNat == 0)) = false := rfl
    have hMin : (false && false &&
        (Int.ofNat sv1.bits.toNat == signedMinInt .i32 &&
         Int.ofNat sv2.bits.toNat == Neg.neg 1)) = false := rfl
    rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
    dsimp only
    have hAddInt :
        Int.ofNat sv1.bits.toNat + Int.ofNat sv2.bits.toNat =
          Int.ofNat (sv1.bits.toNat + sv2.bits.toNat) := rfl
    rw [hAddInt, decide_eq_false hGe0, decide_eq_false hLt128I]
    have hUnchk : BinOp.add.isUnchecked = false := rfl
    have hOv : BinOp.add.isOverflowing = false := rfl
    rw [hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_false hOv]
    rfl
  have hChkSum : checkValV2 sumV u32Ty = true := by
    dsimp only [sumV, u32Ty, checkValV2, checkVal, Val.ty?]
    rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
  exact symExecV2_exact_of_tree_forArgs
    (p := derefWriteReadProg) (defId := 0) (body := derefWriteReadBody) (q := q)
    (out := .returned ⟨sumV, extractCallerMemory q.callerMem mem1⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid hArgLen canary_deref_write_read_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨base, p1, .scalar sv1, mem1, rfl, hEv0, hEv2, hChk1, hWrite⟩,
      ⟨mem1, p1, .scalar sv1, hMem1, hEv0, hReadSame⟩,
      ⟨_, hEvLoad1, hChk1⟩,
      ⟨mem1, p2, .scalar sv2, hMem1, hEv1, hReadOther⟩,
      ⟨_, hEvLoad2, hChk2⟩,
      ⟨sumV, hEvSum, hChkSum⟩, trivial⟩,
      mem1, sumV, hMem1, hEvSum, rfl, rfl, rfl⟩

/-! ## Canary 11: `StructVal`, `.field` Copy, `.zeroSized` Struct, & `.move` Reject -/

@[expose] def pointStructLay : StructLayout := ⟨1, 8, 2, [0, 4]⟩
@[expose] def pointStructTy : MirTy := .struct_ pointStructLay [u32Ty, u32Ty]
@[expose] def zstStructTy : MirTy := .struct_ ⟨2, 0, 0, []⟩ []

@[expose] def structSumBody : Body :=
  mkCanaryBody "canary::struct_sum"
    [u32Ty, u32Ty, u32Ty, pointStructTy, zstStructTy, u32Ty, u32Ty] 2
    [ { statements :=
          [ .storageLive 3
          , .storageLive 4
          , .storageLive 5
          , .storageLive 6
          , .assign ⟨3, []⟩ (.aggregateStruct pointStructTy
              [.copy ⟨1, []⟩, .copy ⟨2, []⟩])
          , .assign ⟨4, []⟩ (.use (.constant ⟨zstStructTy, .zeroSized⟩))
          , .assign ⟨5, []⟩ (.use (.copy ⟨3, [.field 0 u32Ty]⟩))
          , .assign ⟨6, []⟩ (.use (.copy ⟨3, [.field 1 u32Ty]⟩))
          , .assign ⟨0, []⟩ (.binaryOp .add (.move ⟨5, []⟩) (.move ⟨6, []⟩))
          , .storageDead 6
          , .storageDead 5
          , .storageDead 4
          , .storageDead 3 ]
        terminator := .return_ } ]

@[expose] def structSumProg : Program := mkCanaryProg structSumBody

@[expose] def stPtSym : SymValV2 := .structVal pointStructTy [.arg 0, .arg 1]

private theorem canary_struct_sum_tree :
    symExecTreeV2 structSumBody SymCutConfigV2.empty 20
        (initSymFrameV2 0 structSumBody) [] =
      .ok (.ret u32Ty (.binOp .add (.arg 0) (.arg 1))
        [ .checkVal (.arg 0) u32Ty
        , .checkVal (.arg 1) u32Ty
        , .checkVal stPtSym pointStructTy
        , .checkVal (.conc (.tuple [])) zstStructTy
        , .checkVal (.arg 0) u32Ty
        , .checkVal (.arg 1) u32Ty
        , .checkVal (.binOp .add (.arg 0) (.arg 1)) u32Ty ] .entry) := rfl

theorem canary_struct_sum_verified (q : Query)
    (hValid : ValidEntryArgsV2 structSumBody q)
    (a b : ScalarVal) (hArgs : q.args = [.scalar a, .scalar b]) :
    let sumV : Val := .scalar ⟨.i32, false, truncateBits .i32 (bvOfInt 128
      (Int.ofNat a.bits.toNat + Int.ofNat b.bits.toNat))⟩
    WellFormedV2 (entryProgForBody structSumProg 0) q ∧
    BehaviorV2 (entryProgForBody structSumProg 0) q
      (.returned ⟨sumV, q.callerMem⟩) ∧
    SatisfiesPostV2 (entryProgForBody structSumProg 0) q
      (fun o => o = .returned ⟨sumV, q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 [.scalar a, .scalar b] [u32Ty, u32Ty] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hCa : checkValV2 (.scalar a) u32Ty = true :=
    ((Bool.and_eq_true _ _).mp hMatch).1
  have hCb : checkValV2 (.scalar b) u32Ty = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
  let ⟨a', hAEq, hAw, hAs, hAwf⟩ := checkValV2_int_inv hCa
  let ⟨b', hBEq, hBw, hBs, hBwf⟩ := checkValV2_int_inv hCb
  cases hAEq; cases hBEq
  have hArgLen : ∀ k, k < structSumBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.scalar a, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar b, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
      some (.scalar a) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).evalInMem q.args q.callerMem =
      some (.scalar b) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEvPt : stPtSym.evalInMem q.args q.callerMem =
      some (.tuple [.scalar a, .scalar b]) := by
    rw [stPtSym, SymValV2.evalInMem_structVal]
    dsimp only [evalSymValsV2InMem, evalSymValsV2From, List.foldr]
    rw [SymValV2.evalFrom_arg, SymValV2.evalFrom_arg, hArgs]; rfl
  have hChkPt :
      checkValV2 (.tuple [.scalar a, .scalar b]) pointStructTy = true := by
    dsimp only [pointStructTy, checkValV2, checkValV2List]
    rw [hCa, hCb]; rfl
  have hTruncA : truncateBits .i32 a.bits = a.bits := by
    unfold ScalarVal.wf at hAwf; rw [hAw] at hAwf; exact eq_of_beq hAwf
  have hTruncB : truncateBits .i32 b.bits = b.bits := by
    unfold ScalarVal.wf at hBwf; rw [hBw] at hBwf; exact eq_of_beq hBwf
  let sumBits := truncateBits .i32 (bvOfInt 128
    (Int.ofNat a.bits.toNat + Int.ofNat b.bits.toNat))
  let sumV : Val := .scalar ⟨.i32, false, sumBits⟩
  have hEvSum : (SymValV2.binOp .add (.arg 0) (.arg 1)).evalInMem q.args
      q.callerMem = some sumV := by
    rw [SymValV2.evalInMem_binOp, hEv0, hEv1]
    dsimp only [valBinOp?, evalBinOp, decodeScalar]
    rw [hAw, hBw, hAs, hBs, ite_bool_false rfl, ite_bool_false rfl,
      hTruncA, hTruncB]
    have hSumLt128 : a.bits.toNat + b.bits.toNat < Nat.pow 2 128 := by
      have h1 : a.bits.toNat < intWidthModulus .i32 := by
        rw [← hTruncA, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
      have h2 : b.bits.toNat < intWidthModulus .i32 := by
        rw [← hTruncB, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add h1 h2) (by decide)
    have hGe0 : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) < 0) :=
      fun h => by cases h
    have hLt128I : ¬ (Int.ofNat (a.bits.toNat + b.bits.toNat) ≥
        HPow.hPow (2 : Int) 128) := by
      intro hGe
      exact Nat.not_le_of_gt hSumLt128
        ((int_ofNat_le_iff (Nat.pow 2 128) (a.bits.toNat + b.bits.toNat)).mp hGe)
    have hShift : BinOp.add.isShift = false := rfl
    have hTyBad : (!(IntWidth.beq .i32 .i32 && (false == false))) = false := rfl
    rw [ite_bool_false hShift, ite_bool_false hTyBad]
    dsimp only [evalArithOp, truncateScalar]
    have hDiv : (false && (Int.ofNat b.bits.toNat == 0)) = false := rfl
    have hMin : (false && false &&
        (Int.ofNat a.bits.toNat == signedMinInt .i32 &&
         Int.ofNat b.bits.toNat == Neg.neg 1)) = false := rfl
    rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
    dsimp only
    have hAddInt :
        Int.ofNat a.bits.toNat + Int.ofNat b.bits.toNat =
          Int.ofNat (a.bits.toNat + b.bits.toNat) := rfl
    rw [hAddInt, decide_eq_false hGe0, decide_eq_false hLt128I]
    have hUnchk : BinOp.add.isUnchecked = false := rfl
    have hOv : BinOp.add.isOverflowing = false := rfl
    rw [hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_false hOv]
    rfl
  have hChkSum : checkValV2 sumV u32Ty = true := by
    dsimp only [sumV, u32Ty, checkValV2, checkVal, Val.ty?]
    rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
  exact symExecV2_exact_of_tree
    (p := structSumProg) (defId := 0) (body := structSumBody) (q := q)
    (out := .returned ⟨sumV, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_struct_sum_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (SymTreeHoldsV2.ret_entry
      ⟨⟨_, hEv0, hCa⟩, ⟨_, hEv1, hCb⟩, ⟨_, hEvPt, hChkPt⟩,
        ⟨.tuple [], rfl, rfl⟩, ⟨_, hEv0, hCa⟩, ⟨_, hEv1, hCb⟩,
        ⟨sumV, hEvSum, hChkSum⟩, trivial⟩
      hValid.1 hEvSum rfl rfl rfl)

@[expose] def badStructMoveBody : Body :=
  mkCanaryBody "canary::bad_struct_field_move" [u32Ty, pointStructTy] 1
    [ { statements := [.assign ⟨0, []⟩ (.use (.move ⟨1, [.field 0 u32Ty]⟩))]
        terminator := .return_ } ]

theorem canary_neg_struct_field_move :
    symExecTreeV2 badStructMoveBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 badStructMoveBody) [] =
      .error (.unsupportedStmt
        (.assign ⟨0, []⟩ (.use (.move ⟨1, [.field 0 u32Ty]⟩)))) := rfl

/-! ## Canary 12: Integer `SwitchInt`, `.discriminant`, `.sliceLen`, `.sysrootCall` -/

@[expose] def intSwitchBody : Body :=
  mkCanaryBody "canary::int_switch_sysroot"
    [u16Ty, u8Ty, u16Ty, u16Ty] 2
    [ { statements := []
        terminator := .switchInt (.copy ⟨1, []⟩) ⟨[(0, 1), (1, 2)], 3⟩ }
    , { statements := [.assign ⟨0, []⟩ (.use (.constant ⟨u16Ty, .scalar (BitVec.ofNat 128 10)⟩))]
        terminator := .return_ }
    , { statements := [.assign ⟨3, []⟩ (.use (.constant ⟨u16Ty, .scalar (BitVec.ofNat 128 20)⟩))]
        terminator := .sysrootCall ⟨.wrappingAdd, .i16, false⟩
          [.copy ⟨2, []⟩, .move ⟨3, []⟩] ⟨0, []⟩ (some 4) .continue_ }
    , { statements := [.assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩))]
        terminator := .return_ }
    , { statements := []
        terminator := .return_ } ]

@[expose] def intSwitchProg : Program := mkCanaryProg intSwitchBody

private theorem canary_int_switch_tree :
    symExecTreeV2 intSwitchBody SymCutConfigV2.empty 16
        (initSymFrameV2 0 intSwitchBody) [] =
      .ok (.splitInt .i8 false (.arg 0)
        []
        (.cons (BitVec.ofNat 128 0)
          (.ret u16Ty (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 10⟩))
            [.checkVal (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 10⟩)) u16Ty] .entry)
          (.cons (BitVec.ofNat 128 1)
            (.ret u16Ty (.binOp .add (.arg 1)
                (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 20⟩)))
              [ .checkVal (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 20⟩)) u16Ty
              , .checkVal (.binOp .add (.arg 1)
                  (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 20⟩))) u16Ty ] .entry)
            (.nil (.ret u16Ty (.arg 1) [.checkVal (.arg 1) u16Ty] .entry))))) := rfl

/-- End-to-end Stage-B verification of `intSwitchBody` (`.splitInt` +
`.sysrootCall` `wrappingAdd` on `u16`). -/
theorem canary_int_switch_verified (q : Query)
    (hValid : ValidEntryArgsV2 intSwitchBody q) :
    ∃ (tagSv valSv : ScalarVal),
      q.args = [.scalar tagSv, .scalar valSv] ∧
      let expected : Val :=
        if truncateBits .i8 tagSv.bits == truncateBits .i8 (BitVec.ofNat 128 0) then
          .scalar ⟨.i16, false, BitVec.ofNat 128 10⟩
        else if truncateBits .i8 tagSv.bits == truncateBits .i8 (BitVec.ofNat 128 1) then
          .scalar ⟨.i16, false, truncateBits .i16
            (bvOfInt 128 (Int.ofNat valSv.bits.toNat + 20))⟩
        else
          .scalar valSv
      WellFormedV2 (entryProgForBody intSwitchProg 0) q ∧
        BehaviorV2 (entryProgForBody intSwitchProg 0) q
          (.returned ⟨expected, q.callerMem⟩) ∧
        SatisfiesPostV2 (entryProgForBody intSwitchProg 0) q
          (fun o => o = .returned ⟨expected, q.callerMem⟩) := by
  cases hArgs : q.args with
  | nil => have h := hValid.2.1; rw [hArgs] at h; cases h
  | cons a rest1 =>
    cases rest1 with
    | nil =>
      have h := hValid.2.1; rw [hArgs] at h
      have hR := ((Bool.and_eq_true _ _).mp h).2; cases hR
    | cons b rest2 =>
      cases rest2 with
      | cons _ _ =>
        have h := hValid.2.1; rw [hArgs] at h
        have hR := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).2).2
        cases hR
      | nil =>
        have hMatch : checkArgsMatchV2 [a, b] [u8Ty, u16Ty] = true := by
          have h := hValid.2.1; rw [hArgs] at h; exact h
        have hCa : checkValV2 a u8Ty = true :=
          ((Bool.and_eq_true _ _).mp hMatch).1
        have hCb : checkValV2 b u16Ty = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
        let ⟨tagSv, hEqA, hWA, hSA, hWfA⟩ := checkValV2_int_inv hCa
        let ⟨valSv, hEqB, hWB, hSB, hWfB⟩ := checkValV2_int_inv hCb
        subst hEqA; subst hEqB
        have hArgLen : ∀ k, k < intSwitchBody.argumentCount →
            ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
          intro k hk
          cases k with
          | zero => rw [hArgs]; exact ⟨.scalar tagSv, rfl⟩
          | succ k1 =>
            cases k1 with
            | zero => rw [hArgs]; exact ⟨.scalar valSv, rfl⟩
            | succ k2 =>
              exact False.elim (Nat.not_lt_zero k2
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
        have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
            some (.scalar tagSv) := by
          rw [SymValV2.evalInMem_arg, hArgs]; rfl
        have hEv1 : (SymValV2.arg 1).evalInMem q.args q.callerMem =
            some (.scalar valSv) := by
          rw [SymValV2.evalInMem_arg, hArgs]; rfl
        have hTruncB : truncateBits .i16 valSv.bits = valSv.bits := by
          unfold ScalarVal.wf at hWfB; rw [hWB] at hWfB; exact eq_of_beq hWfB
        let addVal : Val := .scalar ⟨.i16, false, truncateBits .i16
          (bvOfInt 128 (Int.ofNat valSv.bits.toNat + 20))⟩
        have hEvAdd :
            (SymValV2.binOp .add (.arg 1)
              (.conc (.scalar ⟨.i16, false, BitVec.ofNat 128 20⟩))).evalInMem
              q.args q.callerMem = some addVal := by
          rw [SymValV2.evalInMem_binOp, hEv1, SymValV2.evalInMem_conc]
          dsimp only [valBinOp?, evalBinOp]
          rw [show decodeScalar ⟨.i16, false, BitVec.ofNat 128 20⟩ = Int.ofNat 20 from rfl]
          dsimp only [decodeScalar]
          rw [hWB, hSB, ite_bool_false rfl, hTruncB]
          have hSumLt128 : valSv.bits.toNat + 20 < Nat.pow 2 128 := by
            have h1 : valSv.bits.toNat < intWidthModulus .i16 := by
              rw [← hTruncB, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
            exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right h1 20) (by decide)
          have hGe0 : ¬ (Int.ofNat (valSv.bits.toNat + 20) < 0) :=
            fun h => by cases h
          have hLt128I : ¬ (Int.ofNat (valSv.bits.toNat + 20) ≥
              HPow.hPow (2 : Int) 128) := by
            intro hGe
            exact Nat.not_le_of_gt hSumLt128
              ((int_ofNat_le_iff (Nat.pow 2 128) (valSv.bits.toNat + 20)).mp hGe)
          have hShift : BinOp.add.isShift = false := rfl
          have hTyBad : (!(IntWidth.beq .i16 .i16 && (false == false))) = false := rfl
          rw [ite_bool_false hShift, ite_bool_false hTyBad]
          dsimp only [evalArithOp, truncateScalar]
          have hDiv : (false && (Int.ofNat 20 == 0)) = false := rfl
          have hMin : (false && false &&
              (Int.ofNat valSv.bits.toNat == signedMinInt .i16 &&
               Int.ofNat 20 == Neg.neg 1)) = false := rfl
          rw [ite_bool_false hDiv, ite_bool_false hMin, ite_bool_false rfl]
          dsimp only
          have hAddInt : Int.ofNat valSv.bits.toNat + Int.ofNat 20 =
              Int.ofNat (valSv.bits.toNat + 20) := rfl
          rw [hAddInt, decide_eq_false hGe0, decide_eq_false hLt128I]
          have hUnchk : BinOp.add.isUnchecked = false := rfl
          have hOv : BinOp.add.isOverflowing = false := rfl
          rw [hUnchk, Bool.and_false, ite_bool_false rfl, ite_bool_false hOv]
          rfl
        have hChkAdd : checkValV2 addVal u16Ty = true := by
          dsimp only [addVal, u16Ty, checkValV2, checkVal, Val.ty?]
          rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
        let expected : Val :=
          if truncateBits .i8 tagSv.bits == truncateBits .i8 (BitVec.ofNat 128 0) then
            .scalar ⟨.i16, false, BitVec.ofNat 128 10⟩
          else if truncateBits .i8 tagSv.bits == truncateBits .i8 (BitVec.ofNat 128 1) then
            addVal
          else
            .scalar valSv
        refine ⟨tagSv, valSv, rfl, ?_⟩
        refine symExecV2_exact_of_tree
          (p := intSwitchProg) (defId := 0) (body := intSwitchBody) (q := q)
          (out := .returned ⟨expected, q.callerMem⟩)
          (onCutBlock := fun _ _ _ => False)
          (onCutCall := fun _ _ _ _ _ _ => False)
          rfl (by decide) hValid rfl hArgLen canary_int_switch_tree
          (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h) ?_
        refine ⟨trivial, tagSv, hEv0, hWA, hSA, hWfA, ?_⟩
        dsimp only [symSwitchBranchesHoldV2, symSwitchBranchesHoldV2From, expected]
        cases (truncateBits .i8 tagSv.bits ==
            truncateBits .i8 (BitVec.ofNat 128 0)) with
        | true =>
          rw [ite_bool_true rfl, ite_bool_true rfl]
          refine ⟨⟨⟨_, rfl, rfl⟩, trivial⟩, entryMemoryWithCaller q.callerMem,
            .scalar ⟨.i16, false, BitVec.ofNat 128 10⟩, rfl, rfl, rfl, rfl, ?_⟩
          rw [extractCallerMemory_entry q.callerMem hValid.1]
        | false =>
          rw [ite_bool_false rfl, ite_bool_false rfl]
          cases (truncateBits .i8 tagSv.bits ==
              truncateBits .i8 (BitVec.ofNat 128 1)) with
          | true =>
            rw [ite_bool_true rfl, ite_bool_true rfl]
            refine ⟨⟨⟨_, rfl, rfl⟩, ⟨addVal, hEvAdd, hChkAdd⟩, trivial⟩,
              entryMemoryWithCaller q.callerMem, addVal, rfl, hEvAdd, rfl, rfl, ?_⟩
            rw [extractCallerMemory_entry q.callerMem hValid.1]
          | false =>
            rw [ite_bool_false rfl, ite_bool_false rfl]
            refine ⟨⟨⟨_, hEv1, hCb⟩, trivial⟩, entryMemoryWithCaller q.callerMem,
              .scalar valSv, rfl, hEv1, rfl, rfl, ?_⟩
            rw [extractCallerMemory_entry q.callerMem hValid.1]

@[expose] def sliceLenCallBody : Body :=
  mkCanaryBody "canary::slice_len_call"
    [.int .isize false, .ref .shared (.slice u8Ty)] 1
    [ { statements := []
        terminator := .coreCall .sliceLen [.copy ⟨1, []⟩] ⟨0, []⟩ (some 1) .continue_ }
    , { statements := []
        terminator := .return_ } ]

@[expose] def sliceLenCallProg : Program := mkCanaryProg sliceLenCallBody

private theorem canary_slice_len_tree :
    symExecTreeV2 sliceLenCallBody SymCutConfigV2.empty 8
        (initSymFrameV2 0 sliceLenCallBody) [] =
      .ok (.ret (.int .isize false) (.sliceLen (.arg 0))
        [ .reborrowValid .entry .shared (.slice u8Ty) (.arg 0)
        , .checkVal (.sliceLen (.arg 0)) (.int .isize false) ] .entry) := rfl

theorem canary_slice_len_verified (q : Query)
    (hValid : ValidEntryArgsV2 sliceLenCallBody q) :
    ∃ p len, q.args = [.slicePtr p len] ∧
      let lenV : Val := .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
      WellFormedV2 (entryProgForBody sliceLenCallProg 0) q ∧
      BehaviorV2 (entryProgForBody sliceLenCallProg 0) q
        (.returned ⟨lenV, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody sliceLenCallProg 0) q
        (fun o => o = .returned ⟨lenV, q.callerMem⟩) := by
  let ⟨v, hArgs, hCheck⟩ := checkArgsMatchV2_singleton_inv hValid.2.1
  have hRV : refsValidInMem (entryMemoryWithCaller q.callerMem)
      (.ref .shared (.slice u8Ty)) v = true := by
    have h := hValid.2.2.1; rw [hArgs] at h; exact ((Bool.and_eq_true _ _).mp h).1
  have hRefOk : refValidInMem (entryMemoryWithCaller q.callerMem)
      .shared (.slice u8Ty) v = .ok () := by
    unfold refsValidInMem at hRV
    cases hR : refValidInMem (entryMemoryWithCaller q.callerMem)
        .shared (.slice u8Ty) v with
    | ok u => cases u; rfl
    | error _ => rw [hR] at hRV; cases hRV
  cases v with
  | slicePtr p len =>
    have hArgLen : ∀ k, k < sliceLenCallBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨.slicePtr p len, rfl⟩
      | succ k' => exact False.elim (Nat.not_lt_zero k' (Nat.lt_of_succ_lt_succ hk))
    have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
        some (.slicePtr p len) := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    let lenV : Val := .scalar ⟨.isize, false,
      truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩
    have hEvLen : (SymValV2.sliceLen (.arg 0)).evalInMem q.args q.callerMem =
        some lenV := by
      rw [SymValV2.evalInMem_sliceLen, hEv0]; rfl
    have hChkLen : checkValV2 lenV (.int .isize false) = true := by
      dsimp only [lenV, checkValV2, checkVal, Val.ty?]
      rw [scalarWf_truncateBits, ite_bool_true rfl]; rfl
    have hRes := symExecV2_exact_of_tree
      (p := sliceLenCallProg) (defId := 0) (body := sliceLenCallBody) (q := q)
      (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
      rfl (by decide) hValid rfl hArgLen canary_slice_len_tree
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      (SymTreeHoldsV2.ret_entry
        ⟨⟨entryMemoryWithCaller q.callerMem, .slicePtr p len, rfl, hEv0, hRefOk⟩,
          ⟨lenV, hEvLen, hChkLen⟩, trivial⟩
        hValid.1 hEvLen rfl rfl rfl)
    exact ⟨p, len, hArgs, hRes⟩
  | optionVal o => cases o <;> cases hCheck
  | boxPtr _ o => cases o <;> cases hCheck
  | bool _ | scalar _ | char _ | ordering _ | unit | enumVal _ _ | ptr _
  | tuple _ | array _ | rangeTo _ | rangeFrom _ | range _ _
  | vec _ _ _ | adtVal _ _ | bytes _ => cases hCheck

@[expose] def twoVariantEnumTy : EnumTy :=
  ⟨1, .i8, false, .scalar .i8 false, [0, 1]⟩

@[expose] def discrEnumBody : Body :=
  mkCanaryBody "canary::discr_enum" [u8Ty, .enum twoVariantEnumTy] 1
    [ { statements := [.assign ⟨0, []⟩ (.discriminant ⟨1, []⟩)]
        terminator := .return_ } ]

private theorem canary_discr_enum_tree :
    symExecTreeV2 discrEnumBody SymCutConfigV2.empty 6
        (initSymFrameV2 0 discrEnumBody) [] =
      .ok (.ret u8Ty (.discriminant (.enum twoVariantEnumTy) u8Ty (.arg 0))
        [.checkVal (.discriminant (.enum twoVariantEnumTy) u8Ty (.arg 0)) u8Ty] .entry) :=
  rfl

/-! ## Canary 13: Pointer Arithmetic, Casts, Slices, & Fail-Closed Negative Controls -/

@[expose] def ptrOpsBody : Body :=
  mkCanaryBody "canary::ptr_ops"
    [u8Ty, ptrConstU32Ty, .int .isize false, .rawPtr .shared u8Ty, u8Ty, .unit] 2
    [ { statements := [.storageLive 3, .storageLive 4, .storageLive 5]
        terminator := .coreCall (.ptrAdd .shared u32Ty)
          [.copy ⟨1, []⟩, .copy ⟨2, []⟩] ⟨1, []⟩ (some 1) .continue_ }
    , { statements :=
          [ .assign ⟨3, []⟩ (.cast .ptrToPtr (.copy ⟨1, []⟩) (.rawPtr .shared u8Ty))
          , .assign ⟨5, []⟩ (.unaryOp .ptrMetadata (.copy ⟨3, []⟩))
          , .assign ⟨0, []⟩ (.use (.copy ⟨3, [.deref]⟩))
          , .storageDead 5, .storageDead 4, .storageDead 3 ]
        terminator := .return_ } ]

@[expose] def ptrOpsProg : Program := mkCanaryProg ptrOpsBody

private theorem canary_ptr_ops_tree :
    symExecTreeV2 ptrOpsBody SymCutConfigV2.empty 16
        (initSymFrameV2 0 ptrOpsBody) [] =
      .ok (.ret u8Ty (.load .entry (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
          (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) u8Ty)
        [ .ptrAddInBounds .entry u32Ty (.arg 0) (.arg 1)
        , .checkVal (.ptrAdd .entry u32Ty (.arg 0) (.arg 1)) ptrConstU32Ty
        , .checkVal (.ptrAdd .entry u32Ty (.arg 0) (.arg 1)) ptrConstU32Ty
        , .checkVal (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) (.rawPtr .shared u8Ty)
        , .checkVal (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) (.rawPtr .shared u8Ty)
        , .checkVal (.conc .unit) .unit
        , .readable .entry (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) u8Ty
        , .checkVal (.load .entry (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) u8Ty) u8Ty ] .entry) := rfl

/-- End-to-end Stage-B verification of `ptrOpsBody` (`.ptrAdd` + `.ptrToPtr` +
`.ptrMetadata` + load) via `symExecV2_exact_of_tree_forArgs`. -/
theorem canary_ptr_ops_verified (q : Query)
    (hValid : ValidEntryArgsV2 ptrOpsBody q)
    (p p' : PtrVal) (cntSv bSv : ScalarVal)
    (hArgs : q.args = [.ptr p, .scalar cntSv])
    (hAdd : ptrAddInMem
      (entryMemoryForArgsV2 q.callerMem
        [ptrConstU32Ty, .int .isize false] q.args)
      4 p cntSv.bits.toNat = .ok p')
    (hRead : readMemPtrV2
      (entryMemoryForArgsV2 q.callerMem
        [ptrConstU32Ty, .int .isize false] q.args)
      u8Ty p' = .ok (.scalar bSv))
    (hChkB : checkValV2 (.scalar bSv) u8Ty = true) :
    WellFormedV2 (entryProgForBody ptrOpsProg 0) q ∧
      BehaviorV2 (entryProgForBody ptrOpsProg 0) q
        (.returned ⟨.scalar bSv, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody ptrOpsProg 0) q
        (fun o => o = .returned ⟨.scalar bSv, q.callerMem⟩) := by
  let base := entryMemoryForArgsV2 q.callerMem
    [ptrConstU32Ty, .int .isize false] q.args
  have hMatch : checkArgsMatchV2 [.ptr p, .scalar cntSv]
      [ptrConstU32Ty, .int .isize false] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hChkP : checkValV2 (.ptr p) ptrConstU32Ty = true :=
    ((Bool.and_eq_true _ _).mp hMatch).1
  have hWidthEq : p'.width = p.width := by
    unfold ptrAddInMem at hAdd
    dsimp only at hAdd
    cases hLt : Nat.blt (cntSv.bits.toNat * 4) isizeMaxBytes with
    | false => rw [hLt, Bool.not_false, ite_bool_true rfl] at hAdd; cases hAdd
    | true =>
      rw [hLt, Bool.not_true, ite_bool_false rfl] at hAdd
      cases hAid : p.allocId with
      | none =>
        rw [hAid] at hAdd
        dsimp only at hAdd
        cases hZ : Nat.beq (cntSv.bits.toNat * 4) 0 with
        | false => rw [hZ, ite_bool_false rfl] at hAdd; cases hAdd
        | true => rw [hZ, ite_bool_true rfl] at hAdd; cases hAdd; rfl
      | some aid =>
        rw [hAid] at hAdd
        dsimp only at hAdd
        cases hFind : findAllocation aid
            (entryMemoryForArgsV2 q.callerMem
              [ptrConstU32Ty, .int .isize false] q.args).allocations with
        | none => rw [hFind] at hAdd; cases hAdd
        | some a =>
          rw [hFind] at hAdd
          dsimp only at hAdd
          cases hLive : (!a.live || !Nat.ble (p.offsetBytes.toNat + cntSv.bits.toNat * 4)
              a.bytes.length) with
          | true => rw [hLive, ite_bool_true rfl] at hAdd; cases hAdd
          | false => rw [hLive, ite_bool_false rfl] at hAdd; cases hAdd; rfl
  have hChkP'U32 : checkValV2 (.ptr p') ptrConstU32Ty = true := by
    dsimp only [checkValV2, ptrConstU32Ty, u32Ty, isUnsizedTy] at hChkP
    dsimp only [checkValV2, ptrConstU32Ty, u32Ty, isUnsizedTy]
    rw [hWidthEq]; exact hChkP
  have hChkP'U8 : checkValV2 (.ptr p') (.rawPtr .shared u8Ty) = true := by
    dsimp only [checkValV2, ptrConstU32Ty, u32Ty, u8Ty, isUnsizedTy] at hChkP
    dsimp only [checkValV2, ptrConstU32Ty, u32Ty, u8Ty, isUnsizedTy]
    rw [hWidthEq]; exact hChkP
  have hArgLen : ∀ k, k < ptrOpsBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.ptr p, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar cntSv, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  have hEv0 : (SymValV2.arg 0).evalFrom q.args base = some (.ptr p) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).evalFrom q.args base = some (.scalar cntSv) := by
    rw [SymValV2.evalFrom_arg, hArgs]; rfl
  have hEvAdd : (SymValV2.ptrAdd .entry u32Ty (.arg 0) (.arg 1)).evalFrom
      q.args base = some (.ptr p') := by
    rw [SymValV2.evalFrom_ptrAdd]
    change (match (SymMemV2.entry).evalFrom q.args base with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalFrom q.args base with
        | none => none
        | some pv =>
          match (SymValV2.arg 1).evalFrom q.args base with
          | none => none
          | some cv => valPtrAddMem? ms u32Ty pv cv) = some (.ptr p')
    rw [show (SymMemV2.entry).evalFrom q.args base = some base from rfl,
      hEv0, hEv1]
    dsimp only [valPtrAddMem?]
    rw [show layoutOfTyV2 u32Ty = some ⟨4, 2⟩ from rfl]
    dsimp only
    rw [hAdd]
  have hEvCast : (SymValV2.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
      (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))).evalFrom q.args base =
        some (.ptr p') := by
    rw [SymValV2.evalFrom_ptrToPtr, hEvAdd]
    rfl
  have hEvLoad : (SymValV2.load .entry
      (.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
        (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))) u8Ty).evalFrom
      q.args base = some (.scalar bSv) := by
    rw [SymValV2.evalFrom_load]
    change (match (SymMemV2.entry).evalFrom q.args base with
      | none => none
      | some ms =>
        match (SymValV2.ptrToPtr ptrConstU32Ty (.rawPtr .shared u8Ty)
            (.ptrAdd .entry u32Ty (.arg 0) (.arg 1))).evalFrom q.args base with
        | none => none
        | some pv => valLoadMem? ms u8Ty pv) = some (.scalar bSv)
    rw [show (SymMemV2.entry).evalFrom q.args base = some base from rfl,
      hEvCast]
    dsimp only [valLoadMem?]
    rw [hRead]
  exact symExecV2_exact_of_tree_forArgs
    (p := ptrOpsProg) (defId := 0) (body := ptrOpsBody) (q := q)
    (out := .returned ⟨.scalar bSv, q.callerMem⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid hArgLen canary_ptr_ops_tree
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    (SymTreeHoldsV2From.ret_entry
      ⟨⟨base, ⟨4, 2⟩, p, cntSv, p', rfl, rfl, hEv0, hEv1, hAdd⟩,
        ⟨.ptr p', hEvAdd, hChkP'U32⟩, ⟨.ptr p', hEvAdd, hChkP'U32⟩,
        ⟨.ptr p', hEvCast, hChkP'U8⟩, ⟨.ptr p', hEvCast, hChkP'U8⟩,
        ⟨.unit, rfl, rfl⟩,
        ⟨base, p', .scalar bSv, rfl, hEvCast, hRead⟩,
        ⟨.scalar bSv, hEvLoad, hChkB⟩, trivial⟩
      (extractCallerMemory_entryForArgs q.callerMem
        [ptrConstU32Ty, .int .isize false] q.args hValid.1)
      hEvLoad rfl rfl rfl)

@[expose] def sliceDynElemBody : Body :=
  mkCanaryBody "canary::slice_dyn_elem"
    [u8Ty, .ref .mut (.slice u8Ty), .int .isize false] 2
    [ { statements :=
          [ .assign ⟨1, [.deref, .index 2]⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 7)⟩))
          , .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .index 2]⟩)) ]
        terminator := .return_ } ]

@[expose] def sliceDynElemProg : Program := mkCanaryProg sliceDynElemBody

@[expose] def sliceConstIdxBody : Body :=
  mkCanaryBody "canary::slice_const_idx"
    [u8Ty, .ref .mut (.slice u8Ty)] 1
    [ { statements :=
          [ .assign ⟨1, [.deref, .constantIndex 0 2 false]⟩
              (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 9)⟩))
          , .assign ⟨0, []⟩ (.use (.copy ⟨1, [.deref, .constantIndex 0 2 false]⟩)) ]
        terminator := .return_ } ]

@[expose] def sliceConstIdxProg : Program := mkCanaryProg sliceConstIdxBody

private theorem canary_slice_elem_trees :
    (let ptr0 := SymValV2.sliceDynElemPtr .entry u8Ty (.arg 0) (.arg 1)
     let v7 := SymValV2.conc (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩)
     let mem1 := SymMemV2.store .entry ptr0 u8Ty v7
     let ptr1 := SymValV2.sliceDynElemPtr mem1 u8Ty (.arg 0) (.arg 1)
     symExecTreeV2 sliceDynElemBody SymCutConfigV2.empty 10
         (initSymFrameV2 0 sliceDynElemBody) [] =
       .ok (.ret u8Ty (.load mem1 ptr1 u8Ty)
         [ .sliceDynElemValid .entry u8Ty (.arg 0) (.arg 1)
         , .writable .entry ptr0 u8Ty v7
         , .sliceDynElemValid mem1 u8Ty (.arg 0) (.arg 1)
         , .readable mem1 ptr1 u8Ty
         , .checkVal (.load mem1 ptr1 u8Ty) u8Ty ] mem1)) ∧
    (let ptr0 := SymValV2.sliceConstElemPtr .entry u8Ty (.arg 0) 0 2 false
     let v9 := SymValV2.conc (.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩)
     let mem1 := SymMemV2.store .entry ptr0 u8Ty v9
     let ptr1 := SymValV2.sliceConstElemPtr mem1 u8Ty (.arg 0) 0 2 false
     symExecTreeV2 sliceConstIdxBody SymCutConfigV2.empty 10
         (initSymFrameV2 0 sliceConstIdxBody) [] =
       .ok (.ret u8Ty (.load mem1 ptr1 u8Ty)
         [ .sliceConstElemValid .entry u8Ty (.arg 0) 0 2 false
         , .writable .entry ptr0 u8Ty v9
         , .sliceConstElemValid mem1 u8Ty (.arg 0) 0 2 false
         , .readable mem1 ptr1 u8Ty
         , .checkVal (.load mem1 ptr1 u8Ty) u8Ty ] mem1)) := ⟨rfl, rfl⟩

/-- End-to-end Stage-B verification of `sliceDynElemBody` (`[.deref, .index]`
store followed by read-after-write load). -/
theorem canary_slice_dyn_elem_verified (q : Query)
    (hValid : ValidEntryArgsV2 sliceDynElemBody q)
    (p : PtrVal) (len : UInt64) (idxSv : ScalarVal)
    (aid : AllocId) (offOut : Nat) (mem1 : MemoryState)
    (hArgs : q.args = [.slicePtr p len, .scalar idxSv])
    (hAddr0 : sliceElemAddrV2 (entryMemoryWithCaller q.callerMem) u8Ty p
      len.toNat [.constantIndex idxSv.bits.toNat (idxSv.bits.toNat + 1) false] =
        .ok (u8Ty, aid, offOut))
    (hOff : Nat.blt offOut (Nat.pow 2 64) = true)
    (hWr : writeMemPtrV2 (entryMemoryWithCaller q.callerMem) u8Ty
      ⟨some aid, UInt64.ofNat offOut, .isize⟩
      (.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩) = .ok mem1)
    (hAddr1 : sliceElemAddrV2 mem1 u8Ty p len.toNat
      [.constantIndex idxSv.bits.toNat (idxSv.bits.toNat + 1) false] =
        .ok (u8Ty, aid, offOut)) :
    let out : TerminalOut :=
      .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 7⟩,
        extractCallerMemory q.callerMem mem1⟩
    WellFormedV2 (entryProgForBody sliceDynElemProg 0) q ∧
      BehaviorV2 (entryProgForBody sliceDynElemProg 0) q out ∧
      SatisfiesPostV2 (entryProgForBody sliceDynElemProg 0) q (fun o => o = out) := by
  have hMatch : checkArgsMatchV2 [.slicePtr p len, .scalar idxSv]
      [.ref .mut (.slice u8Ty), .int .isize false] = true := by
    have h := hValid.2.1; rw [hArgs] at h; exact h
  have hChkIdx : checkValV2 (.scalar idxSv) (.int .isize false) = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hMatch).2).1
  let ⟨idxSv', hEqI, hWI, hSI, _⟩ := checkValV2_int_inv hChkIdx
  cases hEqI
  have hArgLen : ∀ k, k < sliceDynElemBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.slicePtr p len, rfl⟩
    | succ k1 =>
      cases k1 with
      | zero => rw [hArgs]; exact ⟨.scalar idxSv, rfl⟩
      | succ k2 =>
        exact False.elim (Nat.not_lt_zero k2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
  let v7 : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 7⟩
  let ptrV : PtrVal := ⟨some aid, UInt64.ofNat offOut, .isize⟩
  let ptr0 := SymValV2.sliceDynElemPtr .entry u8Ty (.arg 0) (.arg 1)
  let mem1S := SymMemV2.store .entry ptr0 u8Ty (.conc v7)
  let ptr1 := SymValV2.sliceDynElemPtr mem1S u8Ty (.arg 0) (.arg 1)
  have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
      some (.slicePtr p len) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEv1 : (SymValV2.arg 1).evalInMem q.args q.callerMem =
      some (.scalar idxSv) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEvPtr0 : ptr0.evalInMem q.args q.callerMem = some (.ptr ptrV) := by
    rw [SymValV2.evalInMem_sliceDynElemPtr]
    change (match (SymMemV2.entry).eval q.args q.callerMem with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalInMem q.args q.callerMem with
        | none => none
        | some sv =>
          match (SymValV2.arg 1).evalInMem q.args q.callerMem with
          | none => none
          | some iv => valSliceDynElemPtr? ms u8Ty sv iv) = some (.ptr ptrV)
    rw [show (SymMemV2.entry).eval q.args q.callerMem =
      some (entryMemoryWithCaller q.callerMem) from rfl, hEv0, hEv1]
    dsimp only [valSliceDynElemPtr?]
    rw [hWI, hSI]
    rw [ite_bool_true (show (IntWidth.beq .isize .isize && !false) = true from rfl)]
    dsimp only [valSliceConstElemPtr?]
    rw [hAddr0]
    dsimp only
    rw [ite_bool_true hOff]
  have hMem1 : mem1S.eval q.args q.callerMem = some mem1 := by
    rw [SymMemV2.eval_store]
    change (match (SymMemV2.entry).eval q.args q.callerMem with
      | none => none
      | some ms =>
        match ptr0.evalInMem q.args q.callerMem with
        | none => none
        | some pv =>
          match (SymValV2.conc v7).evalInMem q.args q.callerMem with
          | none => none
          | some v => valStoreMem? ms u8Ty pv v) = some mem1
    rw [show (SymMemV2.entry).eval q.args q.callerMem =
      some (entryMemoryWithCaller q.callerMem) from rfl, hEvPtr0,
      SymValV2.evalInMem_conc]
    dsimp only [valStoreMem?]
    rw [hWr]
  have hEvPtr1 : ptr1.evalInMem q.args q.callerMem = some (.ptr ptrV) := by
    rw [SymValV2.evalInMem_sliceDynElemPtr]
    change (match mem1S.eval q.args q.callerMem with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalInMem q.args q.callerMem with
        | none => none
        | some sv =>
          match (SymValV2.arg 1).evalInMem q.args q.callerMem with
          | none => none
          | some iv => valSliceDynElemPtr? ms u8Ty sv iv) = some (.ptr ptrV)
    rw [hMem1, hEv0, hEv1]
    dsimp only [valSliceDynElemPtr?]
    rw [hWI, hSI]
    rw [ite_bool_true (show (IntWidth.beq .isize .isize && !false) = true from rfl)]
    dsimp only [valSliceConstElemPtr?]
    rw [hAddr1]
    dsimp only
    rw [ite_bool_true hOff]
  have hReadSame : readMemPtrV2 mem1 u8Ty ptrV = .ok v7 :=
    readMemPtrV2_writeMemPtrV2_int_same hWr
  have hEvLoad : (SymValV2.load mem1S ptr1 u8Ty).evalInMem q.args q.callerMem =
      some v7 := by
    rw [SymValV2.evalInMem_load, hMem1, hEvPtr1]
    dsimp only [valLoadMem?]
    rw [hReadSame]
  exact symExecV2_exact_of_tree
    (p := sliceDynElemProg) (defId := 0) (body := sliceDynElemBody) (q := q)
    (out := .returned ⟨v7, extractCallerMemory q.callerMem mem1⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_slice_elem_trees.1
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨entryMemoryWithCaller q.callerMem, p, len, idxSv, aid, offOut,
        rfl, hEv0, hEv1, hWI, hSI, hAddr0, hOff⟩,
      ⟨entryMemoryWithCaller q.callerMem, ptrV, v7, mem1,
        rfl, hEvPtr0, rfl, rfl, hWr⟩,
      ⟨mem1, p, len, idxSv, aid, offOut,
        hMem1, hEv0, hEv1, hWI, hSI, hAddr1, hOff⟩,
      ⟨mem1, ptrV, v7, hMem1, hEvPtr1, hReadSame⟩,
      ⟨v7, hEvLoad, rfl⟩, trivial⟩,
      mem1, v7, hMem1, hEvLoad, rfl, rfl, rfl⟩

/-- End-to-end Stage-B verification of `sliceConstIdxBody`
(`[.deref, .constantIndex]` store followed by read-after-write load). -/
theorem canary_slice_const_idx_verified (q : Query)
    (hValid : ValidEntryArgsV2 sliceConstIdxBody q)
    (p : PtrVal) (len : UInt64) (aid : AllocId) (offOut : Nat)
    (mem1 : MemoryState)
    (hArgs : q.args = [.slicePtr p len])
    (hAddr0 : sliceElemAddrV2 (entryMemoryWithCaller q.callerMem) u8Ty p
      len.toNat [.constantIndex 0 2 false] = .ok (u8Ty, aid, offOut))
    (hOff : Nat.blt offOut (Nat.pow 2 64) = true)
    (hWr : writeMemPtrV2 (entryMemoryWithCaller q.callerMem) u8Ty
      ⟨some aid, UInt64.ofNat offOut, .isize⟩
      (.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩) = .ok mem1)
    (hAddr1 : sliceElemAddrV2 mem1 u8Ty p len.toNat
      [.constantIndex 0 2 false] = .ok (u8Ty, aid, offOut)) :
    let out : TerminalOut :=
      .returned ⟨.scalar ⟨.i8, false, BitVec.ofNat 128 9⟩,
        extractCallerMemory q.callerMem mem1⟩
    WellFormedV2 (entryProgForBody sliceConstIdxProg 0) q ∧
      BehaviorV2 (entryProgForBody sliceConstIdxProg 0) q out ∧
      SatisfiesPostV2 (entryProgForBody sliceConstIdxProg 0) q (fun o => o = out) := by
  have hArgLen : ∀ k, k < sliceConstIdxBody.argumentCount →
      ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
    intro k hk
    cases k with
    | zero => rw [hArgs]; exact ⟨.slicePtr p len, rfl⟩
    | succ k1 => exact False.elim (Nat.not_lt_zero k1 (Nat.lt_of_succ_lt_succ hk))
  let v9 : Val := .scalar ⟨.i8, false, BitVec.ofNat 128 9⟩
  let ptrV : PtrVal := ⟨some aid, UInt64.ofNat offOut, .isize⟩
  let ptr0 := SymValV2.sliceConstElemPtr .entry u8Ty (.arg 0) 0 2 false
  let mem1S := SymMemV2.store .entry ptr0 u8Ty (.conc v9)
  let ptr1 := SymValV2.sliceConstElemPtr mem1S u8Ty (.arg 0) 0 2 false
  have hEv0 : (SymValV2.arg 0).evalInMem q.args q.callerMem =
      some (.slicePtr p len) := by
    rw [SymValV2.evalInMem_arg, hArgs]; rfl
  have hEvPtr0 : ptr0.evalInMem q.args q.callerMem = some (.ptr ptrV) := by
    rw [SymValV2.evalInMem_sliceConstElemPtr]
    change (match (SymMemV2.entry).eval q.args q.callerMem with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalInMem q.args q.callerMem with
        | none => none
        | some sv => valSliceConstElemPtr? ms u8Ty sv 0 2 false) = some (.ptr ptrV)
    rw [show (SymMemV2.entry).eval q.args q.callerMem =
      some (entryMemoryWithCaller q.callerMem) from rfl, hEv0]
    dsimp only [valSliceConstElemPtr?]
    rw [hAddr0]; dsimp only; rw [ite_bool_true hOff]
  have hMem1 : mem1S.eval q.args q.callerMem = some mem1 := by
    rw [SymMemV2.eval_store]
    change (match (SymMemV2.entry).eval q.args q.callerMem with
      | none => none
      | some ms =>
        match ptr0.evalInMem q.args q.callerMem with
        | none => none
        | some pv =>
          match (SymValV2.conc v9).evalInMem q.args q.callerMem with
          | none => none
          | some v => valStoreMem? ms u8Ty pv v) = some mem1
    rw [show (SymMemV2.entry).eval q.args q.callerMem =
      some (entryMemoryWithCaller q.callerMem) from rfl, hEvPtr0,
      SymValV2.evalInMem_conc]
    dsimp only [valStoreMem?]
    rw [hWr]
  have hEvPtr1 : ptr1.evalInMem q.args q.callerMem = some (.ptr ptrV) := by
    rw [SymValV2.evalInMem_sliceConstElemPtr]
    change (match mem1S.eval q.args q.callerMem with
      | none => none
      | some ms =>
        match (SymValV2.arg 0).evalInMem q.args q.callerMem with
        | none => none
        | some sv => valSliceConstElemPtr? ms u8Ty sv 0 2 false) = some (.ptr ptrV)
    rw [hMem1, hEv0]
    dsimp only [valSliceConstElemPtr?]
    rw [hAddr1]; dsimp only; rw [ite_bool_true hOff]
  have hReadSame : readMemPtrV2 mem1 u8Ty ptrV = .ok v9 :=
    readMemPtrV2_writeMemPtrV2_int_same hWr
  have hEvLoad : (SymValV2.load mem1S ptr1 u8Ty).evalInMem q.args q.callerMem =
      some v9 := by
    rw [SymValV2.evalInMem_load, hMem1, hEvPtr1]
    dsimp only [valLoadMem?]
    rw [hReadSame]
  exact symExecV2_exact_of_tree
    (p := sliceConstIdxProg) (defId := 0) (body := sliceConstIdxBody) (q := q)
    (out := .returned ⟨v9, extractCallerMemory q.callerMem mem1⟩)
    (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
    rfl (by decide) hValid rfl hArgLen canary_slice_elem_trees.2
    (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
    ⟨⟨⟨entryMemoryWithCaller q.callerMem, p, len, aid, offOut,
        rfl, hEv0, hAddr0, hOff⟩,
      ⟨entryMemoryWithCaller q.callerMem, ptrV, v9, mem1,
        rfl, hEvPtr0, rfl, rfl, hWr⟩,
      ⟨mem1, p, len, aid, offOut, hMem1, hEv0, hAddr1, hOff⟩,
      ⟨mem1, ptrV, v9, hMem1, hEvPtr1, hReadSame⟩,
      ⟨v9, hEvLoad, rfl⟩, trivial⟩,
      mem1, v9, hMem1, hEvLoad, rfl, rfl, rfl⟩

@[expose] def fakeAddrBody : Body :=
  mkCanaryBody "canary::fake_addr_of"
    [.unit, .rawPtr .mut u8Ty, .rawPtr .shared u8Ty] 1
    [ { statements :=
          [ .storageLive 2
          , .assign ⟨2, []⟩ (.fakeAddressOf ⟨1, [.deref]⟩)
          , .assign ⟨0, []⟩ (.unaryOp .ptrMetadata (.copy ⟨2, []⟩))
          , .storageDead 2 ]
        terminator := .return_ } ]

@[expose] def fakeAddrProg : Program := mkCanaryProg fakeAddrBody

private theorem canary_fake_addr_tree :
    symExecTreeV2 fakeAddrBody SymCutConfigV2.empty 8
        (initSymFrameV2 0 fakeAddrBody) [] =
      .ok (.ret .unit (.conc .unit)
        [ .checkVal (.arg 0) (.rawPtr .shared u8Ty)
        , .checkVal (.arg 0) (.rawPtr .shared u8Ty)
        , .checkVal (.conc .unit) .unit ] .entry) := rfl

/-- End-to-end Stage-B verification of a non-dereferencing raw-pointer body
(`fakeAddrBody`) via `symExecV2_exact_of_tree_forArgs`, holding unconditionally
even when the raw-pointer argument carries dangling provenance absent from
`q.callerMem.allocations` (`entryMemoryForArgsV2 ≠ entryMemoryWithCaller`). -/
theorem canary_fake_addr_verified (q : Query)
    (hValid : ValidEntryArgsV2 fakeAddrBody q) :
    ∃ p : PtrVal,
      q.args = [.ptr p] ∧
      WellFormedV2 (entryProgForBody fakeAddrProg 0) q ∧
      BehaviorV2 (entryProgForBody fakeAddrProg 0) q
        (.returned ⟨.unit, q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody fakeAddrProg 0) q
        (fun o => o = .returned ⟨.unit, q.callerMem⟩) := by
  cases hArgs : q.args with
  | nil => have h := hValid.2.1; rw [hArgs] at h; cases h
  | cons a rest =>
    cases rest with
    | cons _ _ =>
      have h := hValid.2.1; rw [hArgs] at h
      have hR := ((Bool.and_eq_true _ _).mp h).2
      cases hR
    | nil =>
      have hMatch : checkArgsMatchV2 [a] [.rawPtr .mut u8Ty] = true := by
        have h := hValid.2.1; rw [hArgs] at h; exact h
      have hCa : checkValV2 a (.rawPtr .mut u8Ty) = true :=
        ((Bool.and_eq_true _ _).mp hMatch).1
      cases a with
      | ptr p =>
        let base := entryMemoryForArgsV2 q.callerMem [.rawPtr .mut u8Ty] q.args
        have hArgLen : ∀ k, k < fakeAddrBody.argumentCount →
            ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
          intro k hk
          cases k with
          | zero => rw [hArgs]; exact ⟨.ptr p, rfl⟩
          | succ k1 =>
            exact False.elim (Nat.not_lt_zero k1 (Nat.lt_of_succ_lt_succ hk))
        have hEv0 : (SymValV2.arg 0).evalFrom q.args base = some (.ptr p) := by
          rw [SymValV2.evalFrom_arg, hArgs]; rfl
        refine ⟨p, rfl, ?_⟩
        exact symExecV2_exact_of_tree_forArgs
          (p := fakeAddrProg) (defId := 0) (body := fakeAddrBody) (q := q)
          (out := .returned ⟨.unit, q.callerMem⟩)
          (onCutBlock := fun _ _ _ => False)
          (onCutCall := fun _ _ _ _ _ _ => False)
          rfl (by decide) hValid hArgLen canary_fake_addr_tree
          (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
          (SymTreeHoldsV2From.ret_entry
            ⟨⟨.ptr p, hEv0, hCa⟩, ⟨.ptr p, hEv0, hCa⟩, ⟨.unit, rfl, rfl⟩,
              trivial⟩
            (extractCallerMemory_entryForArgs q.callerMem
              [.rawPtr .mut u8Ty] q.args hValid.1)
            rfl rfl rfl rfl)
      | boxPtr _ optLen => cases optLen <;> cases hCa
      | optionVal optV => cases optV <;> cases hCa
      | bool _ | scalar _ | slicePtr _ _ | vec _ _ _
      | rangeTo _ | rangeFrom _ | range _ _ | char _
      | ordering _ | unit | enumVal _ _ | tuple _ | array _
      | adtVal _ _ | bytes _ => cases hCa

@[expose] def promotedIndirectBody : Body :=
  mkCanaryBody "canary::neg_promoted_indirect"
    [.rawPtr .shared u8Ty, u8Ty] 1
    [ { statements := [.assign ⟨0, []⟩ (.addressOf .shared ⟨1, []⟩)]
        terminator := .return_ } ]

/-- Negative control: taking the address of a local without `.deref` (promoted
`.indirect` slot) fails closed. -/
theorem canary_neg_promoted_indirect :
    symExecTreeV2 promotedIndirectBody SymCutConfigV2.empty 4
        (initSymFrameV2 0 promotedIndirectBody) [] =
      .error (.unsupportedStmt (.assign ⟨0, []⟩ (.addressOf .shared ⟨1, []⟩))) :=
  rfl

@[expose] def arr4U8Ty : MirTy := .array u8Ty 4
@[expose] def ptrMutArr4Ty : MirTy := .rawPtr .mut arr4U8Ty

@[expose] def aliasCopyBody : Body :=
  mkCanaryBody "canary::neg_aliasing_deref" [u8Ty, ptrMutArr4Ty] 1
    [ { statements :=
          [ .assign ⟨1, [.deref]⟩ (.use (.copy ⟨1, [.deref]⟩))
          , .assign ⟨0, []⟩ (.use (.constant ⟨u8Ty, .scalar (BitVec.ofNat 128 0)⟩)) ]
        terminator := .return_ } ]

/-- Pin that executing `*p = *p` (`memoryCopy` on `[u8; 4]`) emits the exact
`.nonOverlapping .entry (.arg 0) arr4U8Ty (.arg 0) arr4U8Ty` side obligation. -/
private theorem canary_alias_copy_tree_emits_nonoverlapping :
    let loadSv := SymValV2.load .entry (.arg 0) arr4U8Ty
    let z0 := SymValV2.conc (.scalar ⟨.i8, false, BitVec.ofNat 128 0⟩)
    symExecTreeV2 aliasCopyBody SymCutConfigV2.empty 6
        (initSymFrameV2 0 aliasCopyBody) [] =
      .ok (.ret u8Ty z0
        [ .nonOverlapping .entry (.arg 0) arr4U8Ty (.arg 0) arr4U8Ty
        , .readable .entry (.arg 0) arr4U8Ty
        , .writable .entry (.arg 0) arr4U8Ty loadSv
        , .checkVal z0 u8Ty ] (.store .entry (.arg 0) arr4U8Ty loadSv)) := rfl

/-- Negative control: the `.nonOverlapping` obligation emitted by
`canary_alias_copy_tree_emits_nonoverlapping` is unprovable for every
provenance pointer `p`. -/
theorem canary_neg_aliasing_obligation_false (q : Query) (p : PtrVal)
    (aid : AllocId) (hArgs : q.args = [.ptr p]) (hAid : p.allocId = some aid) :
    ¬ symObligationHoldsV2 q.args q.callerMem
        (.nonOverlapping .entry (.arg 0) arr4U8Ty (.arg 0) arr4U8Ty) := by
  intro hNon
  let ⟨_, _, _, pDst, pSrc, aidDst, aidSrc, _, hLD, hLS, hEvD, hEvS, hAD, hAS, hOv⟩ :=
    hNon
  rw [show layoutOfTyV2 arr4U8Ty = some ⟨4, 0⟩ from rfl] at hLD hLS
  cases hLD; cases hLS
  rw [SymValV2.evalFrom_arg, hArgs] at hEvD hEvS
  cases hEvD; cases hEvS
  rw [hAid] at hAD hAS
  cases hAD; cases hAS
  unfold copySpansOverlapV2 at hOv
  dsimp only at hOv
  rw [Nat.beq_refl, Bool.true_and] at hOv
  have hPlus : Nat.blt p.offsetBytes.toNat (p.offsetBytes.toNat + 4) = true :=
    Nat.ble_eq.mpr (Nat.lt_add_of_pos_right (by decide))
  rw [show (Nat.blt 0 4 && Nat.blt 0 4) = true from rfl, Bool.true_and,
    hPlus, Bool.true_and] at hOv
  cases hOv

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

/-! ## Canary 16: Memory-Copy Aggregate Struct `(u8, u32)` Construction -/

@[expose] def structTy : MirTy :=
  .struct_ { id := 1, size := 8, alignLog2 := 2, fieldOffsets := [4, 0] }
    [.int .i8 false, .int .i32 false]

@[expose] def structBody : Body :=
  mkCanaryBody "canary::mk_struct"
    [structTy, .int .i8 false, .int .i32 false] 2
    [ { statements :=
          [ .assign ⟨0, []⟩ (.aggregateStruct structTy [.copy ⟨1, []⟩, .copy ⟨2, []⟩]) ]
        terminator := .return_ } ]

@[expose] def structProg : Program := mkCanaryProg structBody

theorem canary_struct_tree :
    symExecTreeV2 structBody SymCutConfigV2.empty 6 (initSymFrameV2 0 structBody) [] =
      .ok (.ret structTy (.structVal structTy [.arg 0, .arg 1])
        [ .checkVal (.arg 0) (.int .i8 false)
        , .checkVal (.arg 1) (.int .i32 false)
        , .checkVal (.structVal structTy [.arg 0, .arg 1]) structTy ] .entry) := rfl

theorem canary_struct_verified (q : Query) (hValid : ValidEntryArgsV2 structBody q) :
    ∃ a b : Val, q.args = [a, b] ∧
      WellFormedV2 (entryProgForBody structProg 0) q ∧
      BehaviorV2 (entryProgForBody structProg 0) q
        (.returned ⟨.tuple [a, b], q.callerMem⟩) ∧
      SatisfiesPostV2 (entryProgForBody structProg 0) q
        (fun o => o = .returned ⟨.tuple [a, b], q.callerMem⟩) := by
  have hMatch : checkArgsMatchV2 q.args [.int .i8 false, .int .i32 false] = true :=
    hValid.2.1
  cases hArgs : q.args with
  | nil => rw [hArgs] at hMatch; cases hMatch
  | cons a rest =>
    rw [hArgs] at hMatch
    have hCa : checkValV2 a (.int .i8 false) = true :=
      ((Bool.and_eq_true _ _).mp hMatch).1
    have hMatchRest : checkArgsMatchV2 rest [.int .i32 false] = true :=
      ((Bool.and_eq_true _ _).mp hMatch).2
    let ⟨b, hRestEq, hCb⟩ := checkArgsMatchV2_singleton_inv hMatchRest
    rw [hRestEq] at hArgs
    have hCt : checkValV2 (.tuple [a, b]) structTy = true := by
      dsimp only [structTy, checkValV2, checkValV2List]
      rw [hCa, hCb]; rfl
    have hArgLen : ∀ k, k < structBody.argumentCount →
        ∃ w, Trusted.MirSemantics.getElem? q.args k = some w := by
      intro k hk
      cases k with
      | zero => rw [hArgs]; exact ⟨a, rfl⟩
      | succ k1 =>
        cases k1 with
        | zero => rw [hArgs]; exact ⟨b, rfl⟩
        | succ k2 =>
          exact False.elim (Nat.not_lt_zero k2
            (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hk)))
    have hEvA : (SymValV2.arg 0).evalInMem q.args q.callerMem = some a := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    have hEvB : (SymValV2.arg 1).evalInMem q.args q.callerMem = some b := by
      rw [SymValV2.evalInMem_arg, hArgs]; rfl
    have hEvT : (SymValV2.structVal structTy [.arg 0, .arg 1]).evalInMem q.args
        q.callerMem = some (.tuple [a, b]) := by
      rw [SymValV2.evalInMem_structVal]
      dsimp only [evalSymValsV2InMem, evalSymValsV2From, List.foldr]
      rw [SymValV2.evalFrom_arg, SymValV2.evalFrom_arg, hArgs]; rfl
    have hRefT : refsValidInMem (entryMemoryWithCaller q.callerMem) structTy
        (.tuple [a, b]) = true := by
      cases a <;> cases b <;> rfl
    have hDisjT : spansPairwiseDisjoint
        (valueAccessSpans (entryMemoryWithCaller q.callerMem) structTy
          (.tuple [a, b])) = true := by
      cases a <;> cases b <;> rfl
    have hRes := symExecV2_exact_of_tree
      (p := structProg) (defId := 0) (body := structBody) (q := q)
      (out := .returned ⟨.tuple [a, b], q.callerMem⟩)
      (onCutBlock := fun _ _ _ => False) (onCutCall := fun _ _ _ _ _ _ => False)
      rfl (by decide) hValid rfl hArgLen canary_struct_tree
      (fun _ _ _ h => False.elim h) (fun _ _ _ _ _ _ h => False.elim h)
      (SymTreeHoldsV2.ret_entry
        ⟨⟨a, hEvA, hCa⟩, ⟨b, hEvB, hCb⟩, ⟨.tuple [a, b], hEvT, hCt⟩, trivial⟩
        hValid.1 hEvT hRefT hDisjT rfl)
    exact ⟨a, b, by rw [hRestEq], hRes⟩

/-! ## Canary 17: Pure `intToBeBytes` / `intFromBeBytes` Round-Trip -/

@[expose] def u16BytesTy : MirTy := .array (.int .i8 false) 2

@[expose] def beBytesBody : Body :=
  mkCanaryBody "canary::be_roundtrip"
    [.int .i16 false, .int .i16 false, u16BytesTy] 1
    [ { statements := []
        terminator := .coreCall (.intToBeBytes .i16 false) [.copy ⟨1, []⟩]
          ⟨2, []⟩ (some 1) .continue_ }
    , { statements := []
        terminator := .coreCall (.intFromBeBytes .i16 false) [.copy ⟨2, []⟩]
          ⟨0, []⟩ (some 2) .continue_ }
    , { statements := []
        terminator := .return_ } ]

theorem canary_be_bytes_tree :
    symExecTreeV2 beBytesBody SymCutConfigV2.empty 8 (initSymFrameV2 0 beBytesBody) [] =
      .ok (.ret (.int .i16 false)
        (.intFromBytes .big .i16 false (.intToBytes .big .i16 false (.arg 0)))
        [ .checkVal (.intToBytes .big .i16 false (.arg 0)) u16BytesTy
        , .checkVal (.intFromBytes .big .i16 false (.intToBytes .big .i16 false (.arg 0)))
            (.int .i16 false) ] .entry) := rfl

end Anneal.MirSymExec.V2.Canaries

end
