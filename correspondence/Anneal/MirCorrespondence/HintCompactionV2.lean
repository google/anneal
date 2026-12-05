-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Init.Control.Except
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics
import Trusted.Correspondence.HintCompaction
import Anneal.MirCorrespondence.HintCompaction

namespace Anneal.MirCorrespondence.HintCompactionV2

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Anneal.MirCorrespondence.HintCompaction

/-!
# Profile v2 Hint-Marker Compaction Soundness Proof
(`Anneal.MirCorrespondence.HintCompactionV2`)

Kernel-checked Lean 4 proof of Clauses 3v2, 4v2, and the Profile v2 Clause-5
non-vacuity canary of `Trusted.Correspondence.HintMarkerCompactionClaim`:
1. Preservation of every Profile v2 static admission predicate
   (`BodyStaticAdmittedV2`, `bodyCallAdmittedV2`, `discriminantTypesValidV2`,
   `isFakePtrMetadataLocalV2`, `bodyFakeAddressOfValidV2`,
   `bodyMixesRefsAndRawPtrsV2`, `bodyHasNestedRefSignatureV2`,
   `isSupportedV2LocalTy`, `recTyWfV2`, `programRecTysAdmittedV2`).
2. `initStateV2` simulation (`StateSimV2`).
3. Full Profile v2 operational lockstep for `readPlaceV2`,
   `evalOperandToSlotV2`, `evalRvalueV2`, `resolvePlaceDestV2`,
   `writePlaceDestV2`, `checkAssignCopyHazardV2`, `evalStatementV2`,
   `dropProjectedV2`, `evalTerminatorV2`, `evalCallV2`, `evalCallViaV2`
   (`.refPartialEq`, `.boxClone`, and `.partialOrd`), `storeBoxCloneResultV2`,
   `evalReturnToCallerV2`, and `evalStepV2`.
4. Finite stutter skipping, trace equivalence (`WellFormedV2`, `BehaviorV2`,
   `DivergesV2`, `ReachesResultV2`), iterated compaction (Clause 4v2), and
   the Profile v2 non-vacuity canary (`hintMarkerV2CanaryBody` /
   `hintMarkerV2CanaryProg`).
-/

/-! ## Section 1: Elementary Helper Lemmas & Profile v2 Static Predicates -/

theorem nat_beq_remap {k a b : LocalId} (ha : a ≠ k) (hb : b ≠ k) :
    Nat.beq (remapLocalId k a) (remapLocalId k b) = Nat.beq a b := by
  cases h : Nat.beq a b with
  | true =>
    have heq : a = b := (nat_beq_true_iff a b).mp h
    rw [heq, Nat.beq_refl]
  | false =>
    have hne : a ≠ b := (nat_beq_false_iff a b).mp h
    apply (nat_beq_false_iff _ _).mpr
    intro heq
    exact hne (remapLocalId_inj ha hb heq)

theorem nat_blt_argCount_remap {argCount k lid : LocalId}
    (harg : argCount < k) (hne : lid ≠ k) :
    Nat.blt argCount (remapLocalId k lid) = Nat.blt argCount lid := by
  cases Nat.lt_or_ge lid k with
  | inl hlt =>
    rw [remapLocalId_of_lt hlt]
  | inr hge =>
    have hgt : k < lid := Nat.lt_of_le_of_ne hge (fun h => hne h.symm)
    rw [remapLocalId_of_gt hgt]
    have h1 : argCount < lid := Nat.lt_trans harg hgt
    have h2 : argCount < lid - 1 := by
      have hk1 : k ≤ lid - 1 := Nat.le_sub_of_add_le (Nat.succ_le_of_lt hgt)
      exact Nat.lt_of_lt_of_le harg hk1
    rw [(nat_blt_true_iff _ _).mpr h2, (nat_blt_true_iff _ _).mpr h1]

theorem list_all_append {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), (xs ++ ys).all p = (xs.all p && ys.all p)
  | [], ys => by
    dsimp [List.all]
    cases ys.all p <;> rfl
  | x :: xs, ys => by
    dsimp [List.all]
    cases p x with
    | false => rfl
    | true => exact list_all_append p xs ys

theorem list_any_append {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), (xs ++ ys).any p = (xs.any p || ys.any p)
  | [], ys => by
    dsimp [List.any]
    cases ys.any p <;> rfl
  | x :: xs, ys => by
    dsimp [List.any]
    cases p x with
    | true => rfl
    | false => exact list_any_append p xs ys

private theorem list_any_map_eq_getElem? {α β : Type} {xs : List α} {f : α → β}
    {p : α → Bool} {q : β → Bool}
    (h : ∀ i x, MirSemantics.getElem? xs i = some x → q (f x) = p x) :
    (xs.map f).any q = xs.any p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    dsimp [List.map, List.any]
    rw [h 0 a rfl, ih (fun i x hg => h (i + 1) x hg)]

theorem list_any_iff {α : Type} (xs : List α) (p : α → Bool) :
    xs.any p = true ↔ ∃ i x, MirSemantics.getElem? xs i = some x ∧ p x = true := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨i, x, h, _⟩
      cases i <;> cases h
  | cons a rest ih =>
    dsimp [List.any]
    cases hpa : p a with
    | true =>
      exact ⟨fun _ => ⟨0, a, rfl, hpa⟩, fun _ => rfl⟩
    | false =>
      constructor
      · intro h
        let ⟨i, x, hget, hpx⟩ := ih.mp h
        exact ⟨i + 1, x, hget, hpx⟩
      · intro ⟨i, x, hget, hpx⟩
        cases i with
        | zero =>
          dsimp [MirSemantics.getElem?] at hget
          injection hget with hax
          rw [← hax, hpa] at hpx
          cases hpx
        | succ j =>
          exact ih.mpr ⟨j, x, hget, hpx⟩

theorem list_any_eq_of_getElem? {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ i x, MirSemantics.getElem? xs i = some x → p x = q x) :
    xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    dsimp [List.any]
    rw [h 0 a rfl]
    cases q a with
    | true => rfl
    | false =>
      exact ih (fun i x hget => h (i + 1) x hget)

private theorem if_bool_false_eq {α : Type} {b : Bool} {t e : α} (h : b = false) :
    (if b = true then t else e) = e := by
  cases b with
  | false => rfl
  | true => cases h

private theorem isUnitMarkerTriple_cases {k : LocalId} {s0 s1 s2 : StatementKind}
    (h : isUnitMarkerTriple k s0 s1 s2 = true) :
    (s0 = .storageLive k ∧ s1 = .assign ⟨k, []⟩ (.aggregateTuple []) ∧ s2 = .storageDead k) ∨
    (s0 = .storageLive k ∧ s1 = .assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)) ∧ s2 = .storageDead k) := by
  dsimp [isUnitMarkerTriple] at h
  cases ht : isUnitTupleMarkerTriple k s0 s1 s2 with
  | true => exact Or.inl (isUnitTupleMarkerTriple_eq ht)
  | false =>
    rw [ht] at h
    exact Or.inr (isUnitConstMarkerTriple_spec h)

private theorem stmts_all_elide_remap {k : LocalId}
    (p1 p2 : StatementKind → Bool)
    (htriple : ∀ s0 s1 s2, isUnitMarkerTriple k s0 s1 s2 = true →
      p1 s0 = true ∧ p1 s1 = true ∧ p1 s2 = true)
    (hstep : ∀ s, stmtMentionsLocal k s = false → p2 (remapStmt k s) = p1 s) :
    ∀ (stmts : List StatementKind),
      (elideUnitMarkerTriples k stmts).all (fun s => !stmtMentionsLocal k s) = true →
      ((elideUnitMarkerTriples k stmts).map (remapStmt k)).all p2 = stmts.all p1 := by
  intro stmts
  cases stmts with
  | nil => intro _; rfl
  | cons s0 rest0 =>
    cases rest0 with
    | nil =>
      intro hall
      dsimp [elideUnitMarkerTriples, List.all, List.map] at hall; dsimp [elideUnitMarkerTriples, List.all, List.map]
      cases hm : stmtMentionsLocal k s0 with
      | true => rw [hm] at hall; cases hall
      | false => rw [hstep s0 hm]
    | cons s1 rest1 =>
      cases rest1 with
      | nil =>
        intro hall
        dsimp [elideUnitMarkerTriples, List.all, List.map] at hall; dsimp [elideUnitMarkerTriples, List.all, List.map]
        cases hm0 : stmtMentionsLocal k s0 with
        | true => rw [hm0] at hall; cases hall
        | false =>
          rw [hm0] at hall
          cases hm1 : stmtMentionsLocal k s1 with
          | true => rw [hm1] at hall; cases hall
          | false =>
            rw [hstep s0 hm0, hstep s1 hm1]
      | cons s2 rest =>
        intro hall
        cases htr : isUnitMarkerTriple k s0 s1 s2 with
        | true =>
          dsimp [elideUnitMarkerTriples] at hall; dsimp [elideUnitMarkerTriples]
          rw [htr] at hall; rw [htr]
          let ⟨h0, h1, h2⟩ := htriple s0 s1 s2 htr
          have ih := stmts_all_elide_remap p1 p2 htriple hstep rest hall
          change ((elideUnitMarkerTriples k rest).map (remapStmt k)).all p2 =
            (p1 s0 && (p1 s1 && (p1 s2 && rest.all p1)))
          rw [h0, h1, h2]
          exact ih
        | false =>
          dsimp [elideUnitMarkerTriples] at hall; dsimp [elideUnitMarkerTriples]
          rw [htr] at hall; rw [htr]
          change ((!stmtMentionsLocal k s0) &&
            (elideUnitMarkerTriples k (s1 :: s2 :: rest)).all (fun s => !stmtMentionsLocal k s)) = true at hall
          change (p2 (remapStmt k s0) &&
            ((elideUnitMarkerTriples k (s1 :: s2 :: rest)).map (remapStmt k)).all p2) =
            (p1 s0 && (s1 :: s2 :: rest).all p1)
          cases hm0 : stmtMentionsLocal k s0 with
          | true => rw [hm0] at hall; cases hall
          | false =>
            rw [hm0] at hall
            have ih := stmts_all_elide_remap p1 p2 htriple hstep (s1 :: s2 :: rest) hall
            rw [hstep s0 hm0, ih]

theorem stmts_any_elide_remap {k : LocalId}
    (p1 p2 : StatementKind → Bool)
    (htriple : ∀ s0 s1 s2, isUnitMarkerTriple k s0 s1 s2 = true →
      p1 s0 = false ∧ p1 s1 = false ∧ p1 s2 = false)
    (hstep : ∀ s, stmtMentionsLocal k s = false → p2 (remapStmt k s) = p1 s) :
    ∀ (stmts : List StatementKind),
      (elideUnitMarkerTriples k stmts).all (fun s => !stmtMentionsLocal k s) = true →
      ((elideUnitMarkerTriples k stmts).map (remapStmt k)).any p2 = stmts.any p1 := by
  intro stmts
  cases stmts with
  | nil => intro _; rfl
  | cons s0 rest0 =>
    cases rest0 with
    | nil =>
      intro hall
      dsimp [elideUnitMarkerTriples, List.all, List.map, List.any] at hall; dsimp [elideUnitMarkerTriples, List.all, List.map, List.any]
      cases hm : stmtMentionsLocal k s0 with
      | true => rw [hm] at hall; cases hall
      | false => rw [hstep s0 hm]
    | cons s1 rest1 =>
      cases rest1 with
      | nil =>
        intro hall
        dsimp [elideUnitMarkerTriples, List.all, List.map, List.any] at hall; dsimp [elideUnitMarkerTriples, List.all, List.map, List.any]
        cases hm0 : stmtMentionsLocal k s0 with
        | true => rw [hm0] at hall; cases hall
        | false =>
          rw [hm0] at hall
          cases hm1 : stmtMentionsLocal k s1 with
          | true => rw [hm1] at hall; cases hall
          | false =>
            rw [hstep s0 hm0, hstep s1 hm1]
      | cons s2 rest =>
        intro hall
        cases htr : isUnitMarkerTriple k s0 s1 s2 with
        | true =>
          dsimp [elideUnitMarkerTriples] at hall; dsimp [elideUnitMarkerTriples]
          rw [htr] at hall; rw [htr]
          let ⟨h0, h1, h2⟩ := htriple s0 s1 s2 htr
          have ih := stmts_any_elide_remap p1 p2 htriple hstep rest hall
          change ((elideUnitMarkerTriples k rest).map (remapStmt k)).any p2 =
            (p1 s0 || (p1 s1 || (p1 s2 || rest.any p1)))
          rw [h0, h1, h2]
          exact ih
        | false =>
          dsimp [elideUnitMarkerTriples] at hall; dsimp [elideUnitMarkerTriples]
          rw [htr] at hall; rw [htr]
          change ((!stmtMentionsLocal k s0) &&
            (elideUnitMarkerTriples k (s1 :: s2 :: rest)).all (fun s => !stmtMentionsLocal k s)) = true at hall
          change (p2 (remapStmt k s0) ||
            ((elideUnitMarkerTriples k (s1 :: s2 :: rest)).map (remapStmt k)).any p2) =
            (p1 s0 || (s1 :: s2 :: rest).any p1)
          cases hm0 : stmtMentionsLocal k s0 with
          | true => rw [hm0] at hall; cases hall
          | false =>
            rw [hm0] at hall
            have ih := stmts_any_elide_remap p1 p2 htriple hstep (s1 :: s2 :: rest) hall
            rw [hstep s0 hm0, ih]

theorem projElemMentionsLocalV2_remap_iff {k lid : LocalId} (hne : lid ≠ k) :
    ∀ (e : ProjectionElem),
      projElemMentionsLocalV2 k e = false →
      projElemMentionsLocalV2 (remapLocalId k lid) (remapProjElem k e) =
        projElemMentionsLocalV2 lid e
  | .index i, hnm => by
    dsimp [projElemMentionsLocalV2, remapProjElem] at hnm; dsimp [projElemMentionsLocalV2, remapProjElem]
    have hi : i ≠ k := (nat_beq_false_iff i k).mp hnm
    exact nat_beq_remap hi hne
  | .deref, _ => rfl
  | .field _ _, _ => rfl
  | .constantIndex _ _ _, _ => rfl
  | .downcast _, _ => rfl
  | .unsupported, _ => rfl

theorem projListMentionsLocalV2_remap_iff {k lid : LocalId} (hne : lid ≠ k) :
    ∀ (ps : List ProjectionElem),
      ps.any (projElemMentionsLocalV2 k) = false →
      (ps.map (remapProjElem k)).any (projElemMentionsLocalV2 (remapLocalId k lid)) =
        ps.any (projElemMentionsLocalV2 lid)
  | [], _ => rfl
  | e :: rest, hnm => by
    dsimp [List.any, List.map] at hnm; dsimp [List.any, List.map]
    cases he : projElemMentionsLocalV2 k e with
    | true => rw [he] at hnm; cases hnm
    | false =>
      rw [he] at hnm
      rw [projElemMentionsLocalV2_remap_iff hne e he,
          projListMentionsLocalV2_remap_iff hne rest hnm]

theorem placeMentionsLocalV2_remap_iff {k lid : LocalId} (hne : lid ≠ k)
    (p : Place) (hnm : placeMentionsLocalV2 k p = false) :
    placeMentionsLocalV2 (remapLocalId k lid) (remapPlace k p) =
      placeMentionsLocalV2 lid p := by
  dsimp [placeMentionsLocalV2, remapPlace] at hnm; dsimp [placeMentionsLocalV2, remapPlace]
  cases hloc : Nat.beq p.localId k with
  | true => rw [hloc] at hnm; cases hnm
  | false =>
    rw [hloc] at hnm
    have hpne : p.localId ≠ k := (nat_beq_false_iff p.localId k).mp hloc
    rw [nat_beq_remap hpne hne, projListMentionsLocalV2_remap_iff hne p.projection hnm]

theorem operandMentionsLocalV2_remap_iff {k lid : LocalId} (hne : lid ≠ k) :
    ∀ (op : Operand),
      operandMentionsLocalV2 k op = false →
      operandMentionsLocalV2 (remapLocalId k lid) (remapOperand k op) =
        operandMentionsLocalV2 lid op
  | .copy p, hnm => placeMentionsLocalV2_remap_iff hne p hnm
  | .move p, hnm => placeMentionsLocalV2_remap_iff hne p hnm
  | .constant _, _ => rfl

theorem operandListMentionsLocalV2_remap_iff {k lid : LocalId} (hne : lid ≠ k) :
    ∀ (ops : List Operand),
      operandListMentionsLocalV2 k ops = false →
      operandListMentionsLocalV2 (remapLocalId k lid) (ops.map (remapOperand k)) =
        operandListMentionsLocalV2 lid ops
  | [], _ => rfl
  | op :: rest, hnm => by
    dsimp [operandListMentionsLocalV2, List.map] at hnm; dsimp [operandListMentionsLocalV2, List.map]
    cases ho : operandMentionsLocalV2 k op with
    | true => rw [ho] at hnm; cases hnm
    | false =>
      rw [ho] at hnm
      rw [operandMentionsLocalV2_remap_iff hne op ho,
          operandListMentionsLocalV2_remap_iff hne rest hnm]

theorem rvalueMentionsLocalV2_remap_iff {k lid : LocalId} (hne : lid ≠ k)
    (rv : Rvalue) (hnm : rvalueMentionsLocalV2 k rv = false) :
    rvalueMentionsLocalV2 (remapLocalId k lid) (remapRvalue k rv) =
      rvalueMentionsLocalV2 lid rv := by
  cases rv with
  | use op | useRetag op | unaryOp _ op | cast _ op _
  | repeat_ op _ _ | aggregateRangeTo _ op | aggregateRangeFrom _ op =>
    exact operandMentionsLocalV2_remap_iff hne op hnm
  | binaryOp _ lhs rhs | aggregateRange _ lhs rhs =>
    dsimp [rvalueMentionsLocalV2, remapRvalue] at hnm; dsimp [rvalueMentionsLocalV2, remapRvalue]
    cases hl : operandMentionsLocalV2 k lhs with
    | true => rw [hl] at hnm; cases hnm
    | false =>
      rw [hl] at hnm
      rw [operandMentionsLocalV2_remap_iff hne lhs hl,
          operandMentionsLocalV2_remap_iff hne rhs hnm]
  | discriminant p | ref _ p | addressOf _ p | fakeAddressOf p =>
    exact placeMentionsLocalV2_remap_iff hne p hnm
  | aggregateOption _ _ payload =>
    cases payload with
    | none => rfl
    | some op => exact operandMentionsLocalV2_remap_iff hne op hnm
  | aggregateOrdering _ | unsupported => rfl
  | aggregateTuple ops | aggregateArray _ ops | aggregateStruct _ ops
  | aggregateAdtEnum _ _ ops =>
    exact operandListMentionsLocalV2_remap_iff hne ops hnm

theorem terminatorMentionsLocalV2_remap_iff {k lid : LocalId} (hne : lid ≠ k)
    (term : TerminatorKind) (hnm : terminatorMentionsLocalV2 k term = false) :
    terminatorMentionsLocalV2 (remapLocalId k lid) (remapTerminator k term) =
      terminatorMentionsLocalV2 lid term := by
  cases term with
  | goto _ | return_ | unreachable | unwindResume | unsupported => rfl
  | switchInt discr _ | assert discr _ _ _ _ =>
    exact operandMentionsLocalV2_remap_iff hne discr hnm
  | call _ args dst _ _ | coreCall _ args dst _ _
  | sysrootCall _ args dst _ _ | callNe _ args dst _ _
  | callVia _ _ args dst _ _ =>
    dsimp [terminatorMentionsLocalV2, remapTerminator] at hnm; dsimp [terminatorMentionsLocalV2, remapTerminator]
    cases ha : operandListMentionsLocalV2 k args with
    | true => rw [ha] at hnm; cases hnm
    | false =>
      rw [ha] at hnm
      rw [operandListMentionsLocalV2_remap_iff hne args ha,
          placeMentionsLocalV2_remap_iff hne dst hnm]
  | drop p _ _ =>
    exact placeMentionsLocalV2_remap_iff hne p hnm

theorem discriminantTypesValidV2_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    discriminantTypesValidV2 (compactBodyUnitLocal body k) =
      discriminantTypesValidV2 body := by
  let ⟨_, _, hblocks⟩ := isolation_parts hiso
  dsimp [discriminantTypesValidV2]
  rw [discriminantTypesValid_compact hiso hnt]
  have h2 :
      (compactBodyUnitLocal body k).basicBlocks.all (fun bb =>
        bb.statements.all (fun stmt =>
          match stmt with
          | .assign dst (.discriminant src) =>
            if dst.projection.isEmpty && src.projection.isEmpty then
              match MirSemantics.getElem? (compactBodyUnitLocal body k).locals src.localId with
              | some (.option _) =>
                match MirSemantics.getElem? (compactBodyUnitLocal body k).locals dst.localId with
                | some dstTy => MirTy.beq dstTy (.int .isize true)
                | none => true
              | _ => true
            else true
          | _ => true)) =
      body.basicBlocks.all (fun bb =>
        bb.statements.all (fun stmt =>
          match stmt with
          | .assign dst (.discriminant src) =>
            if dst.projection.isEmpty && src.projection.isEmpty then
              match MirSemantics.getElem? body.locals src.localId with
              | some (.option _) =>
                match MirSemantics.getElem? body.locals dst.localId with
                | some dstTy => MirTy.beq dstTy (.int .isize true)
                | none => true
              | _ => true
            else true
          | _ => true)) := by
    dsimp [compactBodyUnitLocal]
    apply list_all_map_eq
    intro bb hbb
    let ⟨hs, _⟩ := hblocks bb hbb
    apply stmts_all_elide_remap
    · intro s0 s1 s2 htr
      cases isUnitMarkerTriple_cases htr with
      | inl h =>
        let ⟨h0, h1, h2⟩ := h
        rw [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
      | inr h =>
        let ⟨h0, h1, h2⟩ := h
        rw [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
    · intro s hnm
      cases s with
      | storageLive _ | storageDead _ | nop | placeMention _ | unsupported => rfl
      | assign dst rv =>
        cases rv with
        | discriminant src =>
          dsimp [remapStmt, remapRvalue, remapPlace]
          dsimp [stmtMentionsLocal] at hnm
          cases hdn : placeMentionsLocalV2 k dst with
          | true => rw [hdn] at hnm; cases hnm
          | false =>
            rw [hdn] at hnm
            have hd_ne : dst.localId ≠ k := place_localId_ne hdn
            have hs_ne : src.localId ≠ k := place_localId_ne hnm
            have he_d : (dst.projection.map (remapProjElem k)).isEmpty = dst.projection.isEmpty := by
              cases dst.projection <;> rfl
            have he_s : (src.projection.map (remapProjElem k)).isEmpty = src.projection.isEmpty := by
              cases src.projection <;> rfl
            rw [he_d, he_s,
                getElem?_removeAt_remap body.locals k src.localId hs_ne,
                getElem?_removeAt_remap body.locals k dst.localId hd_ne]
        | use _ | binaryOp _ _ _ | unaryOp _ _ | cast _ _ _
        | useRetag _ | ref _ _ | addressOf _ _ | fakeAddressOf _
        | aggregateTuple _ | aggregateArray _ _ | repeat_ _ _ _
        | aggregateRangeTo _ _ | aggregateRangeFrom _ _ | aggregateRange _ _ _
        | aggregateOption _ _ _ | aggregateStruct _ _ | aggregateAdtEnum _ _ _
        | aggregateOrdering _ | unsupported => rfl
    · exact hs
  exact congrArg (discriminantTypesValid body && ·) h2

theorem fakeAddressOfTypesMatchV2_remap {locals : List MirTy} {k lid : LocalId}
    {src : Place} (hlid : lid ≠ k) (hsrc : placeMentionsLocalV2 k src = false) :
    fakeAddressOfTypesMatchV2 (removeAt k locals) (remapLocalId k lid) (remapPlace k src) =
      fakeAddressOfTypesMatchV2 locals lid src := by
  dsimp [fakeAddressOfTypesMatchV2, remapPlace]
  have hsne : src.localId ≠ k := place_localId_ne hsrc
  rw [nat_beq_remap hsne hlid]
  cases hpr : src.projection with
  | nil => rfl
  | cons e rest =>
    cases e with
    | deref =>
      cases rest with
      | nil =>
        dsimp [List.map, remapProjElem]
        rw [getElem?_removeAt_remap locals k src.localId hsne,
            getElem?_removeAt_remap locals k lid hlid]
      | cons _ _ => rfl
    | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported => rfl

theorem stmtAssignsFakeAddressOfToV2_remap {k lid : LocalId} (hlid : lid ≠ k)
    (s : StatementKind) (hnm : stmtMentionsLocal k s = false) :
    stmtAssignsFakeAddressOfToV2 (remapLocalId k lid) (remapStmt k s) =
      stmtAssignsFakeAddressOfToV2 lid s := by
  cases s with
  | storageLive _ | storageDead _ | nop | placeMention _ | unsupported => rfl
  | assign dst rv =>
    cases rv with
    | fakeAddressOf src =>
      dsimp [stmtAssignsFakeAddressOfToV2, remapStmt, remapRvalue, remapPlace]
      dsimp [stmtMentionsLocal] at hnm
      cases hdn : placeMentionsLocalV2 k dst with
      | true => rw [hdn] at hnm; cases hnm
      | false =>
        have hdne : dst.localId ≠ k := place_localId_ne hdn
        have hemp : (dst.projection.map (remapProjElem k)).isEmpty = dst.projection.isEmpty := by
          cases dst.projection <;> rfl
        rw [nat_beq_remap hdne hlid, hemp]
    | use _ | binaryOp _ _ _ | unaryOp _ _ | cast _ _ _ | discriminant _
    | useRetag _ | ref _ _ | addressOf _ _
    | aggregateTuple _ | aggregateArray _ _ | repeat_ _ _ _
    | aggregateRangeTo _ _ | aggregateRangeFrom _ _ | aggregateRange _ _ _
    | aggregateOption _ _ _ | aggregateStruct _ _ | aggregateAdtEnum _ _ _
    | aggregateOrdering _ | unsupported => rfl

theorem stmtRespectsFakePtrMetadataLocalV2_remap {locals : List MirTy}
    {k lid : LocalId} (hlid : lid ≠ k) (s : StatementKind)
    (hnm : stmtMentionsLocal k s = false) :
    stmtRespectsFakePtrMetadataLocalV2 (removeAt k locals) (remapLocalId k lid) (remapStmt k s) =
      stmtRespectsFakePtrMetadataLocalV2 locals lid s := by
  cases s with
  | storageLive _ | storageDead _ | nop | unsupported => rfl
  | placeMention p =>
    dsimp [stmtRespectsFakePtrMetadataLocalV2, remapStmt]
    rw [placeMentionsLocalV2_remap_iff hlid p hnm]
  | assign dst rv =>
    dsimp [stmtRespectsFakePtrMetadataLocalV2, remapStmt]
    dsimp [stmtMentionsLocal] at hnm
    cases hdn : placeMentionsLocalV2 k dst with
    | true => rw [hdn] at hnm; cases hnm
    | false =>
      rw [hdn] at hnm
      rw [placeMentionsLocalV2_remap_iff hlid dst hdn,
          rvalueMentionsLocalV2_remap_iff hlid rv hnm]
      cases placeMentionsLocalV2 lid dst with
      | true =>
        dsimp [remapPlace]
        have hemp : (dst.projection.map (remapProjElem k)).isEmpty = dst.projection.isEmpty := by
          cases dst.projection <;> rfl
        rw [hemp]
        cases rv with
        | fakeAddressOf src =>
          dsimp [remapRvalue]
          exact congrArg (dst.projection.isEmpty && ·)
            (fakeAddressOfTypesMatchV2_remap hlid hnm)
        | use _ | binaryOp _ _ _ | unaryOp _ _ | cast _ _ _ | discriminant _
        | useRetag _ | ref _ _ | addressOf _ _
        | aggregateTuple _ | aggregateArray _ _ | repeat_ _ _ _
        | aggregateRangeTo _ _ | aggregateRangeFrom _ _ | aggregateRange _ _ _
        | aggregateOption _ _ _ | aggregateStruct _ _ | aggregateAdtEnum _ _ _
        | aggregateOrdering _ | unsupported => rfl
      | false =>
        cases rvalueMentionsLocalV2 lid rv with
        | false => rfl
        | true =>
          cases rv with
          | unaryOp op opnd =>
            cases op with
            | ptrMetadata =>
              cases opnd with
              | copy p | move p =>
                dsimp [remapRvalue, remapOperand, remapPlace]
                have hpne : p.localId ≠ k := place_localId_ne hnm
                have hemp : (p.projection.map (remapProjElem k)).isEmpty = p.projection.isEmpty := by
                  cases p.projection <;> rfl
                rw [nat_beq_remap hpne hlid, hemp]
              | constant _ => rfl
            | neg | not => rfl
          | use _ | binaryOp _ _ _ | cast _ _ _ | discriminant _
          | useRetag _ | ref _ _ | addressOf _ _ | fakeAddressOf _
          | aggregateTuple _ | aggregateArray _ _ | repeat_ _ _ _
          | aggregateRangeTo _ _ | aggregateRangeFrom _ _ | aggregateRange _ _ _
          | aggregateOption _ _ _ | aggregateStruct _ _ | aggregateAdtEnum _ _ _
          | aggregateOrdering _ | unsupported => rfl

theorem isFakePtrMetadataLocalV2_compact_remap {body : Body} {k lid : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) (hlid : lid ≠ k) :
    isFakePtrMetadataLocalV2 (compactBodyUnitLocal body k) (remapLocalId k lid) =
      isFakePtrMetadataLocalV2 body lid := by
  let ⟨harg, _, hblocks⟩ := isolation_parts hiso
  dsimp [isFakePtrMetadataLocalV2, compactBodyUnitLocal]
  rw [nat_blt_argCount_remap harg hlid,
      getElem?_removeAt_remap body.locals k lid hlid]
  cases MirSemantics.getElem? body.locals lid with
  | none => rfl
  | some ty =>
    cases ty with
    | rawPtr m pt =>
      cases m with
      | «mut» => rfl
      | shared =>
        have hany :
            (body.basicBlocks.map (fun bb =>
              { bb with
                statements := (elideUnitMarkerTriples k bb.statements).map (remapStmt k)
                terminator := remapTerminator k bb.terminator })).any
              (fun bb => bb.statements.any (stmtAssignsFakeAddressOfToV2 (remapLocalId k lid))) =
            body.basicBlocks.any (fun bb => bb.statements.any (stmtAssignsFakeAddressOfToV2 lid)) := by
          apply list_any_map_eq
          intro bb hbb
          let ⟨hs, _⟩ := hblocks bb hbb
          apply stmts_any_elide_remap
          · intro s0 s1 s2 htr
            cases isUnitMarkerTriple_cases htr with
            | inl h =>
              let ⟨h0, h1, h2⟩ := h
              rw [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
            | inr h =>
              let ⟨h0, h1, h2⟩ := h
              rw [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
          · intro s hnm
            exact stmtAssignsFakeAddressOfToV2_remap hlid s hnm
          · exact hs
        have hall :
            (body.basicBlocks.map (fun bb =>
              { bb with
                statements := (elideUnitMarkerTriples k bb.statements).map (remapStmt k)
                terminator := remapTerminator k bb.terminator })).all
              (fun bb =>
                bb.statements.all (stmtRespectsFakePtrMetadataLocalV2 (removeAt k body.locals) (remapLocalId k lid)) &&
                !terminatorMentionsLocalV2 (remapLocalId k lid) bb.terminator) =
            body.basicBlocks.all (fun bb =>
              bb.statements.all (stmtRespectsFakePtrMetadataLocalV2 body.locals lid) &&
              !terminatorMentionsLocalV2 lid bb.terminator) := by
          apply list_all_map_eq
          intro bb hbb
          let ⟨hs, htm⟩ := hblocks bb hbb
          have hst :
              ((elideUnitMarkerTriples k bb.statements).map (remapStmt k)).all
                (stmtRespectsFakePtrMetadataLocalV2 (removeAt k body.locals) (remapLocalId k lid)) =
              bb.statements.all (stmtRespectsFakePtrMetadataLocalV2 body.locals lid) := by
            apply stmts_all_elide_remap
            · intro s0 s1 s2 htr
              have hne' : Nat.beq k lid = false :=
                (nat_beq_false_iff k lid).mpr (fun h => hlid h.symm)
              cases isUnitMarkerTriple_cases htr with
              | inl h =>
                let ⟨h0, h1, h2⟩ := h
                rw [h0, h1, h2]
                refine ⟨rfl, ?_, rfl⟩
                dsimp [stmtRespectsFakePtrMetadataLocalV2, placeMentionsLocalV2,
                       rvalueMentionsLocalV2, operandListMentionsLocalV2]
                exact if_bool_false_eq (by rw [hne']; rfl)
              | inr h =>
                let ⟨h0, h1, h2⟩ := h
                rw [h0, h1, h2]
                refine ⟨rfl, ?_, rfl⟩
                dsimp [stmtRespectsFakePtrMetadataLocalV2, placeMentionsLocalV2,
                       rvalueMentionsLocalV2, operandMentionsLocalV2]
                exact if_bool_false_eq (by rw [hne']; rfl)
            · intro s hnm
              exact stmtRespectsFakePtrMetadataLocalV2_remap hlid s hnm
            · exact hs
          rw [hst, terminatorMentionsLocalV2_remap_iff hlid bb.terminator htm]
        rw [hany, hall]
    | bool | int _ _ | unit | never | char | ordering | enum _
    | ref _ _ | slice _ | str | array _ _ | tuple _ | rangeTo _
    | rangeFrom _ | range _ | option _ | struct_ _ _ | adtEnum _ _
    | recAdt _ _ | recSelf _ | vec _ | box _ | unsupported => rfl

theorem bodyFakeAddressOfValidV2_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    bodyFakeAddressOfValidV2 (compactBodyUnitLocal body k) =
      bodyFakeAddressOfValidV2 body := by
  let ⟨_, _, hblocks⟩ := isolation_parts hiso
  dsimp [bodyFakeAddressOfValidV2, compactBodyUnitLocal]
  apply list_all_map_eq
  intro bb hbb
  let ⟨hs, _⟩ := hblocks bb hbb
  apply stmts_all_elide_remap
  · intro s0 s1 s2 htr
    cases isUnitMarkerTriple_cases htr with
    | inl h =>
      let ⟨h0, h1, h2⟩ := h
      rw [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
    | inr h =>
      let ⟨h0, h1, h2⟩ := h
      rw [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
  · intro s hnm
    cases s with
    | storageLive _ | storageDead _ | nop | placeMention _ | unsupported => rfl
    | assign dst rv =>
      cases rv with
      | fakeAddressOf src =>
        dsimp [remapStmt, remapRvalue, remapPlace]
        dsimp [stmtMentionsLocal] at hnm
        cases hdn : placeMentionsLocalV2 k dst with
        | true => rw [hdn] at hnm; cases hnm
        | false =>
          have hdne : dst.localId ≠ k := place_localId_ne hdn
          have hemp : (dst.projection.map (remapProjElem k)).isEmpty = dst.projection.isEmpty := by
            cases dst.projection <;> rfl
          have hf := isFakePtrMetadataLocalV2_compact_remap hiso hdne
          dsimp [compactBodyUnitLocal] at hf
          rw [hemp, hf]
      | use _ | binaryOp _ _ _ | unaryOp _ _ | cast _ _ _ | discriminant _
      | useRetag _ | ref _ _ | addressOf _ _
      | aggregateTuple _ | aggregateArray _ _ | repeat_ _ _ _
      | aggregateRangeTo _ _ | aggregateRangeFrom _ _ | aggregateRange _ _ _
      | aggregateOption _ _ _ | aggregateStruct _ _ | aggregateAdtEnum _ _ _
      | aggregateOrdering _ | unsupported => rfl
  · exact hs

theorem bodyHasRawPtrLocalLoopV2_shift {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    ∀ (idx : Nat) (xs : List MirTy),
      k ≤ idx →
      bodyHasRawPtrLocalLoopV2 (compactBodyUnitLocal body k) idx xs =
        bodyHasRawPtrLocalLoopV2 body (idx + 1) xs
  | _, [], _ => rfl
  | idx, ty :: rest, hle => by
    dsimp [bodyHasRawPtrLocalLoopV2]
    have hgt : k < idx + 1 := Nat.lt_succ_of_le hle
    have hne : idx + 1 ≠ k := fun h => Nat.lt_irrefl k (h ▸ hgt)
    have hrm : remapLocalId k (idx + 1) = idx := by
      rw [remapLocalId_of_gt hgt]; rfl
    have hfk := isFakePtrMetadataLocalV2_compact_remap hiso hne
    rw [hrm] at hfk
    rw [hfk, bodyHasRawPtrLocalLoopV2_shift hiso (idx + 1) rest (Nat.le_succ_of_le hle)]

theorem bodyHasRawPtrLocalLoopV2_removeAt {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    ∀ (idx m : Nat) (xs : List MirTy),
      idx + m = k →
      MirSemantics.getElem? xs m = some .unit →
      bodyHasRawPtrLocalLoopV2 (compactBodyUnitLocal body k) idx (removeAt m xs) =
        bodyHasRawPtrLocalLoopV2 body idx xs
  | idx, 0, [], _, hget => by cases hget
  | idx, 0, ty :: rest, hsum, hget => by
    dsimp [MirSemantics.getElem?] at hget
    injection hget with hty
    subst hty
    have hik : idx = k := by rw [Nat.add_zero] at hsum; exact hsum
    dsimp [removeAt, bodyHasRawPtrLocalLoopV2, tyHasRawPtrV2]
    exact bodyHasRawPtrLocalLoopV2_shift hiso idx rest (hik ▸ Nat.le_refl idx)
  | idx, m + 1, [], _, hget => by cases hget
  | idx, m + 1, ty :: rest, hsum, hget => by
    dsimp [removeAt, bodyHasRawPtrLocalLoopV2]
    have hlt : idx < k := by
      rw [← hsum]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self idx) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) idx)
    have hne : idx ≠ k := Nat.ne_of_lt hlt
    have hfk := isFakePtrMetadataLocalV2_compact_remap hiso hne
    rw [remapLocalId_of_lt hlt] at hfk
    have hsum' : idx + 1 + m = k := by
      rw [Nat.add_assoc, Nat.add_comm 1 m]; exact hsum
    rw [hfk, bodyHasRawPtrLocalLoopV2_removeAt hiso (idx + 1) m rest hsum' hget]

theorem bodyHasRawPtrLocalV2_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    bodyHasRawPtrLocalV2 (compactBodyUnitLocal body k) = bodyHasRawPtrLocalV2 body := by
  let ⟨_, hty, _⟩ := isolation_parts hiso
  dsimp [bodyHasRawPtrLocalV2, compactBodyUnitLocal]
  exact bodyHasRawPtrLocalLoopV2_removeAt hiso 0 k body.locals (Nat.zero_add k) hty

theorem tyListHasRefV2_removeAt :
    ∀ (xs : List MirTy) (k : Nat),
      MirSemantics.getElem? xs k = some .unit →
      tyListHasRefV2 (removeAt k xs) = tyListHasRefV2 xs
  | [], _, h => by cases h
  | _ :: _, 0, h => by
    dsimp [MirSemantics.getElem?] at h
    injection h with hty
    subst hty
    rfl
  | t :: rest, k + 1, h => by
    dsimp [removeAt, tyListHasRefV2]
    rw [tyListHasRefV2_removeAt rest k h]

theorem bodyMixesRefsAndRawPtrsV2_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    bodyMixesRefsAndRawPtrsV2 (compactBodyUnitLocal body k) =
      bodyMixesRefsAndRawPtrsV2 body := by
  let ⟨_, hty, _⟩ := isolation_parts hiso
  dsimp [bodyMixesRefsAndRawPtrsV2]
  rw [bodyHasRawPtrLocalV2_compact hiso]
  dsimp [compactBodyUnitLocal]
  rw [tyListHasRefV2_removeAt body.locals k hty]

theorem bodyHasNestedRefSignatureV2_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    bodyHasNestedRefSignatureV2 (compactBodyUnitLocal body k) =
      bodyHasNestedRefSignatureV2 body := by
  let ⟨harg, _, _⟩ := isolation_parts hiso
  dsimp [bodyHasNestedRefSignatureV2, compactBodyUnitLocal]
  rw [take_removeAt_of_le body.locals k (body.argumentCount + 1) (Nat.succ_le_of_lt harg)]

theorem recAdmitWalkListV2_append (scope : Option Nat) :
    ∀ (xs ys : List MirTy) (st : NatTrieV2 MirTy × NatTrieV2 Unit),
      recAdmitWalkListV2 scope (xs ++ ys) st =
        match recAdmitWalkListV2 scope xs st with
        | none => none
        | some st' => recAdmitWalkListV2 scope ys st'
  | [], ys, st => rfl
  | t :: xs, ys, st => by
    dsimp [recAdmitWalkListV2]
    cases recAdmitWalkV2 scope t st with
    | none => rfl
    | some st' => exact recAdmitWalkListV2_append scope xs ys st'

theorem recAdmitWalkListV2_removeAt (scope : Option Nat) :
    ∀ (xs : List MirTy) (k : Nat) (st : NatTrieV2 MirTy × NatTrieV2 Unit),
      MirSemantics.getElem? xs k = some .unit →
      recAdmitWalkListV2 scope (removeAt k xs) st = recAdmitWalkListV2 scope xs st
  | [], _, _, h => by cases h
  | _ :: _, 0, st, h => by
    dsimp [MirSemantics.getElem?] at h
    injection h with hty
    subst hty
    rfl
  | t :: rest, k + 1, st, h => by
    dsimp [removeAt, recAdmitWalkListV2]
    cases recAdmitWalkV2 scope t st with
    | none => rfl
    | some st' => exact recAdmitWalkListV2_removeAt scope rest k st' h

theorem recAdmitWalkListV2_bodiesLocalTysV2_replaceAt (scope : Option Nat) :
    ∀ (bs : List Body) (bIdx : DefId) (body : Body) (k : LocalId)
      (st : NatTrieV2 MirTy × NatTrieV2 Unit),
      MirSemantics.getElem? bs bIdx = some body →
      MirSemantics.getElem? body.locals k = some .unit →
      recAdmitWalkListV2 scope (bodiesLocalTysV2 (replaceAt bIdx (compactBodyUnitLocal body k) bs)) st =
        recAdmitWalkListV2 scope (bodiesLocalTysV2 bs) st
  | [], _, _, _, _, hb, _ => by cases hb
  | b :: rest, 0, body, k, st, hb, hty => by
    dsimp [MirSemantics.getElem?] at hb
    injection hb with hEq; subst hEq
    dsimp [replaceAt, bodiesLocalTysV2, compactBodyUnitLocal]
    rw [recAdmitWalkListV2_append, recAdmitWalkListV2_append,
        recAdmitWalkListV2_removeAt scope b.locals k st hty]
  | b :: rest, i + 1, body, k, st, hb, hty => by
    dsimp [replaceAt, bodiesLocalTysV2]
    rw [recAdmitWalkListV2_append, recAdmitWalkListV2_append]
    cases recAdmitWalkListV2 scope b.locals st with
    | none => rfl
    | some st' =>
      exact recAdmitWalkListV2_bodiesLocalTysV2_replaceAt scope rest i body k st' hb hty

theorem programRecTysAdmittedV2_compact {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true) :
    programRecTysAdmittedV2 (compactProgUnitLocal p bIdx k) =
      programRecTysAdmittedV2 p := by
  let ⟨_, hty, _⟩ := isolation_parts hiso
  dsimp [programRecTysAdmittedV2, compactProgUnitLocal, recTysAdmittedV2]
  rw [hb]
  dsimp
  rw [recAdmitWalkListV2_bodiesLocalTysV2_replaceAt none p.bodies bIdx body k (.leaf, .leaf) hb hty]

theorem bodyCallAdmittedV2_compact {body : Body} {k : LocalId}
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    bodyCallAdmittedV2 (compactBodyUnitLocal body k) =
      bodyCallAdmittedV2 body := by
  let ⟨_, hty, _⟩ := isolation_parts hiso
  let ⟨_, hext, _, _, _, hblt, _, _⟩ := callee_sig_preserved hiso
  have hemp : (compactBodyUnitLocal body k).basicBlocks.isEmpty =
      body.basicBlocks.isEmpty := by
    dsimp [compactBodyUnitLocal]; cases body.basicBlocks <;> rfl
  have hsup : (compactBodyUnitLocal body k).locals.all isSupportedV2LocalTy =
      body.locals.all isSupportedV2LocalTy := by
    dsimp [compactBodyUnitLocal]
    exact list_all_removeAt body.locals k isSupportedV2LocalTy .unit hty rfl
  have hwf : (compactBodyUnitLocal body k).locals.all (recTyWfV2 none) =
      body.locals.all (recTyWfV2 none) := by
    dsimp [compactBodyUnitLocal]
    exact list_all_removeAt body.locals k (recTyWfV2 none) .unit hty rfl
  dsimp [bodyCallAdmittedV2]
  rw [hext, hemp, hblt,
      storageAnnotationsInBounds_compact hiso hnt,
      discriminantTypesValidV2_compact hiso hnt,
      castTypesValid_compact hiso hnt,
      assertConditionTypesValid_compact hiso,
      hsup,
      bodyMixesRefsAndRawPtrsV2_compact hiso,
      bodyFakeAddressOfValidV2_compact hiso,
      bodyHasNestedRefSignatureV2_compact hiso,
      hwf]
  rfl

/-! ## Section 2: Profile v2 Stack Simulation Relation and `initStateV2` Simulation -/

/-- Return-destination and caller-terminator-cursor relation between a callee
frame and its caller frame in Profile v2. -/
def RetDstSimV2 (body : Body) (bIdx : DefId) (k : LocalId)
    (c1 c2 f1 f2 : FrameState) : Prop :=
  if c1.sysrootOp?.isNone && Nat.beq c1.defId bIdx then
    (match f1.retDst?, f2.retDst? with
     | none, none => True
     | some d1, some d2 =>
       d2 = remapPlace k d1 ∧ placeMentionsLocalV2 k d1 = false
     | _, _ => False) ∧
    (match MirSemantics.getElem? body.basicBlocks c1.blockIdx with
     | some bb =>
       c1.stmtIdx = bb.statements.length ∧
       c2.stmtIdx = (elideUnitMarkerTriples k bb.statements).length
     | none => True)
  else
    f1.retDst? = f2.retDst?

/-- Call-stack relation matching Profile v2 frames in `p` and
`compactProgUnitLocal p bIdx k`. -/
inductive StackSimV2 (body : Body) (bIdx : DefId) (k : LocalId) :
    List FrameState → List FrameState → Prop where
  | nil : StackSimV2 body bIdx k [] []
  | single {f1 f2 : FrameState} :
      FrameSim body bIdx k f1 f2 →
      f1.retDst? = f2.retDst? →
      StackSimV2 body bIdx k [f1] [f2]
  | cons {f1 f2 c1 c2 : FrameState} {r1 r2 : List FrameState} :
      FrameSim body bIdx k f1 f2 →
      RetDstSimV2 body bIdx k c1 c2 f1 f2 →
      StackSimV2 body bIdx k (c1 :: r1) (c2 :: r2) →
      StackSimV2 body bIdx k (f1 :: c1 :: r1) (f2 :: c2 :: r2)

/-- Full Profile v2 machine-state relation between `s₁` in `p` and `s₂` in
`compactProgUnitLocal p bIdx k`. -/
def StateSimV2 (body : Body) (bIdx : DefId) (k : LocalId)
    (s1 s2 : State) : Prop :=
  StackSimV2 body bIdx k s1.frames s2.frames ∧
  s1.callerMem = s2.callerMem ∧
  s1.mem = s2.mem

/-- Lifting `StateSimV2` to `StepResult State TerminalOut`. -/
def StepResSimV2 (body : Body) (bIdx : DefId) (k : LocalId)
    (r1 r2 : StepResult State TerminalOut) : Prop :=
  match r1, r2 with
  | .step s1, .step s2 => StateSimV2 body bIdx k s1 s2
  | .done o1, .done o2 => o1 = o2
  | .fault f1, .fault f2 => f1 = f2
  | _, _ => False

theorem stackSimV2_head_frame {body : Body} {bIdx : DefId} {k : LocalId}
    {f1 f2 : FrameState} {r1 r2 : List FrameState}
    (h : StackSimV2 body bIdx k (f1 :: r1) (f2 :: r2)) :
    FrameSim body bIdx k f1 f2 := by
  cases h with
  | single hf _ => exact hf
  | cons hf _ _ => exact hf

theorem stackSimV2_replace_head {body : Body} {bIdx : DefId} {k : LocalId}
    {f1 f2 f1' f2' : FrameState} {r1 r2 : List FrameState}
    (h : StackSimV2 body bIdx k (f1 :: r1) (f2 :: r2))
    (hf' : FrameSim body bIdx k f1' f2')
    (hr1 : f1'.retDst? = f1.retDst?)
    (hr2 : f2'.retDst? = f2.retDst?) :
    StackSimV2 body bIdx k (f1' :: r1) (f2' :: r2) := by
  cases h with
  | single _ hret =>
    exact StackSimV2.single hf' (by rw [hr1, hr2]; exact hret)
  | cons _ hret htail =>
    refine StackSimV2.cons hf' ?_ htail
    dsimp [RetDstSimV2] at hret; dsimp [RetDstSimV2]
    rw [hr1, hr2]
    exact hret

theorem attachCallers_sim_v2 {body : Body} {bIdx : DefId} {k : LocalId}
    {f1 f2 : FrameState} {callers1 callers2 : List FrameState}
    {r1 r2 : StepResult State TerminalOut}
    (hstk : StackSimV2 body bIdx k (f1 :: callers1) (f2 :: callers2))
    (hsingle :
      match r1, r2 with
      | .step s1, .step s2 =>
        (∃ f1' f2',
          s1.frames = [f1'] ∧ s2.frames = [f2'] ∧
          FrameSim body bIdx k f1' f2' ∧
          f1'.retDst? = f1.retDst? ∧ f2'.retDst? = f2.retDst?) ∧
        s1.callerMem = s2.callerMem ∧ s1.mem = s2.mem
      | .done o1, .done o2 => o1 = o2
      | .fault k1, .fault k2 => k1 = k2
      | _, _ => False) :
    StepResSimV2 body bIdx k
      (attachCallers callers1 r1) (attachCallers callers2 r2) := by
  cases hstk with
  | single _ hret =>
    dsimp [attachCallers]
    cases r1 with
    | done _ => cases r2 with | done _ => exact hsingle | fault _ => exact hsingle | step _ => exact hsingle
    | fault _ => cases r2 with | done _ => exact hsingle | fault _ => exact hsingle | step _ => exact hsingle
    | step s1 =>
      cases r2 with
      | done _ => exact hsingle
      | fault _ => exact hsingle
      | step s2 =>
        let ⟨⟨f1', f2', hfr1, hfr2, hf', hr1, hr2⟩, hcm, hmem⟩ := hsingle
        refine ⟨?_, hcm, hmem⟩
        rw [hfr1, hfr2]
        exact StackSimV2.single hf' (by rw [hr1, hr2]; exact hret)
  | cons _ hret htail =>
    dsimp [attachCallers]
    cases r1 with
    | done _ => cases r2 with | done _ => exact hsingle | fault _ => exact hsingle | step _ => exact hsingle
    | fault _ => cases r2 with | done _ => exact hsingle | fault _ => exact hsingle | step _ => exact hsingle
    | step s1 =>
      cases r2 with
      | done _ => exact hsingle
      | fault _ => exact hsingle
      | step s2 =>
        let ⟨⟨f1', f2', hfr1, hfr2, hf', hr1, hr2⟩, hcm, hmem⟩ := hsingle
        refine ⟨?_, hcm, hmem⟩
        dsimp
        rw [hfr1, hfr2]
        dsimp [List.append]
        refine StackSimV2.cons hf' ?_ htail
        dsimp [RetDstSimV2] at hret; dsimp [RetDstSimV2]
        rw [hr1, hr2]
        exact hret

theorem initStateV2_sim {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    let p' := compactProgUnitLocal p bIdx k
    (∀ fk, initStateV2 p q = .error fk → initStateV2 p' q = .error fk) ∧
    (∀ fk, initStateV2 p' q = .error fk → initStateV2 p q = .error fk) ∧
    (∀ s1, initStateV2 p q = .ok s1 →
      ∃ s2, initStateV2 p' q = .ok s2 ∧ StateSimV2 body bIdx k s1 s2) ∧
    (∀ s2, initStateV2 p' q = .ok s2 →
      ∃ s1, initStateV2 p q = .ok s1 ∧ StateSimV2 body bIdx k s1 s2) := by
  let ⟨harg_lt, hty, _⟩ := isolation_parts hiso
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  have hmeta :
      (compactProgUnitLocal p bIdx k).pointerWidthBits = p.pointerWidthBits ∧
      (compactProgUnitLocal p bIdx k).mirProfileVersion = p.mirProfileVersion ∧
      (compactProgUnitLocal p bIdx k).entryDefId = p.entryDefId := by
    dsimp [compactProgUnitLocal]; rw [hb]; exact ⟨rfl, rfl, rfl⟩
  have hmain :
      (∀ fk, initStateV2 p q = .error fk ↔
        initStateV2 (compactProgUnitLocal p bIdx k) q = .error fk) ∧
      (∀ s1, initStateV2 p q = .ok s1 →
        ∃ s2, initStateV2 (compactProgUnitLocal p bIdx k) q = .ok s2 ∧
          StateSimV2 body bIdx k s1 s2) ∧
      (∀ s2, initStateV2 (compactProgUnitLocal p bIdx k) q = .ok s2 →
        ∃ s1, initStateV2 p q = .ok s1 ∧
          StateSimV2 body bIdx k s1 s2) := by
    dsimp [initStateV2]
    rw [hmeta.1, hmeta.2.1, hmeta.2.2]
    cases (!Nat.beq p.pointerWidthBits 64 || !Nat.beq p.mirProfileVersion 2) with
    | true =>
      exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | false =>
      cases (!validCallerMemory q.callerMem) with
      | true =>
        exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      | false =>
        have hp'_bodies : (compactProgUnitLocal p bIdx k).bodies =
            replaceAt bIdx (compactBodyUnitLocal body k) p.bodies := by
          dsimp [compactProgUnitLocal]; rw [hb]
        rw [hp'_bodies]
        cases nat_eq_or_ne p.entryDefId bIdx with
        | inl heq =>
          rw [heq, getElem?_replaceAt_eq p.bodies bIdx _ hb_lt, hb]
          dsimp
          let ⟨_, hext, _, _, _, hblt, _, hparams⟩ := callee_sig_preserved hiso
          have hemp : (compactBodyUnitLocal body k).basicBlocks.isEmpty =
              body.basicBlocks.isEmpty := by
            dsimp [compactBodyUnitLocal]; cases body.basicBlocks <;> rfl
          have hsup : (compactBodyUnitLocal body k).locals.all
              isSupportedV2LocalTy =
              body.locals.all isSupportedV2LocalTy := by
            dsimp [compactBodyUnitLocal]
            exact list_all_removeAt body.locals k isSupportedV2LocalTy .unit
              hty rfl
          rw [hext, hemp, hblt,
              storageAnnotationsInBounds_compact hiso hnt,
              discriminantTypesValidV2_compact hiso hnt,
              castTypesValid_compact hiso hnt,
              assertConditionTypesValid_compact hiso,
              hsup, hparams]
          cases (body.isExternal || body.basicBlocks.isEmpty) with
          | true =>
            exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          | false =>
            cases (!Nat.blt body.argumentCount body.locals.length) with
            | true =>
              exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
            | false =>
              cases (!storageAnnotationsInBounds body) with
              | true =>
                exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
              | false =>
                cases (!discriminantTypesValidV2 body) with
                | true =>
                  exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                | false =>
                  cases (!castTypesValid body) with
                  | true =>
                    exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                  | false =>
                    cases (!assertConditionTypesValid body) with
                    | true =>
                      exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                    | false =>
                      cases (!body.locals.all isSupportedV2LocalTy) with
                      | true =>
                        exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                      | false =>
                        cases (!checkArgsMatchV2 q.args ((body.locals.drop 1).take body.argumentCount)) with
                        | true =>
                          exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                        | false =>
                          let paramTys := (body.locals.drop 1).take body.argumentCount
                          let entryMem := entryMemoryForArgsV2 q.callerMem paramTys q.args
                          cases (!refsValidInMemList entryMem paramTys q.args ||
                              !spansPairwiseDisjoint
                                (valueAccessSpansList entryMem paramTys q.args)) with
                          | true =>
                            exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                          | false =>
                            have hloc_rem :
                                removeAt k (initLocalsLoop body q.args 0 body.locals) =
                                  initLocalsLoop (compactBodyUnitLocal body k) q.args 0
                                    (compactBodyUnitLocal body k).locals := by
                              have h := (initLocalsLoop_removeAt body k q.args hiso hnt 0
                                body.locals (fun i _ hne =>
                                  hasStorageAnnotation_compact_ne hiso hnt hne)).1 (Nat.zero_le k)
                              rw [Nat.sub_zero] at h
                              exact h
                            have hslot_k : UnitSlotInv body k
                                (initLocalsLoop body q.args 0 body.locals) := by
                              have h := initLocalsLoop_getElem?_k body k q.args harg_lt 0
                                body.locals (Nat.zero_le k) (by rw [Nat.sub_zero]; exact hty)
                              rw [Nat.sub_zero] at h
                              exact h
                            have hsim : StateSimV2 body bIdx k
                                { frames := [{
                                    defId := bIdx, blockIdx := 0, stmtIdx := 0,
                                    locals := initLocalsLoop body q.args 0 body.locals }],
                                  callerMem := q.callerMem,
                                  mem := entryMem }
                                { frames := [{
                                    defId := bIdx, blockIdx := 0, stmtIdx := 0,
                                    locals := initLocalsLoop (compactBodyUnitLocal body k) q.args 0
                                      (compactBodyUnitLocal body k).locals }],
                                  callerMem := q.callerMem,
                                  mem := entryMem } := by
                              refine ⟨StackSimV2.single ?_ rfl, rfl, rfl⟩
                              refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                              dsimp [Option.isNone]
                              rw [Nat.beq_refl]
                              refine ⟨hloc_rem, hslot_k, ?_⟩
                              cases MirSemantics.getElem? body.basicBlocks 0 with
                              | none => rfl
                              | some bb => exact StmtCursorSim.zero bb.statements
                            refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
                              ?_, ?_⟩
                            · intro s1 hs1
                              injection hs1 with e1; subst e1
                              exact ⟨_, rfl, hsim⟩
                            · intro s2 hs2
                              injection hs2 with e2; subst e2
                              exact ⟨_, rfl, hsim⟩
        | inr hne =>
          rw [getElem?_replaceAt_ne p.bodies bIdx p.entryDefId _ hne]
          cases MirSemantics.getElem? p.bodies p.entryDefId with
          | none =>
            exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          | some ebody =>
            dsimp
            cases (ebody.isExternal || ebody.basicBlocks.isEmpty) with
            | true =>
              exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
            | false =>
              cases (!Nat.blt ebody.argumentCount ebody.locals.length) with
              | true =>
                exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
              | false =>
                cases (!storageAnnotationsInBounds ebody) with
                | true =>
                  exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                | false =>
                  cases (!discriminantTypesValidV2 ebody) with
                  | true =>
                    exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                  | false =>
                    cases (!castTypesValid ebody) with
                    | true =>
                      exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                    | false =>
                      cases (!assertConditionTypesValid ebody) with
                      | true =>
                        exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                      | false =>
                        cases (!ebody.locals.all isSupportedV2LocalTy) with
                        | true =>
                          exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                        | false =>
                          cases (!checkArgsMatchV2 q.args ((ebody.locals.drop 1).take ebody.argumentCount)) with
                          | true =>
                            exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                          | false =>
                            let paramTys := (ebody.locals.drop 1).take ebody.argumentCount
                            let entryMem := entryMemoryForArgsV2 q.callerMem paramTys q.args
                            cases (!refsValidInMemList entryMem paramTys q.args ||
                                !spansPairwiseDisjoint
                                  (valueAccessSpansList entryMem paramTys q.args)) with
                            | true =>
                              exact ⟨fun _ => Iff.rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                            | false =>
                              have hsim : StateSimV2 body bIdx k
                                  { frames := [{
                                      defId := p.entryDefId, blockIdx := 0, stmtIdx := 0,
                                      locals := initLocalsLoop ebody q.args 0 ebody.locals }],
                                    callerMem := q.callerMem,
                                    mem := entryMem }
                                  { frames := [{
                                      defId := p.entryDefId, blockIdx := 0, stmtIdx := 0,
                                      locals := initLocalsLoop ebody q.args 0 ebody.locals }],
                                    callerMem := q.callerMem,
                                    mem := entryMem } := by
                                refine ⟨StackSimV2.single ?_ rfl, rfl, rfl⟩
                                refine ⟨rfl, rfl, rfl, rfl, ?_⟩
                                dsimp [Option.isNone]
                                rw [(nat_beq_false_iff p.entryDefId bIdx).mpr hne]
                                exact ⟨rfl, rfl⟩
                              refine ⟨fun _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩,
                                ?_, ?_⟩
                              · intro s1 hs1
                                injection hs1 with e1; subst e1
                                exact ⟨_, rfl, hsim⟩
                              · intro s2 hs2
                                injection hs2 with e2; subst e2
                                exact ⟨_, rfl, hsim⟩
  exact ⟨fun fk h => (hmain.1 fk).mp h, fun fk h => (hmain.1 fk).mpr h,
    hmain.2.1, hmain.2.2⟩

/-! ## Section 3: Profile v2 Place, Operand, Rvalue, Dest, Copy-Hazard & Statement Lockstep -/

theorem unitSlotInv_setElem?_ne {body : Body} {k lid : LocalId}
    {locals locals1 : List LocalSlot} {v : LocalSlot}
    (hslot : UnitSlotInv body k locals) (hne : lid ≠ k)
    (hset : MirSemantics.setElem? locals lid v = some locals1) :
    UnitSlotInv body k locals1 := by
  dsimp [UnitSlotInv] at hslot; dsimp [UnitSlotInv]
  rw [getElem?_setElem?_ne hset (fun h => hne h.symm)]
  exact hslot

theorem setElem?_removeAt_sim {body : Body} {k lid : LocalId}
    {locals : List LocalSlot} {v : LocalSlot}
    (hslot : UnitSlotInv body k locals) (hne : lid ≠ k) :
    match MirSemantics.setElem? locals lid v,
          MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) v with
    | .some l1, .some l2 => removeAt k l1 = l2 ∧ UnitSlotInv body k l1
    | .none, .none => True
    | _, _ => False := by
  rw [← setElem?_removeAt_remap locals k lid v hne]
  cases hs : MirSemantics.setElem? locals lid v with
  | none => exact True.intro
  | some l1 =>
    dsimp [Option.map]
    exact ⟨rfl, unitSlotInv_setElem?_ne hslot hne hs⟩

theorem readIndexLocalV2_remap {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {k lid : LocalId} (hne : lid ≠ k) :
    readIndexLocalV2 (removeAt k bodyLocals) (removeAt k locals) mem (remapLocalId k lid) =
      readIndexLocalV2 bodyLocals locals mem lid := by
  dsimp [readIndexLocalV2]
  rw [getElem?_removeAt_remap bodyLocals k lid hne,
      getElem?_removeAt_remap locals k lid hne]

theorem resolveIndexProjsV2_remap {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} :
    ∀ (projs : List ProjectionElem),
      projs.any (projElemMentionsLocalV2 k) = false →
      resolveIndexProjsV2 (removeAt k bodyLocals) (removeAt k locals) mem
          (projs.map (remapProjElem k)) =
        resolveIndexProjsV2 bodyLocals locals mem projs
  | [], _ => rfl
  | .index l :: rest, hnm => by
    dsimp [List.any, projElemMentionsLocalV2] at hnm
    cases hl : Nat.beq l k with
    | true => rw [hl] at hnm; cases hnm
    | false =>
      rw [hl] at hnm
      have hne : l ≠ k := (nat_beq_false_iff l k).mp hl
      dsimp [List.map, remapProjElem, resolveIndexProjsV2]
      rw [readIndexLocalV2_remap hne, resolveIndexProjsV2_remap rest hnm]
  | .deref :: rest, hnm => by
    dsimp [List.any, projElemMentionsLocalV2] at hnm
    dsimp [List.map, remapProjElem, resolveIndexProjsV2]
    rw [resolveIndexProjsV2_remap rest hnm]
  | .field idx ty :: rest, hnm => by
    dsimp [List.any, projElemMentionsLocalV2] at hnm
    dsimp [List.map, remapProjElem, resolveIndexProjsV2]
    rw [resolveIndexProjsV2_remap rest hnm]
  | .constantIndex off minLen fromEnd :: rest, hnm => by
    dsimp [List.any, projElemMentionsLocalV2] at hnm
    dsimp [List.map, remapProjElem, resolveIndexProjsV2]
    rw [resolveIndexProjsV2_remap rest hnm]
  | .downcast v :: rest, hnm => by
    dsimp [List.any, projElemMentionsLocalV2] at hnm
    dsimp [List.map, remapProjElem, resolveIndexProjsV2]
    rw [resolveIndexProjsV2_remap rest hnm]
  | .unsupported :: rest, hnm => by
    dsimp [List.any, projElemMentionsLocalV2] at hnm
    dsimp [List.map, remapProjElem, resolveIndexProjsV2]
    rw [resolveIndexProjsV2_remap rest hnm]

theorem stepProjectedTyV2_remap {k : LocalId} :
    ∀ (ty : MirTy) (projs : List ProjectionElem),
      stepProjectedTyV2 ty (projs.map (remapProjElem k)) = stepProjectedTyV2 ty projs
  | _, [] => rfl
  | .tuple fs, .field idx fTy :: rest => by
    dsimp [List.map, remapProjElem, stepProjectedTyV2]
    cases MirSemantics.getElem? fs idx with
    | none => rfl
    | some t =>
      dsimp
      cases MirTy.beq t fTy with
      | false => rfl
      | true => exact stepProjectedTyV2_remap t rest
  | .struct_ _ fs, .field idx fTy :: rest => by
    dsimp [List.map, remapProjElem, stepProjectedTyV2]
    cases MirSemantics.getElem? fs idx with
    | none => rfl
    | some t =>
      dsimp
      cases MirTy.beq t fTy with
      | false => rfl
      | true => exact stepProjectedTyV2_remap t rest
  | .recAdt id defn, .field idx fTy :: rest => by
    dsimp [List.map, remapProjElem, stepProjectedTyV2]
    cases unfoldRecV2 id defn with
    | struct_ _ fs =>
      dsimp
      cases MirSemantics.getElem? fs idx with
      | none => rfl
      | some t =>
        dsimp
        cases MirTy.beq t fTy with
        | false => rfl
        | true => exact stepProjectedTyV2_remap t rest
    | _ => rfl
  | .rangeTo (.int .isize false), .field 0 fTy :: rest => by
    change (if MirTy.beq (.int .isize false) fTy then
        stepProjectedTyV2 fTy (rest.map (remapProjElem k)) else none) =
      (if MirTy.beq (.int .isize false) fTy then stepProjectedTyV2 fTy rest else none)
    rw [stepProjectedTyV2_remap fTy rest]
  | .rangeFrom (.int .isize false), .field 0 fTy :: rest => by
    change (if MirTy.beq (.int .isize false) fTy then
        stepProjectedTyV2 fTy (rest.map (remapProjElem k)) else none) =
      (if MirTy.beq (.int .isize false) fTy then stepProjectedTyV2 fTy rest else none)
    rw [stepProjectedTyV2_remap fTy rest]
  | .range (.int .isize false), .field idx fTy :: rest => by
    change (if (Nat.beq idx 0 || Nat.beq idx 1) && MirTy.beq (.int .isize false) fTy then
        stepProjectedTyV2 fTy (rest.map (remapProjElem k)) else none) =
      (if (Nat.beq idx 0 || Nat.beq idx 1) && MirTy.beq (.int .isize false) fTy then
        stepProjectedTyV2 fTy rest else none)
    rw [stepProjectedTyV2_remap fTy rest]
  | .array elem _, .constantIndex _ _ _ :: rest => by
    dsimp [List.map, remapProjElem, stepProjectedTyV2]
    exact stepProjectedTyV2_remap elem rest
  | .array elem _, .index _ :: rest => by
    dsimp [List.map, remapProjElem, stepProjectedTyV2]
    exact stepProjectedTyV2_remap elem rest
  | _, .deref :: _ => rfl
  | _, .downcast _ :: _ => rfl
  | _, .unsupported :: _ => rfl
  | .bool, .field _ _ :: _ | .bool, .constantIndex _ _ _ :: _ | .bool, .index _ :: _ => rfl
  | .int _ _, .field _ _ :: _ | .int _ _, .constantIndex _ _ _ :: _ | .int _ _, .index _ :: _ => rfl
  | .unit, .field _ _ :: _ | .unit, .constantIndex _ _ _ :: _ | .unit, .index _ :: _ => rfl
  | .never, .field _ _ :: _ | .never, .constantIndex _ _ _ :: _ | .never, .index _ :: _ => rfl
  | .char, .field _ _ :: _ | .char, .constantIndex _ _ _ :: _ | .char, .index _ :: _ => rfl
  | .ordering, .field _ _ :: _ | .ordering, .constantIndex _ _ _ :: _ | .ordering, .index _ :: _ => rfl
  | .enum _, .field _ _ :: _ | .enum _, .constantIndex _ _ _ :: _ | .enum _, .index _ :: _ => rfl
  | .ref _ _, .field _ _ :: _ | .ref _ _, .constantIndex _ _ _ :: _ | .ref _ _, .index _ :: _ => rfl
  | .rawPtr _ _, .field _ _ :: _ | .rawPtr _ _, .constantIndex _ _ _ :: _ | .rawPtr _ _, .index _ :: _ => rfl
  | .slice _, .field _ _ :: _ | .slice _, .constantIndex _ _ _ :: _ | .slice _, .index _ :: _ => rfl
  | .str, .field _ _ :: _ | .str, .constantIndex _ _ _ :: _ | .str, .index _ :: _ => rfl
  | .array _ _, .field _ _ :: _ => rfl
  | .tuple _, .constantIndex _ _ _ :: _ | .tuple _, .index _ :: _ => rfl
  | .rangeTo (.int .i8 _), .field _ _ :: _ | .rangeTo (.int .i16 _), .field _ _ :: _
  | .rangeTo (.int .i32 _), .field _ _ :: _ | .rangeTo (.int .i64 _), .field _ _ :: _
  | .rangeTo (.int .i128 _), .field _ _ :: _ | .rangeTo (.int .isize true), .field _ _ :: _
  | .rangeTo (.int .isize false), .field (_ + 1) _ :: _ => rfl
  | .rangeTo .bool, .field _ _ :: _ | .rangeTo .unit, .field _ _ :: _
  | .rangeTo .never, .field _ _ :: _ | .rangeTo .char, .field _ _ :: _
  | .rangeTo .ordering, .field _ _ :: _ | .rangeTo (.enum _), .field _ _ :: _
  | .rangeTo (.ref _ _), .field _ _ :: _ | .rangeTo (.rawPtr _ _), .field _ _ :: _
  | .rangeTo (.slice _), .field _ _ :: _ | .rangeTo .str, .field _ _ :: _
  | .rangeTo (.array _ _), .field _ _ :: _ | .rangeTo (.tuple _), .field _ _ :: _
  | .rangeTo (.rangeTo _), .field _ _ :: _ | .rangeTo (.rangeFrom _), .field _ _ :: _
  | .rangeTo (.range _), .field _ _ :: _ | .rangeTo (.option _), .field _ _ :: _
  | .rangeTo (.struct_ _ _), .field _ _ :: _ | .rangeTo (.adtEnum _ _), .field _ _ :: _
  | .rangeTo (.recAdt _ _), .field _ _ :: _ | .rangeTo (.recSelf _), .field _ _ :: _
  | .rangeTo (.vec _), .field _ _ :: _ | .rangeTo (.box _), .field _ _ :: _
  | .rangeTo .unsupported, .field _ _ :: _ => rfl
  | .rangeTo _, .constantIndex _ _ _ :: _ | .rangeTo _, .index _ :: _ => rfl
  | .rangeFrom (.int .i8 _), .field _ _ :: _ | .rangeFrom (.int .i16 _), .field _ _ :: _
  | .rangeFrom (.int .i32 _), .field _ _ :: _ | .rangeFrom (.int .i64 _), .field _ _ :: _
  | .rangeFrom (.int .i128 _), .field _ _ :: _ | .rangeFrom (.int .isize true), .field _ _ :: _
  | .rangeFrom (.int .isize false), .field (_ + 1) _ :: _ => rfl
  | .rangeFrom .bool, .field _ _ :: _ | .rangeFrom .unit, .field _ _ :: _
  | .rangeFrom .never, .field _ _ :: _ | .rangeFrom .char, .field _ _ :: _
  | .rangeFrom .ordering, .field _ _ :: _ | .rangeFrom (.enum _), .field _ _ :: _
  | .rangeFrom (.ref _ _), .field _ _ :: _ | .rangeFrom (.rawPtr _ _), .field _ _ :: _
  | .rangeFrom (.slice _), .field _ _ :: _ | .rangeFrom .str, .field _ _ :: _
  | .rangeFrom (.array _ _), .field _ _ :: _ | .rangeFrom (.tuple _), .field _ _ :: _
  | .rangeFrom (.rangeTo _), .field _ _ :: _ | .rangeFrom (.rangeFrom _), .field _ _ :: _
  | .rangeFrom (.range _), .field _ _ :: _ | .rangeFrom (.option _), .field _ _ :: _
  | .rangeFrom (.struct_ _ _), .field _ _ :: _ | .rangeFrom (.adtEnum _ _), .field _ _ :: _
  | .rangeFrom (.recAdt _ _), .field _ _ :: _ | .rangeFrom (.recSelf _), .field _ _ :: _
  | .rangeFrom (.vec _), .field _ _ :: _ | .rangeFrom (.box _), .field _ _ :: _
  | .rangeFrom .unsupported, .field _ _ :: _ => rfl
  | .rangeFrom _, .constantIndex _ _ _ :: _ | .rangeFrom _, .index _ :: _ => rfl
  | .range (.int .i8 _), .field _ _ :: _ | .range (.int .i16 _), .field _ _ :: _
  | .range (.int .i32 _), .field _ _ :: _ | .range (.int .i64 _), .field _ _ :: _
  | .range (.int .i128 _), .field _ _ :: _ | .range (.int .isize true), .field _ _ :: _ => rfl
  | .range .bool, .field _ _ :: _ | .range .unit, .field _ _ :: _
  | .range .never, .field _ _ :: _ | .range .char, .field _ _ :: _
  | .range .ordering, .field _ _ :: _ | .range (.enum _), .field _ _ :: _
  | .range (.ref _ _), .field _ _ :: _ | .range (.rawPtr _ _), .field _ _ :: _
  | .range (.slice _), .field _ _ :: _ | .range .str, .field _ _ :: _
  | .range (.array _ _), .field _ _ :: _ | .range (.tuple _), .field _ _ :: _
  | .range (.rangeTo _), .field _ _ :: _ | .range (.rangeFrom _), .field _ _ :: _
  | .range (.range _), .field _ _ :: _ | .range (.option _), .field _ _ :: _
  | .range (.struct_ _ _), .field _ _ :: _ | .range (.adtEnum _ _), .field _ _ :: _
  | .range (.recAdt _ _), .field _ _ :: _ | .range (.recSelf _), .field _ _ :: _
  | .range (.vec _), .field _ _ :: _ | .range (.box _), .field _ _ :: _
  | .range .unsupported, .field _ _ :: _ => rfl
  | .range _, .constantIndex _ _ _ :: _ | .range _, .index _ :: _ => rfl
  | .option _, .field _ _ :: _ | .option _, .constantIndex _ _ _ :: _ | .option _, .index _ :: _ => rfl
  | .struct_ _ _, .constantIndex _ _ _ :: _ | .struct_ _ _, .index _ :: _ => rfl
  | .adtEnum _ _, .field _ _ :: _ | .adtEnum _ _, .constantIndex _ _ _ :: _ | .adtEnum _ _, .index _ :: _ => rfl
  | .recAdt _ _, .constantIndex _ _ _ :: _ | .recAdt _ _, .index _ :: _ => rfl
  | .recSelf _, .field _ _ :: _ | .recSelf _, .constantIndex _ _ _ :: _ | .recSelf _, .index _ :: _ => rfl
  | .vec _, .field _ _ :: _ | .vec _, .constantIndex _ _ _ :: _ | .vec _, .index _ :: _ => rfl
  | .box _, .field _ _ :: _ | .box _, .constantIndex _ _ _ :: _ | .box _, .index _ :: _ => rfl
  | .unsupported, .field _ _ :: _ | .unsupported, .constantIndex _ _ _ :: _ | .unsupported, .index _ :: _ => rfl

theorem sliceProjectedTyV2_remap {k : LocalId} (ty : MirTy) (projs : List ProjectionElem) :
    sliceProjectedTyV2 ty (projs.map (remapProjElem k)) = sliceProjectedTyV2 ty projs := by
  cases ty with
  | slice elem =>
    cases projs with
    | nil => rfl
    | cons e rest =>
      cases e <;> dsimp [List.map, remapProjElem, sliceProjectedTyV2]
      · exact stepProjectedTyV2_remap elem rest
      · exact stepProjectedTyV2_remap elem rest
  | _ =>
    cases projs with
    | nil => rfl
    | cons e rest => cases e <;> rfl

theorem placeProjectedTyV2_remap {bodyLocals : List MirTy} {k : LocalId}
    {place : Place} (hnm : placeMentionsLocalV2 k place = false) :
    placeProjectedTyV2 (removeAt k bodyLocals) (remapPlace k place) =
      placeProjectedTyV2 bodyLocals place := by
  have hne : place.localId ≠ k := place_localId_ne hnm
  dsimp [placeProjectedTyV2, remapPlace]
  rw [getElem?_removeAt_remap bodyLocals k place.localId hne]
  cases MirSemantics.getElem? bodyLocals place.localId with
  | none => rfl
  | some baseTy =>
    cases hpr : place.projection with
    | nil => rfl
    | cons e rest =>
      cases e with
      | deref =>
        dsimp [List.map, remapProjElem]
        cases baseTy with
        | ref _ pt | rawPtr _ pt =>
          dsimp
          cases isUnsizedTy pt with
          | true => exact sliceProjectedTyV2_remap pt rest
          | false => exact stepProjectedTyV2_remap pt rest
        | _ => rfl
      | field f t => exact stepProjectedTyV2_remap baseTy (.field f t :: rest)
      | index i => exact stepProjectedTyV2_remap baseTy (.index i :: rest)
      | constantIndex o m fe => exact stepProjectedTyV2_remap baseTy (.constantIndex o m fe :: rest)
      | downcast v => exact stepProjectedTyV2_remap baseTy (.downcast v :: rest)
      | unsupported => exact stepProjectedTyV2_remap baseTy (.unsupported :: rest)

theorem placeStaticTyV2_remap {bodyLocals : List MirTy} {k : LocalId}
    {dst : Place} (hnm : placeMentionsLocalV2 k dst = false) :
    placeStaticTyV2 (removeAt k bodyLocals) (remapPlace k dst) =
      placeStaticTyV2 bodyLocals dst := by
  have hne : dst.localId ≠ k := place_localId_ne hnm
  dsimp [placeStaticTyV2]
  have hget := getElem?_removeAt_remap bodyLocals k dst.localId hne
  cases hpr : dst.projection with
  | nil =>
    dsimp [remapPlace]
    rw [hpr, hget]
    dsimp [List.map]
    cases MirSemantics.getElem? bodyLocals dst.localId <;> rfl
  | cons e rest =>
    cases e with
    | deref =>
      cases rest with
      | nil =>
        dsimp [remapPlace]
        rw [hpr, hget]
        dsimp [List.map, remapProjElem]
        cases MirSemantics.getElem? bodyLocals dst.localId with
        | none => rfl
        | some ty => cases ty <;> rfl
      | cons e2 r2 =>
        dsimp [remapPlace, List.map, remapProjElem]
        rw [hpr]
        dsimp [List.map, remapProjElem]
        have hp := placeProjectedTyV2_remap (bodyLocals := bodyLocals) hnm
        dsimp [remapPlace] at hp
        rw [hpr] at hp
        dsimp [List.map, remapProjElem] at hp
        cases MirSemantics.getElem? (removeAt k bodyLocals) (remapLocalId k dst.localId) <;>
        cases MirSemantics.getElem? bodyLocals dst.localId <;>
          first | exact hp | rfl
    | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
      have hp := placeProjectedTyV2_remap (bodyLocals := bodyLocals) hnm
      dsimp [remapPlace] at hp; dsimp [remapPlace]
      rw [hpr] at hp; rw [hpr]
      dsimp [List.map, remapProjElem] at hp; dsimp [List.map, remapProjElem]
      cases MirSemantics.getElem? (removeAt k bodyLocals) (remapLocalId k dst.localId) <;>
      cases MirSemantics.getElem? bodyLocals dst.localId <;>
        first | exact hp | rfl

theorem promoteLocalToMemory_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k lid : LocalId}
    (hslot : UnitSlotInv body k locals) (hne : lid ≠ k) :
    match promoteLocalToMemory body.locals locals mem lid,
          promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k lid) with
    | .ok (ty1, mp1, l1, m1), .ok (ty2, mp2, l2, m2) =>
      ty1 = ty2 ∧ mp1 = mp2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [promoteLocalToMemory]
  rw [getElem?_removeAt_remap body.locals k lid hne,
      getElem?_removeAt_remap locals k lid hne]
  cases MirSemantics.getElem? body.locals lid with
  | none => rfl
  | some localTy =>
    cases MirSemantics.getElem? locals lid with
    | none => rfl
    | some slot =>
      cases slot with
      | dead | partialTuple _ => rfl
      | indirect mplace =>
        dsimp
        cases isUnsizedTy localTy with
        | true => rfl
        | false => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
      | immediate optVal =>
        dsimp
        cases layoutOfTyV2 localTy with
        | none => rfl
        | some lay =>
          dsimp
          cases optVal with
          | none =>
            dsimp
            have hs := setElem?_removeAt_sim (v := .indirect (allocateStack mem lay).2) hslot hne
            cases h1 : MirSemantics.setElem? locals lid (.indirect (allocateStack mem lay).2) with
            | none =>
              cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (.indirect (allocateStack mem lay).2) with
              | none => rfl
              | some _ => rw [h1, h2] at hs; exact False.elim hs
            | some l1 =>
              cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (.indirect (allocateStack mem lay).2) with
              | none => rw [h1, h2] at hs; exact False.elim hs
              | some l2 => rw [h1, h2] at hs; exact ⟨rfl, rfl, hs.1, hs.2, rfl⟩
          | some v =>
            dsimp
            cases storeIndirectV2 (allocateStack mem lay).1 localTy (allocateStack mem lay).2 v with
            | error fk => rfl
            | ok mem2 =>
              dsimp
              have hs := setElem?_removeAt_sim (v := .indirect (allocateStack mem lay).2) hslot hne
              cases h1 : MirSemantics.setElem? locals lid (.indirect (allocateStack mem lay).2) with
              | none =>
                cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (.indirect (allocateStack mem lay).2) with
                | none => rfl
                | some _ => rw [h1, h2] at hs; exact False.elim hs
              | some l1 =>
                cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (.indirect (allocateStack mem lay).2) with
                | none => rw [h1, h2] at hs; exact False.elim hs
                | some l2 => rw [h1, h2] at hs; exact ⟨rfl, rfl, hs.1, hs.2, rfl⟩

theorem projsHaveDowncastV2_remap {k : LocalId} :
    ∀ (ps : List ProjectionElem),
      projsHaveDowncastV2 (ps.map (remapProjElem k)) = projsHaveDowncastV2 ps
  | [] => rfl
  | .downcast _ :: _ => rfl
  | .deref :: rest => projsHaveDowncastV2_remap rest
  | .field _ _ :: rest => projsHaveDowncastV2_remap rest
  | .index _ :: rest => projsHaveDowncastV2_remap rest
  | .constantIndex _ _ _ :: rest => projsHaveDowncastV2_remap rest
  | .unsupported :: rest => projsHaveDowncastV2_remap rest

theorem projectMemoryLayoutV2_remap {k : LocalId} :
    ∀ (ty : MirTy) (ps : List ProjectionElem),
      projectMemoryLayoutV2 ty (ps.map (remapProjElem k)) = projectMemoryLayoutV2 ty ps := by
  intro ty ps
  induction ps generalizing ty with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | deref | index _ | downcast _ | unsupported =>
      cases ty <;> rfl
    | constantIndex off minLen fromEnd =>
      cases ty with
      | array elem len =>
        dsimp [List.map, remapProjElem, projectMemoryLayoutV2]
        cases layoutOfTyV2 elem with
        | none => rfl
        | some elemLay =>
          dsimp
          cases constantIndexOffset len off minLen fromEnd with
          | error _ => rfl
          | ok idx =>
            dsimp
            rw [ih elem]
      | _ => rfl
    | field idx fTy =>
      cases ty with
      | struct_ l fs =>
        dsimp [List.map, remapProjElem, projectMemoryLayoutV2]
        cases MirSemantics.getElem? fs idx with
        | none => rfl
        | some elemTy =>
          cases MirSemantics.getElem? l.fieldOffsets idx with
          | none => rfl
          | some off =>
            dsimp
            cases (!MirTy.beq elemTy fTy) with
            | true => rfl
            | false =>
              dsimp
              rw [ih elemTy]
      | recAdt id defn =>
        dsimp [List.map, remapProjElem, projectMemoryLayoutV2]
        cases unfoldRecV2 id defn with
        | struct_ l fs =>
          dsimp
          cases MirSemantics.getElem? fs idx with
          | none => rfl
          | some elemTy =>
            cases MirSemantics.getElem? l.fieldOffsets idx with
            | none => rfl
            | some off =>
              dsimp
              cases (!MirTy.beq elemTy fTy) with
              | true => rfl
              | false =>
                dsimp
                rw [ih elemTy]
        | _ => rfl
      | tuple fs =>
        cases fs with
        | nil => rfl
        | cons t0 r0 =>
          cases t0 with
          | int w s =>
            cases r0 with
            | nil => rfl
            | cons t1 r1 =>
              cases t1 with
              | bool =>
                cases r1 with
                | nil =>
                  cases idx with
                  | zero =>
                    change (if !MirTy.beq (.int w s) fTy then .error .unsupported else
                        projectMemoryLayoutV2 (.int w s) (rest.map (remapProjElem k))) =
                      (if !MirTy.beq (.int w s) fTy then .error .unsupported else
                        projectMemoryLayoutV2 (.int w s) rest)
                    rw [ih (.int w s)]
                  | succ idx' =>
                    cases idx' with
                    | zero =>
                      change (if !MirTy.beq .bool fTy then Except.error FaultKind.unsupported else
                          match projectMemoryLayoutV2 .bool (rest.map (remapProjElem k)) with
                          | Except.error k => Except.error k
                          | Except.ok (leafTy, subOff) => Except.ok (leafTy, (intLayout w).size + subOff)) =
                        (if !MirTy.beq .bool fTy then Except.error FaultKind.unsupported else
                          match projectMemoryLayoutV2 .bool rest with
                          | Except.error k => Except.error k
                          | Except.ok (leafTy, subOff) => Except.ok (leafTy, (intLayout w).size + subOff))
                      rw [ih .bool]
                    | succ _ => rfl
                | cons _ _ => rfl
              | _ => rfl
          | _ => rfl
      | rangeTo inner =>
        cases inner with
        | int w s =>
          cases w with
          | isize =>
            cases s with
            | true => rfl
            | false =>
              cases idx with
              | zero =>
                change (if !MirTy.beq (.int .isize false) fTy then .error .unsupported else
                    projectMemoryLayoutV2 (.int .isize false) (rest.map (remapProjElem k))) =
                  (if !MirTy.beq (.int .isize false) fTy then .error .unsupported else
                    projectMemoryLayoutV2 (.int .isize false) rest)
                rw [ih (.int .isize false)]
              | succ _ => rfl
          | _ => rfl
        | _ => rfl
      | rangeFrom inner =>
        cases inner with
        | int w s =>
          cases w with
          | isize =>
            cases s with
            | true => rfl
            | false =>
              cases idx with
              | zero =>
                change (if !MirTy.beq (.int .isize false) fTy then .error .unsupported else
                    projectMemoryLayoutV2 (.int .isize false) (rest.map (remapProjElem k))) =
                  (if !MirTy.beq (.int .isize false) fTy then .error .unsupported else
                    projectMemoryLayoutV2 (.int .isize false) rest)
                rw [ih (.int .isize false)]
              | succ _ => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl

theorem projectMemoryPlaceV2_remap {k : LocalId} (mem : MemoryState) (aid : AllocId) :
    ∀ (ps : List ProjectionElem) (base : Nat) (ty : MirTy) (pre : List ProjectionElem),
      projectMemoryPlaceV2 mem aid base ty (pre.map (remapProjElem k))
          (ps.map (remapProjElem k)) =
        projectMemoryPlaceV2 mem aid base ty pre ps
  | [], base, ty, pre => by
    dsimp [List.map, projectMemoryPlaceV2]
    rw [projectMemoryLayoutV2_remap ty pre]
  | [.downcast vi], base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid [] base ty (pre ++ [.downcast vi])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .downcast vi :: .field fi fTy :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    rw [projectMemoryLayoutV2_remap ty pre]
    cases projectMemoryLayoutV2 ty pre with
    | error _ => rfl
    | ok pair =>
      cases pair with
      | mk eTy off =>
        cases eTy with
        | option inner =>
          cases (!Nat.beq vi 1 || !Nat.beq fi 0) with
          | true => rfl
          | false =>
            dsimp
            cases optionSomeOffsetV2 inner with
            | none => rfl
            | some someOff =>
              dsimp
              cases (!MirTy.beq inner fTy) with
              | true => rfl
              | false =>
                dsimp
                cases loadIndirectV2 mem (.option inner) ⟨aid, base + off⟩ with
                | error _ => rfl
                | ok opt =>
                  cases opt with
                  | none => rfl
                  | some v =>
                    cases v with
                    | optionVal ov =>
                      cases ov with
                      | none => rfl
                      | some _ =>
                        exact projectMemoryPlaceV2_remap (k := k) mem aid rest
                          (base + off + someOff) inner []
                    | _ => rfl
        | _ =>
          dsimp
          cases adtVariantPayloadV2 _ vi with
          | none => rfl
          | some pTy =>
            dsimp
            cases loadIndirectV2 mem _ ⟨aid, base + off⟩ with
            | error _ => rfl
            | ok opt =>
              cases opt with
              | none => rfl
              | some v =>
                cases v with
                | adtVal w _ =>
                  dsimp
                  cases (!Nat.beq w vi) with
                  | true => rfl
                  | false =>
                    exact projectMemoryPlaceV2_remap (k := k) mem aid rest
                      (base + off) pTy [.field fi fTy]
                | _ => rfl
  | .downcast vi :: .deref :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid (.deref :: rest) base ty (pre ++ [.downcast vi])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .downcast vi :: .index idx :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid (.index idx :: rest) base ty (pre ++ [.downcast vi])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .downcast vi :: .constantIndex a b c :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid (.constantIndex a b c :: rest) base ty (pre ++ [.downcast vi])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .downcast vi :: .downcast v2 :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid (.downcast v2 :: rest) base ty (pre ++ [.downcast vi])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .downcast vi :: .unsupported :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid (.unsupported :: rest) base ty (pre ++ [.downcast vi])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .deref :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid rest base ty (pre ++ [.deref])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .field fi fTy :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid rest base ty (pre ++ [.field fi fTy])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .index idx :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid rest base ty (pre ++ [.index idx])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .constantIndex a b c :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid rest base ty (pre ++ [.constantIndex a b c])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h
  | .unsupported :: rest, base, ty, pre => by
    dsimp [List.map, remapProjElem, projectMemoryPlaceV2]
    have h := projectMemoryPlaceV2_remap (k := k) mem aid rest base ty (pre ++ [.unsupported])
    rw [list_map_append] at h
    dsimp [List.map, remapProjElem] at h
    exact h


theorem moveLocalPlaceV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {place : Place}
    (hslot : UnitSlotInv body k locals)
    (hnm : placeMentionsLocalV2 k place = false) :
    match moveLocalPlaceV2 body.locals locals mem place,
          moveLocalPlaceV2 (removeAt k body.locals) (removeAt k locals) mem (remapPlace k place) with
    | .ok (ty1, ov1, l1, m1), .ok (ty2, ov2, l2, m2) =>
      ty1 = ty2 ∧ ov1 = ov2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  have hne : place.localId ≠ k := place_localId_ne hnm
  dsimp [moveLocalPlaceV2, remapPlace]
  have hpr := promoteLocalToMemory_remap (mem := mem) hslot hne
  cases hp1 : promoteLocalToMemory body.locals locals mem place.localId with
  | error _ =>
    cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k place.localId) with
    | error _ => rw [hp1, hp2] at hpr; exact hpr
    | ok _ => rw [hp1, hp2] at hpr; exact False.elim hpr
  | ok r1 =>
    cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k place.localId) with
    | error _ => rw [hp1, hp2] at hpr; exact False.elim hpr
    | ok r2 =>
      rw [hp1, hp2] at hpr
      cases r1 with
      | mk lt1 r1 =>
        cases r1 with
        | mk mp1 r1 =>
          cases r1 with
          | mk l1 m1 =>
            cases r2 with
            | mk lt2 r2 =>
              cases r2 with
              | mk mp2 r2 =>
                cases r2 with
                | mk l2 m2 =>
                  let ⟨hlt, hmp, hl, hsl, hm⟩ := hpr
                  subst hlt; subst hmp; subst hl; subst hm
                  dsimp
                  have hpm := projectMemoryPlaceV2_remap (k := k) m1 mp1.allocId place.projection mp1.offset lt1 []
                  dsimp [List.map] at hpm
                  rw [hpm]
                  cases projectMemoryPlaceV2 m1 mp1.allocId mp1.offset lt1 [] place.projection with
                  | error _ => rfl
                  | ok pair =>
                    cases pair with
                    | mk leafTy off =>
                      dsimp
                      cases loadIndirectV2 m1 leafTy ⟨mp1.allocId, off⟩ with
                      | error _ => rfl
                      | ok opt =>
                        cases opt with
                        | none => rfl
                        | some v =>
                          dsimp
                          rw [projsHaveDowncastV2_remap place.projection]
                          cases projsHaveDowncastV2 place.projection with
                          | true => exact ⟨rfl, rfl, rfl, hsl, rfl⟩
                          | false =>
                            dsimp
                            cases deinitIndirectV2 m1 leafTy ⟨mp1.allocId, off⟩ with
                            | error _ => rfl
                            | ok m2 => exact ⟨rfl, rfl, rfl, hsl, rfl⟩

theorem readDerefSliceV2_locals {locals locals' : List LocalSlot} {mem : MemoryState}
    {pt : MirTy} {slot : LocalSlot} {rest : List ProjectionElem} {body : Body} {k : LocalId}
    (hl : removeAt k locals = locals') (hslot : UnitSlotInv body k locals) :
    match readDerefSliceV2 locals mem pt slot rest,
          readDerefSliceV2 locals' mem pt slot rest with
    | .ok (ty1, ov1, l1, m1), .ok (ty2, ov2, l2, m2) =>
      ty1 = ty2 ∧ ov1 = ov2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [readDerefSliceV2]
  cases pt with
  | slice elem =>
    dsimp
    cases slot with
    | dead | partialTuple _ => rfl
    | immediate optVal =>
      dsimp
      cases optVal with
      | none => rfl
      | some v =>
        cases v with
        | slicePtr p len =>
          dsimp
          cases sliceElemAddrV2 mem elem p len.toNat rest with
          | error _ => rfl
          | ok res =>
            cases res with
            | mk leafTy res =>
              cases res with
              | mk aid off =>
                dsimp
                cases loadIndirectV2 mem leafTy ⟨aid, off⟩ with
                | error _ => rfl
                | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
        | _ => rfl
    | indirect mplace =>
      dsimp
      cases loadIndirectV2 mem (.rawPtr .shared (.slice elem)) mplace with
      | error _ => rfl
      | ok optVal =>
        cases optVal with
        | none => rfl
        | some v =>
          cases v with
          | slicePtr p len =>
            dsimp
            cases sliceElemAddrV2 mem elem p len.toNat rest with
            | error _ => rfl
            | ok res =>
              cases res with
              | mk leafTy res =>
                cases res with
                | mk aid off =>
                  dsimp
                  cases loadIndirectV2 mem leafTy ⟨aid, off⟩ with
                  | error _ => rfl
                  | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
          | _ => rfl
  | _ => rfl

theorem readDerefProjectedV2_locals {locals locals' : List LocalSlot} {mem : MemoryState}
    {isRef : Bool} {pt : MirTy} {slot : LocalSlot} {rest : List ProjectionElem}
    {body : Body} {k : LocalId}
    (hl : removeAt k locals = locals') (hslot : UnitSlotInv body k locals) :
    match readDerefProjectedV2 locals mem isRef pt slot rest,
          readDerefProjectedV2 locals' mem isRef pt slot rest with
    | .ok (ty1, ov1, l1, m1), .ok (ty2, ov2, l2, m2) =>
      ty1 = ty2 ∧ ov1 = ov2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [readDerefProjectedV2]
  cases isUnsizedTy pt with
  | true => exact readDerefSliceV2_locals hl hslot
  | false =>
    dsimp
    cases layoutOfTyV2 pt with
    | none => rfl
    | some ptLay =>
      dsimp
      cases slot with
      | dead | partialTuple _ => rfl
      | immediate optVal =>
        dsimp
        cases optVal with
        | none => rfl
        | some v =>
          cases v with
          | ptr pv =>
            dsimp
            cases projectMemoryLayoutV2 pt rest with
            | error fk =>
              dsimp
              cases pv.allocId with
              | none => rfl
              | some aid =>
                dsimp
                cases projectMemoryPlaceV2 mem aid pv.offsetBytes.toNat pt [] rest with
                | error _ => rfl
                | ok pair =>
                  cases pair with
                  | mk leafTy off =>
                    dsimp
                    cases layoutOfTyV2 leafTy with
                    | none => rfl
                    | some leafLay =>
                      cases findAllocation aid mem.allocations with
                      | none => rfl
                      | some a =>
                        dsimp
                        cases (!isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                            (isRef && (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                            (!isRef && Nat.blt 0 leafLay.size && !a.live) ||
                            !Nat.blt off (Nat.pow 2 64)) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases isRef with
                          | true =>
                            dsimp
                            cases loadIndirectV2 mem leafTy ⟨aid, off⟩ with
                            | error _ => rfl
                            | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
                          | false =>
                            dsimp
                            cases ((Nat.blt pv.offsetBytes.toNat off && !a.live) ||
                                (Nat.blt pv.offsetBytes.toNat off && !isInBounds a off leafLay.size)) with
                            | true => rfl
                            | false =>
                              dsimp
                              cases loadIndirectV2 mem leafTy ⟨aid, off⟩ with
                              | error _ => rfl
                              | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
            | ok pair =>
              cases pair with
              | mk leafTy subOff =>
                dsimp
                cases layoutOfTyV2 leafTy with
                | none => rfl
                | some leafLay =>
                  dsimp
                  cases pv.allocId with
                  | none =>
                    dsimp
                    let addr := pv.offsetBytes.toNat + subOff
                    let badBaseAlign := !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 ptLay.alignLog2)) 0
                    let badRefBase := isRef && (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 ptLay.size)
                    let badProjOffset := Nat.blt 0 subOff
                    let badLeaf := !Nat.blt addr (Nat.pow 2 64) || Nat.beq addr 0 || Nat.blt 0 leafLay.size
                    cases (badBaseAlign || badRefBase || badProjOffset || badLeaf) with
                    | true => rfl
                    | false =>
                      dsimp
                      cases decodeValV2 profileV2TargetEndian leafTy [] with
                      | error _ => rfl
                      | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
                  | some aid =>
                    dsimp
                    cases findAllocation aid mem.allocations with
                    | none => rfl
                    | some a =>
                      dsimp
                      cases (!isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                          (isRef && (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                          (!isRef && Nat.blt 0 leafLay.size && !a.live) ||
                          !Nat.blt (pv.offsetBytes.toNat + subOff) (Nat.pow 2 64)) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases isRef with
                        | true =>
                          dsimp
                          cases loadIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                          | error _ => rfl
                          | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
                        | false =>
                          dsimp
                          cases ((Nat.blt 0 subOff && !a.live) ||
                              (Nat.blt 0 subOff && !isInBounds a pv.offsetBytes.toNat (subOff + leafLay.size))) with
                          | true => rfl
                          | false =>
                            dsimp
                            cases loadIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                            | error _ => rfl
                            | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
          | _ => rfl
      | indirect mplace =>
        dsimp
        cases loadIndirectV2 mem (.rawPtr .shared pt) mplace with
        | error _ => rfl
        | ok optVal =>
          cases optVal with
          | none => rfl
          | some v =>
            cases v with
            | ptr pv =>
              dsimp
              cases projectMemoryLayoutV2 pt rest with
              | error fk =>
                dsimp
                cases pv.allocId with
                | none => rfl
                | some aid =>
                  dsimp
                  cases projectMemoryPlaceV2 mem aid pv.offsetBytes.toNat pt [] rest with
                  | error _ => rfl
                  | ok pair =>
                    cases pair with
                    | mk leafTy off =>
                      dsimp
                      cases layoutOfTyV2 leafTy with
                      | none => rfl
                      | some leafLay =>
                        cases findAllocation aid mem.allocations with
                        | none => rfl
                        | some a =>
                          dsimp
                          cases (!isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                              (isRef && (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                              (!isRef && Nat.blt 0 leafLay.size && !a.live) ||
                              !Nat.blt off (Nat.pow 2 64)) with
                          | true => rfl
                          | false =>
                            dsimp
                            cases isRef with
                            | true =>
                              dsimp
                              cases loadIndirectV2 mem leafTy ⟨aid, off⟩ with
                              | error _ => rfl
                              | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
                            | false =>
                              dsimp
                              cases ((Nat.blt pv.offsetBytes.toNat off && !a.live) ||
                                  (Nat.blt pv.offsetBytes.toNat off && !isInBounds a off leafLay.size)) with
                              | true => rfl
                              | false =>
                                dsimp
                                cases loadIndirectV2 mem leafTy ⟨aid, off⟩ with
                                | error _ => rfl
                                | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
              | ok pair =>
                cases pair with
                | mk leafTy subOff =>
                  dsimp
                  cases layoutOfTyV2 leafTy with
                  | none => rfl
                  | some leafLay =>
                    dsimp
                    cases pv.allocId with
                    | none =>
                      dsimp
                      let addr := pv.offsetBytes.toNat + subOff
                      let badBaseAlign := !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 ptLay.alignLog2)) 0
                      let badRefBase := isRef && (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 ptLay.size)
                      let badProjOffset := Nat.blt 0 subOff
                      let badLeaf := !Nat.blt addr (Nat.pow 2 64) || Nat.beq addr 0 || Nat.blt 0 leafLay.size
                      cases (badBaseAlign || badRefBase || badProjOffset || badLeaf) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases decodeValV2 profileV2TargetEndian leafTy [] with
                        | error _ => rfl
                        | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
                    | some aid =>
                      dsimp
                      cases findAllocation aid mem.allocations with
                      | none => rfl
                      | some a =>
                        dsimp
                        cases (!isAligned a pv.offsetBytes.toNat ptLay.alignLog2 ||
                            (isRef && (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size)) ||
                            (!isRef && Nat.blt 0 leafLay.size && !a.live) ||
                            !Nat.blt (pv.offsetBytes.toNat + subOff) (Nat.pow 2 64)) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases isRef with
                          | true =>
                            dsimp
                            cases loadIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                            | error _ => rfl
                            | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
                          | false =>
                            dsimp
                            cases ((Nat.blt 0 subOff && !a.live) ||
                                (Nat.blt 0 subOff && !isInBounds a pv.offsetBytes.toNat (subOff + leafLay.size))) with
                            | true => rfl
                            | false =>
                              dsimp
                              cases loadIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ with
                              | error _ => rfl
                              | ok ov => exact ⟨rfl, rfl, hl, hslot, rfl⟩
            | _ => rfl

theorem projsFieldOrDowncastV2_remap {k : LocalId} :
    ∀ (ps : List ProjectionElem),
      projsFieldOrDowncastV2 (ps.map (remapProjElem k)) = projsFieldOrDowncastV2 ps
  | [] => rfl
  | .field _ _ :: rest => projsFieldOrDowncastV2_remap rest
  | .downcast _ :: rest => projsFieldOrDowncastV2_remap rest
  | .deref :: _ => rfl
  | .index _ :: _ => rfl
  | .constantIndex _ _ _ :: _ => rfl
  | .unsupported :: _ => rfl

theorem projectValFieldV2_remap_of_fieldOrDowncast {k : LocalId} :
    ∀ (ps : List ProjectionElem),
      projsFieldOrDowncastV2 ps = true → ps.map (remapProjElem k) = ps
  | [], _ => rfl
  | .field _ _ :: rest, h => by
    dsimp [List.map, remapProjElem]
    rw [projectValFieldV2_remap_of_fieldOrDowncast rest h]
  | .downcast _ :: rest, h => by
    dsimp [List.map, remapProjElem]
    rw [projectValFieldV2_remap_of_fieldOrDowncast rest h]
  | .deref :: _, h => by cases h
  | .index _ :: _, h => by cases h
  | .constantIndex _ _ _ :: _, h => by cases h
  | .unsupported :: _, h => by cases h

theorem moveTuplePathV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {fs : List (Option Val)}
    {ts : List MirTy} {idx : Nat} {fTy : MirTy} {rest : List ProjectionElem}
    (hslot : UnitSlotInv body k locals) :
    match moveTuplePathV2 locals mem fs ts idx fTy rest,
          moveTuplePathV2 (removeAt k locals) mem fs ts idx fTy (rest.map (remapProjElem k)) with
    | .ok (ty1, ov1, l1, m1), .ok (ty2, ov2, l2, m2) =>
      ty1 = ty2 ∧ ov1 = ov2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [moveTuplePathV2]
  rw [projsFieldOrDowncastV2_remap rest, projsHaveDowncastV2_remap rest]
  cases hfod : projsFieldOrDowncastV2 rest with
  | false => rfl
  | true =>
    cases projsHaveDowncastV2 rest with
    | false => rfl
    | true =>
      rw [projectValFieldV2_remap_of_fieldOrDowncast rest hfod]
      cases MirSemantics.getElem? ts idx with
      | none => rfl
      | some elemTy =>
        cases MirSemantics.getElem? fs idx with
        | none => rfl
        | some ov =>
          cases ov with
          | none => rfl
          | some elemVal =>
            dsimp
            cases (!MirTy.beq elemTy fTy) with
            | true => rfl
            | false =>
              dsimp
              cases projectValFieldV2 elemTy elemVal rest with
              | error _ => rfl
              | ok pair => exact ⟨rfl, rfl, rfl, hslot, rfl⟩

private theorem readPlaceV2_remap_nonFieldDeref_body {body : Body}
    {locals : List LocalSlot} {mem : MemoryState} {k : LocalId}
    {lid : LocalId} {baseTy : MirTy} {slot : LocalSlot} {isMove : Bool}
    {projs1 projs2 : List ProjectionElem}
    (hslot : UnitSlotInv body k locals) (hne : lid ≠ k)
    (hres : resolveIndexProjsV2 (removeAt k body.locals) (removeAt k locals) mem projs2 =
      resolveIndexProjsV2 body.locals locals mem projs1) :
    match (match resolveIndexProjsV2 body.locals locals mem projs1 with
           | .error err => Except.error err
           | .ok projs =>
             match slot with
             | .dead | .immediate none => .error .undefined
             | .immediate (some v) =>
               match projectValFieldV2 baseTy v projs with
               | .error err => .error err
               | .ok (fty, fv) =>
                 if isMove then
                   if tyHasHeapHandleV2 baseTy then .ok (fty, some fv, locals, mem)
                   else
                     match MirSemantics.setElem? locals lid (liveUninitSlot baseTy) with
                     | some locals1 => .ok (fty, some fv, locals1, mem)
                     | none => .error .unsupported
                 else .ok (fty, some fv, locals, mem)
             | .indirect mplace =>
               match projectMemoryPlaceV2 mem mplace.allocId mplace.offset baseTy [] projs with
               | .error err => .error err
               | .ok (leafTy, off) =>
                 match loadIndirectV2 mem leafTy ⟨mplace.allocId, off⟩ with
                 | .error err => .error err
                 | .ok optVal => .ok (leafTy, optVal, locals, mem)
             | .partialTuple _ => .error .unsupported),
          (match resolveIndexProjsV2 (removeAt k body.locals) (removeAt k locals) mem projs2 with
           | .error err => Except.error err
           | .ok projs =>
             match slot with
             | .dead | .immediate none => .error .undefined
             | .immediate (some v) =>
               match projectValFieldV2 baseTy v projs with
               | .error err => .error err
               | .ok (fty, fv) =>
                 if isMove then
                   if tyHasHeapHandleV2 baseTy then .ok (fty, some fv, removeAt k locals, mem)
                   else
                     match MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (liveUninitSlot baseTy) with
                     | some locals1 => .ok (fty, some fv, locals1, mem)
                     | none => .error .unsupported
                 else .ok (fty, some fv, removeAt k locals, mem)
             | .indirect mplace =>
               match projectMemoryPlaceV2 mem mplace.allocId mplace.offset baseTy [] projs with
               | .error err => .error err
               | .ok (leafTy, off) =>
                 match loadIndirectV2 mem leafTy ⟨mplace.allocId, off⟩ with
                 | .error err => .error err
                 | .ok optVal => .ok (leafTy, optVal, removeAt k locals, mem)
             | .partialTuple _ => .error .unsupported) with
    | .ok (ty1, ov1, l1, m1), .ok (ty2, ov2, l2, m2) =>
      ty1 = ty2 ∧ ov1 = ov2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  rw [hres]
  cases resolveIndexProjsV2 body.locals locals mem projs1 with
  | error _ => rfl
  | ok projs =>
    dsimp
    cases slot with
    | dead | partialTuple _ => rfl
    | immediate ov =>
      cases ov with
      | none => rfl
      | some v =>
        dsimp
        cases projectValFieldV2 baseTy v projs with
        | error _ => rfl
        | ok pair =>
          dsimp
          cases isMove with
          | false => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
          | true =>
            dsimp
            cases tyHasHeapHandleV2 baseTy with
            | true => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
            | false =>
              dsimp
              have hs := setElem?_removeAt_sim (v := liveUninitSlot baseTy) hslot hne
              cases h1 : MirSemantics.setElem? locals lid (liveUninitSlot baseTy) with
              | none =>
                cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (liveUninitSlot baseTy) with
                | none => rfl
                | some _ => rw [h1, h2] at hs; exact False.elim hs
              | some l1 =>
                cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (liveUninitSlot baseTy) with
                | none => rw [h1, h2] at hs; exact False.elim hs
                | some l2 => rw [h1, h2] at hs; exact ⟨rfl, rfl, hs.1, hs.2, rfl⟩
    | indirect mplace =>
      dsimp
      cases projectMemoryPlaceV2 mem mplace.allocId mplace.offset baseTy [] projs with
      | error _ => rfl
      | ok pair =>
        cases pair with
        | mk leafTy off =>
          dsimp
          cases loadIndirectV2 mem leafTy ⟨mplace.allocId, off⟩ with
          | error _ => rfl
          | ok ov => exact ⟨rfl, rfl, rfl, hslot, rfl⟩

theorem readPlaceV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {isMove : Bool} {place : Place}
    (hslot : UnitSlotInv body k locals)
    (hnm : placeMentionsLocalV2 k place = false) :
    match readPlaceV2 body.locals locals mem isMove place,
          readPlaceV2 (removeAt k body.locals) (removeAt k locals) mem isMove (remapPlace k place) with
    | .ok (ty1, ov1, l1, m1), .ok (ty2, ov2, l2, m2) =>
      ty1 = ty2 ∧ ov1 = ov2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [placeMentionsLocalV2] at hnm
  cases hl : Nat.beq place.localId k with
  | true => rw [hl] at hnm; cases hnm
  | false =>
    rw [hl] at hnm
    have hne : place.localId ≠ k := (nat_beq_false_iff _ _).mp hl
    dsimp [readPlaceV2, remapPlace]
    rw [getElem?_removeAt_remap body.locals k place.localId hne,
        getElem?_removeAt_remap locals k place.localId hne]
    cases MirSemantics.getElem? body.locals place.localId with
    | none => rfl
    | some baseTy =>
      cases MirSemantics.getElem? locals place.localId with
      | none => rfl
      | some slot =>
        cases hpr : place.projection with
        | nil =>
          dsimp [List.map]
          cases slot with
          | dead => rfl
          | partialTuple _ =>
            dsimp
            cases (!isSupportedV2LocalTy baseTy) <;> rfl
          | immediate optVal =>
            dsimp
            cases (!isSupportedV2LocalTy baseTy) with
            | true => rfl
            | false =>
              dsimp
              cases isMove with
              | false => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
              | true =>
                dsimp
                have hs := setElem?_removeAt_sim (v := liveUninitSlot baseTy) hslot hne
                cases h1 : MirSemantics.setElem? locals place.localId (liveUninitSlot baseTy) with
                | none =>
                  cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k place.localId) (liveUninitSlot baseTy) with
                  | none => rfl
                  | some _ => rw [h1, h2] at hs; exact False.elim hs
                | some l1 =>
                  cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k place.localId) (liveUninitSlot baseTy) with
                  | none => rw [h1, h2] at hs; exact False.elim hs
                  | some l2 => rw [h1, h2] at hs; exact ⟨rfl, rfl, hs.1, hs.2, rfl⟩
          | indirect mplace =>
            dsimp
            cases (!isSupportedV2LocalTy baseTy) with
            | true => rfl
            | false =>
              dsimp
              cases loadIndirectV2 mem baseTy mplace with
              | error _ => rfl
              | ok optVal =>
                dsimp
                cases isMove with
                | false => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                | true =>
                  dsimp
                  cases deinitIndirectV2 mem baseTy mplace with
                  | error _ => rfl
                  | ok mem1 => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
        | cons e rest =>
          have hres_pr := resolveIndexProjsV2_remap (bodyLocals := body.locals) (locals := locals) (mem := mem)
            place.projection hnm
          rw [hpr] at hres_pr
          rw [hpr] at hnm
          dsimp [List.any] at hnm
          cases e with
          | deref =>
            dsimp [projElemMentionsLocalV2] at hnm
            dsimp [List.map, remapProjElem]
            cases isMove with
            | true => cases slot <;> rfl
            | false =>
              have hemp : (rest.map (remapProjElem k)).isEmpty = rest.isEmpty := by
                cases rest <;> rfl
              rw [hemp]
              cases rest.isEmpty with
              | false =>
                cases slot with
                | dead => rfl
                | immediate _ | indirect _ | partialTuple _ =>
                  dsimp
                  rw [resolveIndexProjsV2_remap rest hnm]
                  cases resolveIndexProjsV2 body.locals locals mem rest with
                  | error _ => rfl
                  | ok rest' =>
                    dsimp
                    cases baseTy with
                    | ref _ pt => exact readDerefProjectedV2_locals rfl hslot
                    | rawPtr _ pt => exact readDerefProjectedV2_locals rfl hslot
                    | _ => rfl
              | true =>
                cases slot with
                | dead => rfl
                | partialTuple _ =>
                  dsimp
                  cases baseTy with
                  | ref _ pt | rawPtr _ pt =>
                    dsimp
                    cases isUnsizedTy pt with
                    | true => rfl
                    | false => dsimp; cases layoutOfTyV2 pt <;> rfl
                  | _ => rfl
                | immediate optVal =>
                  dsimp
                  cases baseTy with
                  | ref _ pt | rawPtr _ pt =>
                    dsimp
                    cases isUnsizedTy pt with
                    | true => rfl
                    | false =>
                      dsimp
                      cases layoutOfTyV2 pt with
                      | none => rfl
                      | some lay =>
                        dsimp
                        cases optVal with
                        | none => rfl
                        | some v =>
                          cases v with
                          | ptr pv =>
                            dsimp
                            cases pv.allocId with
                            | none =>
                              dsimp
                              cases (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
                                  !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0) with
                              | true => rfl
                              | false =>
                                dsimp
                                cases decodeValV2 profileV2TargetEndian pt [] with
                                | error _ => rfl
                                | ok ov => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                            | some aid =>
                              dsimp
                              cases loadIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ with
                              | error _ => rfl
                              | ok ov =>
                                dsimp
                                cases pt with
                                | ref _ _ =>
                                  cases ov with
                                  | none => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                                  | some rv =>
                                    dsimp
                                    cases (!refsValidInMem mem _ rv) with
                                    | true => rfl
                                    | false => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                                | _ => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                          | _ => rfl
                  | _ => rfl
                | indirect mplace =>
                  dsimp
                  cases baseTy with
                  | ref _ pt | rawPtr _ pt =>
                    dsimp
                    cases isUnsizedTy pt with
                    | true => rfl
                    | false =>
                      dsimp
                      cases layoutOfTyV2 pt with
                      | none => rfl
                      | some lay =>
                        dsimp
                        cases loadIndirectV2 mem _ mplace with
                        | error _ => rfl
                        | ok optVal =>
                          cases optVal with
                          | none => rfl
                          | some v =>
                            cases v with
                            | ptr pv =>
                              dsimp
                              cases pv.allocId with
                              | none =>
                                dsimp
                                cases (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
                                    !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  cases decodeValV2 profileV2TargetEndian pt [] with
                                  | error _ => rfl
                                  | ok ov => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                              | some aid =>
                                dsimp
                                cases loadIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ with
                                | error _ => rfl
                                | ok ov =>
                                  dsimp
                                  cases pt with
                                  | ref _ _ =>
                                    cases ov with
                                    | none => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                                    | some rv =>
                                      dsimp
                                      cases (!refsValidInMem mem _ rv) with
                                      | true => rfl
                                      | false => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                                  | _ => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                            | _ => rfl
                  | _ => rfl
          | field idx fTy =>
            dsimp [projElemMentionsLocalV2] at hnm
            dsimp [List.map, remapProjElem]
            have hnm_full : placeMentionsLocalV2 k place = false := by
              dsimp [placeMentionsLocalV2]; rw [hl, hpr]; exact hnm
            cases isMove with
            | true =>
              dsimp
              have hemp : (rest.map (remapProjElem k)).isEmpty = rest.isEmpty := by
                cases rest <;> rfl
              rw [hemp]
              cases rest.isEmpty with
              | false =>
                dsimp
                cases slot with
                | dead => rfl
                | immediate ov =>
                  dsimp
                  cases ov with
                  | none => rfl
                  | some v =>
                    dsimp [tupleSlotFields?]
                    cases baseTy with
                    | tuple ts =>
                      cases v with
                      | tuple vs => exact moveTuplePathV2_remap hslot
                      | _ =>
                        dsimp only [tupleSlotFields?]
                        have hm := moveLocalPlaceV2_remap (mem := mem) hslot hnm_full
                        dsimp only [remapPlace] at hm
                        rw [hpr] at hm
                        exact hm
                    | _ =>
                      dsimp only [tupleSlotFields?]
                      have hm := moveLocalPlaceV2_remap (mem := mem) hslot hnm_full
                      dsimp only [remapPlace] at hm
                      rw [hpr] at hm
                      exact hm
                | partialTuple fs =>
                  dsimp [tupleSlotFields?]
                  cases baseTy with
                  | tuple ts => exact moveTuplePathV2_remap hslot
                  | _ =>
                    dsimp only [tupleSlotFields?]
                    have hm := moveLocalPlaceV2_remap (mem := mem) hslot hnm_full
                    dsimp only [remapPlace] at hm
                    rw [hpr] at hm
                    exact hm
                | indirect _ =>
                  dsimp [tupleSlotFields?]
                  have hm := moveLocalPlaceV2_remap (mem := mem) hslot hnm_full
                  dsimp only [remapPlace] at hm
                  rw [hpr] at hm
                  cases baseTy <;> exact hm
              | true =>
                dsimp
                cases slot with
                | dead => rfl
                | immediate ov =>
                  dsimp
                  cases ov with
                  | none => rfl
                  | some v =>
                    dsimp [tupleSlotFields?]
                    cases baseTy with
                    | tuple ts =>
                      cases v with
                      | tuple vs =>
                        dsimp [tupleSlotFields?]
                        cases MirSemantics.getElem? ts idx with
                        | none => rfl
                        | some elemTy =>
                          cases MirSemantics.getElem? (vs.map some) idx with
                          | none => rfl
                          | some fv =>
                            cases fv with
                            | none => rfl
                            | some elemVal =>
                              dsimp
                              cases (!MirTy.beq elemTy fTy) with
                              | true => rfl
                              | false =>
                                dsimp
                                let movedVal : Option Val :=
                                  match liveUninitSlot elemTy with
                                  | .immediate mv => mv
                                  | _ => none
                                cases MirSemantics.setElem? (vs.map some) idx movedVal with
                                | none => rfl
                                | some fs' =>
                                  dsimp
                                  let slot' : LocalSlot :=
                                    if fs'.all Option.isNone then .immediate none
                                    else .partialTuple fs'
                                  have hs := setElem?_removeAt_sim (v := slot') hslot hne
                                  cases h1 : MirSemantics.setElem? locals place.localId slot' with
                                  | none =>
                                    cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k place.localId) slot' with
                                    | none => rfl
                                    | some _ => rw [h1, h2] at hs; exact False.elim hs
                                  | some l1 =>
                                    cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k place.localId) slot' with
                                    | none => rw [h1, h2] at hs; exact False.elim hs
                                    | some l2 => rw [h1, h2] at hs; exact ⟨rfl, rfl, hs.1, hs.2, rfl⟩
                      | _ =>
                        dsimp only [tupleSlotFields?]
                        have hm := moveLocalPlaceV2_remap (mem := mem) hslot hnm_full
                        dsimp only [remapPlace] at hm
                        rw [hpr] at hm
                        exact hm
                    | _ =>
                      dsimp only [tupleSlotFields?]
                      have hm := moveLocalPlaceV2_remap (mem := mem) hslot hnm_full
                      dsimp only [remapPlace] at hm
                      rw [hpr] at hm
                      exact hm
                | partialTuple fs =>
                  dsimp [tupleSlotFields?]
                  cases baseTy with
                  | tuple ts =>
                    dsimp [tupleSlotFields?]
                    cases MirSemantics.getElem? ts idx with
                    | none => rfl
                    | some elemTy =>
                      cases MirSemantics.getElem? fs idx with
                      | none => rfl
                      | some fv =>
                        cases fv with
                        | none => rfl
                        | some elemVal =>
                          dsimp
                          cases (!MirTy.beq elemTy fTy) with
                          | true => rfl
                          | false =>
                            dsimp
                            let movedVal : Option Val :=
                              match liveUninitSlot elemTy with
                              | .immediate mv => mv
                              | _ => none
                            cases MirSemantics.setElem? fs idx movedVal with
                            | none => rfl
                            | some fs' =>
                              dsimp
                              let slot' : LocalSlot :=
                                if fs'.all Option.isNone then .immediate none
                                else .partialTuple fs'
                              have hs := setElem?_removeAt_sim (v := slot') hslot hne
                              cases h1 : MirSemantics.setElem? locals place.localId slot' with
                              | none =>
                                cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k place.localId) slot' with
                                | none => rfl
                                | some _ => rw [h1, h2] at hs; exact False.elim hs
                              | some l1 =>
                                cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k place.localId) slot' with
                                | none => rw [h1, h2] at hs; exact False.elim hs
                                | some l2 => rw [h1, h2] at hs; exact ⟨rfl, rfl, hs.1, hs.2, rfl⟩
                  | _ =>
                    dsimp only [tupleSlotFields?]
                    have hm := moveLocalPlaceV2_remap (mem := mem) hslot hnm_full
                    dsimp only [remapPlace] at hm
                    rw [hpr] at hm
                    exact hm
                | indirect _ =>
                  dsimp [tupleSlotFields?]
                  have hm := moveLocalPlaceV2_remap (mem := mem) hslot hnm_full
                  dsimp only [remapPlace] at hm
                  rw [hpr] at hm
                  cases baseTy <;> exact hm
            | false =>
              dsimp
              cases slot with
              | dead => rfl
              | immediate ov =>
                dsimp
                have hres := resolveIndexProjsV2_remap (bodyLocals := body.locals) (locals := locals) (mem := mem)
                  (.field idx fTy :: rest) hnm
                dsimp [List.map, remapProjElem] at hres
                rw [hres]
                cases resolveIndexProjsV2 body.locals locals mem (.field idx fTy :: rest) with
                | error _ => rfl
                | ok projs =>
                  dsimp
                  cases ov with
                  | none => rfl
                  | some v =>
                    dsimp
                    cases projectValFieldV2 baseTy v projs with
                    | error _ => rfl
                    | ok pair => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
              | indirect mplace =>
                dsimp
                have hres := resolveIndexProjsV2_remap (bodyLocals := body.locals) (locals := locals) (mem := mem)
                  (.field idx fTy :: rest) hnm
                dsimp [List.map, remapProjElem] at hres
                rw [hres]
                cases resolveIndexProjsV2 body.locals locals mem (.field idx fTy :: rest) with
                | error _ => rfl
                | ok projs =>
                  dsimp
                  cases projectMemoryPlaceV2 mem mplace.allocId mplace.offset baseTy [] projs with
                  | error _ => rfl
                  | ok pair =>
                    cases pair with
                    | mk leafTy off =>
                      dsimp
                      cases loadIndirectV2 mem leafTy ⟨mplace.allocId, off⟩ with
                      | error _ => rfl
                      | ok ov => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
              | partialTuple fs =>
                dsimp
                have hres := resolveIndexProjsV2_remap (bodyLocals := body.locals) (locals := locals) (mem := mem)
                  (.field idx fTy :: rest) hnm
                dsimp [List.map, remapProjElem] at hres
                rw [hres]
                cases resolveIndexProjsV2 body.locals locals mem (.field idx fTy :: rest) with
                | error _ => rfl
                | ok projs =>
                  dsimp
                  cases rest with
                  | cons _ _ => rfl
                  | nil =>
                    dsimp [List.map, List.isEmpty, Bool.not]
                    cases baseTy with
                    | tuple ts =>
                      dsimp
                      cases MirSemantics.getElem? ts idx with
                      | none => rfl
                      | some elemTy =>
                        cases MirSemantics.getElem? fs idx with
                        | none => rfl
                        | some fv =>
                          cases fv with
                          | none => rfl
                          | some elemVal =>
                            dsimp
                            cases MirTy.beq elemTy fTy with
                            | false => rfl
                            | true => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
                    | _ => rfl
          | constantIndex _ _ _ | index _ =>
            dsimp [List.map, remapProjElem] at hres_pr; dsimp [List.map, remapProjElem]
            cases slot with
            | dead => rfl
            | partialTuple fs =>
              cases isMove with
              | true => cases baseTy <;> rfl
              | false =>
                exact readPlaceV2_remap_nonFieldDeref_body (baseTy := baseTy) (slot := .partialTuple fs) (isMove := false) hslot hne hres_pr
            | indirect mp =>
              cases isMove with
              | true => cases baseTy <;> rfl
              | false =>
                exact readPlaceV2_remap_nonFieldDeref_body (baseTy := baseTy) (slot := .indirect mp) (isMove := false) hslot hne hres_pr
            | immediate ov =>
              cases isMove with
              | true => cases baseTy <;> rfl
              | false =>
                cases ov with
                | none => exact readPlaceV2_remap_nonFieldDeref_body (baseTy := baseTy) (slot := .immediate none) (isMove := false) hslot hne hres_pr
                | some v => exact readPlaceV2_remap_nonFieldDeref_body (baseTy := baseTy) (slot := .immediate (some v)) (isMove := false) hslot hne hres_pr
          | downcast dv =>
            dsimp [List.map, remapProjElem] at hres_pr; dsimp [List.map, remapProjElem]
            cases slot with
            | dead => rfl
            | partialTuple fs =>
              cases isMove with
              | false =>
                exact readPlaceV2_remap_nonFieldDeref_body (baseTy := baseTy) (slot := .partialTuple fs) (isMove := false) hslot hne hres_pr
              | true =>
                cases baseTy with
                | option _ =>
                  cases dv with
                  | zero => rfl
                  | succ dv' =>
                    cases dv' with
                    | succ _ => rfl
                    | zero =>
                      cases rest with
                      | nil => rfl
                      | cons e2 r2 =>
                        cases e2 with
                        | field fi _ => cases fi <;> cases r2 <;> rfl
                        | _ => rfl
                | adtEnum _ _ =>
                  cases rest with
                  | nil => rfl
                  | cons e2 r2 =>
                    cases e2 with
                    | field fi _ => cases fi <;> cases r2 <;> rfl
                    | _ => rfl
                | _ => rfl
            | indirect mp =>
              cases isMove with
              | false =>
                exact readPlaceV2_remap_nonFieldDeref_body (baseTy := baseTy) (slot := .indirect mp) (isMove := false) hslot hne hres_pr
              | true =>
                cases baseTy with
                | option _ =>
                  cases dv with
                  | zero => rfl
                  | succ dv' =>
                    cases dv' with
                    | succ _ => rfl
                    | zero =>
                      cases rest with
                      | nil => rfl
                      | cons e2 r2 =>
                        cases e2 with
                        | field fi _ => cases fi <;> cases r2 <;> rfl
                        | _ => rfl
                | adtEnum _ _ =>
                  cases rest with
                  | nil => rfl
                  | cons e2 r2 =>
                    cases e2 with
                    | field fi _ => cases fi <;> cases r2 <;> rfl
                    | _ => rfl
                | _ => rfl
            | immediate ov =>
              cases isMove with
              | false =>
                cases ov with
                | none => exact readPlaceV2_remap_nonFieldDeref_body (baseTy := baseTy) (slot := .immediate none) (isMove := false) hslot hne hres_pr
                | some v => exact readPlaceV2_remap_nonFieldDeref_body (baseTy := baseTy) (slot := .immediate (some v)) (isMove := false) hslot hne hres_pr
              | true =>
                cases baseTy with
                | option inner =>
                  cases dv with
                  | zero => rfl
                  | succ dv' =>
                    cases dv' with
                    | succ _ => rfl
                    | zero =>
                      cases rest with
                      | nil => rfl
                      | cons e2 r2 =>
                        cases e2 with
                        | field fi _ =>
                          cases fi with
                          | succ _ => rfl
                          | zero =>
                            cases r2 with
                            | cons _ _ => rfl
                            | nil =>
                              dsimp [List.map, remapProjElem] at hres_pr; dsimp [List.map, remapProjElem]
                              cases ov with
                              | none => exact readPlaceV2_remap_nonFieldDeref_body (baseTy := .option inner) (slot := .immediate none) (isMove := true) hslot hne hres_pr
                              | some v => exact readPlaceV2_remap_nonFieldDeref_body (baseTy := .option inner) (slot := .immediate (some v)) (isMove := true) hslot hne hres_pr
                        | _ => rfl
                | adtEnum lay vs =>
                  cases rest with
                  | nil => rfl
                  | cons e2 r2 =>
                    cases e2 with
                    | field fi _ =>
                      cases fi with
                      | succ _ => rfl
                      | zero =>
                        cases r2 with
                        | cons _ _ => rfl
                        | nil =>
                          dsimp [List.map, remapProjElem] at hres_pr; dsimp [List.map, remapProjElem]
                          change match (if !(if tyHasHeapHandleV2 (.adtEnum lay vs) then false
                                             else match MirSemantics.getElem? vs dv with
                                                  | some (.struct_ _ [_]) => true | _ => false) then
                                          Except.error FaultKind.unsupported
                                        else
                                          match resolveIndexProjsV2 body.locals locals mem [.downcast dv, .field 0 _] with
                                          | .error err => Except.error err
                                          | .ok projs =>
                                            match LocalSlot.immediate ov with
                                            | .dead | .immediate none => Except.error FaultKind.undefined
                                            | .partialTuple _ => Except.error FaultKind.unsupported
                                            | .immediate (some v) =>
                                              match projectValFieldV2 (.adtEnum lay vs) v projs with
                                              | .error err => Except.error err
                                              | .ok (fty, fv) =>
                                                if tyHasHeapHandleV2 (.adtEnum lay vs) then
                                                  Except.ok (fty, some fv, locals, mem)
                                                else
                                                  match MirSemantics.setElem? locals place.localId (liveUninitSlot (.adtEnum lay vs)) with
                                                  | some locals1 => Except.ok (fty, some fv, locals1, mem)
                                                  | none => Except.error FaultKind.unsupported
                                            | .indirect mplace =>
                                              match projectMemoryPlaceV2 mem mplace.allocId mplace.offset (.adtEnum lay vs) [] projs with
                                              | .error err => Except.error err
                                              | .ok (leafTy, off) =>
                                                match loadIndirectV2 mem leafTy ⟨mplace.allocId, off⟩ with
                                                | .error err => Except.error err
                                                | .ok optVal => Except.ok (leafTy, optVal, locals, mem)),
                                       (if !(if tyHasHeapHandleV2 (.adtEnum lay vs) then false
                                             else match MirSemantics.getElem? vs dv with
                                                  | some (.struct_ _ [_]) => true | _ => false) then
                                          Except.error FaultKind.unsupported
                                        else
                                          match resolveIndexProjsV2 (removeAt k body.locals) (removeAt k locals) mem [.downcast dv, .field 0 _] with
                                          | .error err => Except.error err
                                          | .ok projs =>
                                            match LocalSlot.immediate ov with
                                            | .dead | .immediate none => Except.error FaultKind.undefined
                                            | .partialTuple _ => Except.error FaultKind.unsupported
                                            | .immediate (some v) =>
                                              match projectValFieldV2 (.adtEnum lay vs) v projs with
                                              | .error err => Except.error err
                                              | .ok (fty, fv) =>
                                                if tyHasHeapHandleV2 (.adtEnum lay vs) then
                                                  Except.ok (fty, some fv, removeAt k locals, mem)
                                                else
                                                  match MirSemantics.setElem? (removeAt k locals) (remapLocalId k place.localId) (liveUninitSlot (.adtEnum lay vs)) with
                                                  | some locals1 => Except.ok (fty, some fv, locals1, mem)
                                                  | none => Except.error FaultKind.unsupported
                                            | .indirect mplace =>
                                              match projectMemoryPlaceV2 mem mplace.allocId mplace.offset (.adtEnum lay vs) [] projs with
                                              | .error err => Except.error err
                                              | .ok (leafTy, off) =>
                                                match loadIndirectV2 mem leafTy ⟨mplace.allocId, off⟩ with
                                                | .error err => Except.error err
                                                | .ok optVal => Except.ok (leafTy, optVal, removeAt k locals, mem)) with
                                 | .ok (ty1, ov1, l1, m1), .ok (ty2, ov2, l2, m2) =>
                                   ty1 = ty2 ∧ ov1 = ov2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
                                 | .error f1, .error f2 => f1 = f2
                                 | _, _ => False
                          cases hhh : tyHasHeapHandleV2 (.adtEnum lay vs) with
                          | true => rfl
                          | false =>
                            dsimp
                            cases MirSemantics.getElem? vs dv with
                            | none => rfl
                            | some vt =>
                              cases vt with
                              | struct_ _ fts =>
                                cases fts with
                                | nil => rfl
                                | cons _ fts' =>
                                  cases fts' with
                                  | cons _ _ => rfl
                                  | nil =>
                                    dsimp
                                    cases ov with
                                    | none =>
                                      rw [hres_pr]
                                      cases resolveIndexProjsV2 body.locals locals mem [.downcast dv, .field 0 _] <;> rfl
                                    | some v =>
                                      rw [hres_pr]
                                      cases resolveIndexProjsV2 body.locals locals mem [.downcast dv, .field 0 _] with
                                      | error _ => rfl
                                      | ok projs =>
                                        dsimp
                                        cases projectValFieldV2 (.adtEnum lay vs) v projs with
                                        | error _ => rfl
                                        | ok pair =>
                                          dsimp
                                          have hs := setElem?_removeAt_sim (v := liveUninitSlot (.adtEnum lay vs)) hslot hne
                                          cases h1 : MirSemantics.setElem? locals place.localId (liveUninitSlot (.adtEnum lay vs)) with
                                          | none =>
                                            cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k place.localId) (liveUninitSlot (.adtEnum lay vs)) with
                                            | none => rfl
                                            | some _ => rw [h1, h2] at hs; exact False.elim hs
                                          | some l1 =>
                                            cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k place.localId) (liveUninitSlot (.adtEnum lay vs)) with
                                            | none => rw [h1, h2] at hs; exact False.elim hs
                                            | some l2 => rw [h1, h2] at hs; exact ⟨rfl, rfl, hs.1, hs.2, rfl⟩
                              | _ => rfl
                    | _ => rfl
                | _ => rfl
          | unsupported => cases slot <;> rfl

theorem evalRodataRefConstV2_locals {body : Body} {locals locals' : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {ty : MirTy} {bytes : List RodataByte}
    {alignLog2 offsetBytes : Nat} {sliceLen : Option Nat}
    (hl : removeAt k locals = locals') (hslot : UnitSlotInv body k locals) :
    match evalRodataRefConstV2 ty bytes alignLog2 offsetBytes sliceLen locals mem,
          evalRodataRefConstV2 ty bytes alignLog2 offsetBytes sliceLen locals' mem with
    | .ok (ty1, ov1, l1, m1), .ok (ty2, ov2, l2, m2) =>
      ty1 = ty2 ∧ ov1 = ov2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [evalRodataRefConstV2]
  cases (!Nat.blt bytes.length isizeMaxBytes || !Nat.ble alignLog2 29 ||
      !Nat.blt offsetBytes (Nat.pow 2 64)) with
  | true => rfl
  | false =>
    dsimp
    cases ty with
    | ref reqMut pt =>
      cases pt with
      | slice elem =>
        cases sliceLen with
        | none => rfl
        | some len =>
          dsimp
          cases (!Nat.blt len (Nat.pow 2 64)) with
          | true => rfl
          | false =>
            dsimp
            cases Mutability.beq reqMut .mut with
            | true => rfl
            | false =>
              dsimp
              cases refValidInMem _ .shared (.slice elem) _ with
              | error _ => rfl
              | ok _ => exact ⟨rfl, rfl, hl, hslot, rfl⟩
      | str =>
        cases sliceLen with
        | none => rfl
        | some len =>
          dsimp
          cases (!Nat.blt len (Nat.pow 2 64)) with
          | true => rfl
          | false =>
            dsimp
            cases Mutability.beq reqMut .mut with
            | true => rfl
            | false =>
              dsimp
              cases refValidInMem _ .shared .str _ with
              | error _ => rfl
              | ok _ =>
                dsimp
                cases (!strSliceUtf8InMem _ _ _) with
                | true => rfl
                | false => exact ⟨rfl, rfl, hl, hslot, rfl⟩
      | _ =>
        cases sliceLen with
        | some _ => rfl
        | none =>
          dsimp
          cases (isUnsizedTy _ || !rodataPointeeOkV2 _ _ offsetBytes) with
          | true => rfl
          | false =>
            dsimp
            cases Mutability.beq reqMut .mut with
            | true => rfl
            | false =>
              dsimp
              cases refValidInMem _ .shared _ _ with
              | error _ => rfl
              | ok _ => exact ⟨rfl, rfl, hl, hslot, rfl⟩
    | rawPtr reqMut pt =>
      cases pt with
      | slice elem =>
        cases sliceLen with
        | none => rfl
        | some len =>
          dsimp
          cases (!Nat.blt len (Nat.pow 2 64)) with
          | true => rfl
          | false =>
            dsimp
            cases Mutability.beq reqMut .mut with
            | true => rfl
            | false => exact ⟨rfl, rfl, hl, hslot, rfl⟩
      | _ =>
        cases sliceLen with
        | some _ => rfl
        | none =>
          dsimp
          cases (isUnsizedTy _ || !isSupportedV2DataTy _) with
          | true => rfl
          | false =>
            dsimp
            cases Mutability.beq reqMut .mut with
            | true => rfl
            | false => exact ⟨rfl, rfl, hl, hslot, rfl⟩
    | _ => rfl

theorem evalOperandToSlotV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {opnd : Operand}
    (hslot : UnitSlotInv body k locals)
    (hnm : operandMentionsLocalV2 k opnd = false) :
    match evalOperandToSlotV2 body.locals locals mem opnd,
          evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
    | .ok (ty1, ov1, l1, m1), .ok (ty2, ov2, l2, m2) =>
      ty1 = ty2 ∧ ov1 = ov2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  cases opnd with
  | copy p => exact readPlaceV2_remap hslot hnm
  | move p => exact readPlaceV2_remap hslot hnm
  | constant c =>
    dsimp [evalOperandToSlotV2, remapOperand]
    cases c.lit with
    | scalar _ =>
      cases evalConstLit c.ty _ with
      | error _ => rfl
      | ok _ => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
    | zeroSized =>
      cases c.ty with
      | struct_ _ _ | adtEnum _ _ =>
        dsimp
        cases decodeValV2 profileV2TargetEndian _ [] with
        | error _ => rfl
        | ok ov =>
          cases ov with
          | none => rfl
          | some _ => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
      | _ =>
        dsimp
        cases evalConstLit _ .zeroSized with
        | error _ => rfl
        | ok _ => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
    | rodataBytes bytes =>
      dsimp
      cases (!isSupportedV2DataTy c.ty && !rodataAdtVariantDataOkV2 c.ty (bytes.map rodataByteToAllocByte)) with
      | true => rfl
      | false =>
        dsimp
        cases decodeValV2 profileV2TargetEndian c.ty (bytes.map rodataByteToAllocByte) with
        | error _ => rfl
        | ok ov =>
          cases ov with
          | none => rfl
          | some _ => exact ⟨rfl, rfl, rfl, hslot, rfl⟩
    | rodataRef bytes alignLog2 offsetBytes sliceLen =>
      exact evalRodataRefConstV2_locals rfl hslot

theorem evalPrimitiveOperandV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {opnd : Operand}
    (hslot : UnitSlotInv body k locals)
    (hnm : operandMentionsLocalV2 k opnd = false) :
    match evalPrimitiveOperandV2 body.locals locals mem opnd,
          evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [evalPrimitiveOperandV2]
  have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
  cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
  | error _ =>
    cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
    | error _ => rw [h1, h2] at ho; exact ho
    | ok _ => rw [h1, h2] at ho; exact False.elim ho
  | ok r1 =>
    cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
    | error _ => rw [h1, h2] at ho; exact False.elim ho
    | ok r2 =>
      rw [h1, h2] at ho
      cases r1 with
      | mk ty1 r1 =>
        cases r1 with
        | mk ov1 r1 =>
          cases r1 with
          | mk l1 m1 =>
            cases r2 with
            | mk ty2 r2 =>
              cases r2 with
              | mk ov2 r2 =>
                cases r2 with
                | mk l2 m2 =>
                  let ⟨hty, hov, hl, hsl, hm⟩ := ho
                  subst hty; subst hov; subst hl; subst hm
                  dsimp
                  cases (!isPrimitiveReadableTy ty1) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases ov1 with
                    | none => rfl
                    | some v => exact ⟨rfl, rfl, hsl, rfl⟩

theorem evalArgOperandsV2_remap {body : Body} {k : LocalId} :
    ∀ (args : List Operand) (locals : List LocalSlot) (mem : MemoryState),
      UnitSlotInv body k locals →
      operandListMentionsLocalV2 k args = false →
      match evalArgOperandsV2 body.locals locals mem args,
            evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (args.map (remapOperand k)) with
      | .ok (vs1, l1, m1), .ok (vs2, l2, m2) =>
        vs1 = vs2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
      | .error f1, .error f2 => f1 = f2
      | _, _ => False
  | [], locals, mem, hslot, _ => ⟨rfl, rfl, hslot, rfl⟩
  | opnd :: rest, locals, mem, hslot, hnm => by
    dsimp [operandListMentionsLocalV2] at hnm
    cases ho_nm : operandMentionsLocalV2 k opnd with
    | true => rw [ho_nm] at hnm; cases hnm
    | false =>
      rw [ho_nm] at hnm
      dsimp [evalArgOperandsV2, List.map]
      have ho := evalOperandToSlotV2_remap (mem := mem) hslot ho_nm
      cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
      | error _ =>
        cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact ho
        | ok _ => rw [h1, h2] at ho; exact False.elim ho
      | ok r1 =>
        cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r2 =>
          rw [h1, h2] at ho
          cases r1 with
          | mk ty1 r1 =>
            cases r1 with
            | mk ov1 r1 =>
              cases r1 with
              | mk l1 m1 =>
                cases r2 with
                | mk ty2 r2 =>
                  cases r2 with
                  | mk ov2 r2 =>
                    cases r2 with
                    | mk l2 m2 =>
                      let ⟨hty, hov, hl, hsl, hm⟩ := ho
                      subst hty; subst hov; subst hl; subst hm
                      cases ov1 with
                      | none => rfl
                      | some v =>
                        dsimp
                        have ihr := evalArgOperandsV2_remap rest l1 m1 hsl hnm
                        cases hr1 : evalArgOperandsV2 body.locals l1 m1 rest with
                        | error _ =>
                          cases hr2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k l1) m1 (rest.map (remapOperand k)) with
                          | error _ => rw [hr1, hr2] at ihr; exact ihr
                          | ok _ => rw [hr1, hr2] at ihr; exact False.elim ihr
                        | ok p1 =>
                          cases hr2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k l1) m1 (rest.map (remapOperand k)) with
                          | error _ => rw [hr1, hr2] at ihr; exact False.elim ihr
                          | ok p2 =>
                            rw [hr1, hr2] at ihr
                            cases p1 with
                            | mk vs1 p1 =>
                              cases p1 with
                              | mk l1' m1' =>
                                cases p2 with
                                | mk vs2 p2 =>
                                  cases p2 with
                                  | mk l2' m2' =>
                                    let ⟨hvs, hl', hsl', hm'⟩ := ihr
                                    subst hvs; subst hl'; subst hm'
                                    exact ⟨rfl, rfl, hsl', rfl⟩

theorem placeAddrV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k lid : LocalId} {viaRef : Bool}
    {projs : List ProjectionElem}
    (hslot : UnitSlotInv body k locals) (hne : lid ≠ k) :
    match placeAddrV2 body.locals locals mem viaRef lid projs,
          placeAddrV2 (removeAt k body.locals) (removeAt k locals) mem viaRef (remapLocalId k lid) projs with
    | .ok (ty1, m1, p1, l1, mem1), .ok (ty2, m2, p2, l2, mem2) =>
      ty1 = ty2 ∧ m1 = m2 ∧ p1 = p2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ mem1 = mem2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  cases projs with
  | cons e rest =>
    cases e with
    | deref =>
      dsimp [placeAddrV2]
      rw [getElem?_removeAt_remap body.locals k lid hne,
          getElem?_removeAt_remap locals k lid hne]
      cases MirSemantics.getElem? body.locals lid with
      | none => rfl
      | some baseTy =>
        cases MirSemantics.getElem? locals lid with
        | none => rfl
        | some slot =>
          cases slot with
          | dead => rfl
          | partialTuple _ =>
            cases viaRef <;> cases baseTy <;> rfl
          | immediate optVal =>
            dsimp
            cases viaRef with
            | true =>
              cases baseTy with
              | ref m pt =>
                dsimp
                cases optVal with
                | none => rfl
                | some v =>
                  cases v with
                  | slicePtr p len =>
                    dsimp
                    cases pt with
                    | slice elem =>
                      dsimp
                      cases sliceElemAddrV2 mem elem p len.toNat rest with
                      | error _ => rfl
                      | ok _ => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                    | _ => rfl
                  | ptr p =>
                    dsimp
                    cases isUnsizedTy pt with
                    | true => rfl
                    | false =>
                      dsimp
                      cases layoutOfTyV2 pt with
                      | none => rfl
                      | some ptLay =>
                        cases projectMemoryLayoutV2 pt rest with
                        | error _ =>
                          dsimp
                          cases p.allocId with
                          | none => rfl
                          | some aid =>
                            dsimp
                            cases projectMemoryPlaceV2 mem aid p.offsetBytes.toNat pt [] rest with
                            | error _ => rfl
                            | ok _ =>
                              dsimp
                              cases findAllocation aid mem.allocations with
                              | none => rfl
                              | some a =>
                                dsimp
                                cases (!a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                                    !isAligned a p.offsetBytes.toNat ptLay.alignLog2) with
                                | true => rfl
                                | false => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                        | ok _ =>
                          dsimp
                          cases p.allocId with
                          | none => rfl
                          | some aid =>
                            dsimp
                            cases findAllocation aid mem.allocations with
                            | none => rfl
                            | some a =>
                              dsimp
                              cases (!a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                                  !isAligned a p.offsetBytes.toNat ptLay.alignLog2) with
                              | true => rfl
                              | false => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                  | _ => rfl
              | _ => rfl
            | false =>
              cases baseTy with
              | rawPtr m pt =>
                dsimp
                cases optVal with
                | none => rfl
                | some v =>
                  cases v with
                  | slicePtr p len =>
                    dsimp
                    cases pt with
                    | slice elem =>
                      dsimp
                      cases sliceElemAddrV2 mem elem p len.toNat rest with
                      | error _ => rfl
                      | ok _ => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                    | _ => rfl
                  | ptr p =>
                    dsimp
                    cases isUnsizedTy pt with
                    | true => rfl
                    | false =>
                      dsimp
                      cases layoutOfTyV2 pt with
                      | none => rfl
                      | some ptLay =>
                        cases projectMemoryLayoutV2 pt rest with
                        | error _ =>
                          dsimp
                          cases p.allocId with
                          | none => rfl
                          | some aid =>
                            dsimp
                            cases projectMemoryPlaceV2 mem aid p.offsetBytes.toNat pt [] rest with
                            | error _ => rfl
                            | ok _ =>
                              dsimp
                              cases findAllocation aid mem.allocations with
                              | none => rfl
                              | some a =>
                                dsimp
                                cases (!a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                                    !isAligned a p.offsetBytes.toNat ptLay.alignLog2) with
                                | true => rfl
                                | false => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                        | ok _ =>
                          dsimp
                          cases p.allocId with
                          | none => rfl
                          | some aid =>
                            dsimp
                            cases findAllocation aid mem.allocations with
                            | none => rfl
                            | some a =>
                              dsimp
                              cases (!a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                                  !isAligned a p.offsetBytes.toNat ptLay.alignLog2) with
                              | true => rfl
                              | false => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                  | _ => rfl
              | _ => rfl
          | indirect mplace =>
            dsimp
            cases viaRef with
            | true =>
              cases baseTy with
              | ref m pt =>
                dsimp
                cases loadIndirectV2 mem (.ref m pt) mplace with
                | error _ => rfl
                | ok optVal =>
                  cases optVal with
                  | none => rfl
                  | some v =>
                    cases v with
                    | slicePtr p len =>
                      dsimp
                      cases pt with
                      | slice elem =>
                        dsimp
                        cases sliceElemAddrV2 mem elem p len.toNat rest with
                        | error _ => rfl
                        | ok _ => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                      | _ => rfl
                    | ptr p =>
                      dsimp
                      cases isUnsizedTy pt with
                      | true => rfl
                      | false =>
                        dsimp
                        cases layoutOfTyV2 pt with
                        | none => rfl
                        | some ptLay =>
                          cases projectMemoryLayoutV2 pt rest with
                          | error _ =>
                            dsimp
                            cases p.allocId with
                            | none => rfl
                            | some aid =>
                              dsimp
                              cases projectMemoryPlaceV2 mem aid p.offsetBytes.toNat pt [] rest with
                              | error _ => rfl
                              | ok _ =>
                                dsimp
                                cases findAllocation aid mem.allocations with
                                | none => rfl
                                | some a =>
                                  dsimp
                                  cases (!a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                                      !isAligned a p.offsetBytes.toNat ptLay.alignLog2) with
                                  | true => rfl
                                  | false => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                          | ok _ =>
                            dsimp
                            cases p.allocId with
                            | none => rfl
                            | some aid =>
                              dsimp
                              cases findAllocation aid mem.allocations with
                              | none => rfl
                              | some a =>
                                dsimp
                                cases (!a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                                    !isAligned a p.offsetBytes.toNat ptLay.alignLog2) with
                                | true => rfl
                                | false => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                    | _ => rfl
              | _ => rfl
            | false =>
              cases baseTy with
              | rawPtr m pt =>
                dsimp
                cases loadIndirectV2 mem (.rawPtr m pt) mplace with
                | error _ => rfl
                | ok optVal =>
                  cases optVal with
                  | none => rfl
                  | some v =>
                    cases v with
                    | slicePtr p len =>
                      dsimp
                      cases pt with
                      | slice elem =>
                        dsimp
                        cases sliceElemAddrV2 mem elem p len.toNat rest with
                        | error _ => rfl
                        | ok _ => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                      | _ => rfl
                    | ptr p =>
                      dsimp
                      cases isUnsizedTy pt with
                      | true => rfl
                      | false =>
                        dsimp
                        cases layoutOfTyV2 pt with
                        | none => rfl
                        | some ptLay =>
                          cases projectMemoryLayoutV2 pt rest with
                          | error _ =>
                            dsimp
                            cases p.allocId with
                            | none => rfl
                            | some aid =>
                              dsimp
                              cases projectMemoryPlaceV2 mem aid p.offsetBytes.toNat pt [] rest with
                              | error _ => rfl
                              | ok _ =>
                                dsimp
                                cases findAllocation aid mem.allocations with
                                | none => rfl
                                | some a =>
                                  dsimp
                                  cases (!a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                                      !isAligned a p.offsetBytes.toNat ptLay.alignLog2) with
                                  | true => rfl
                                  | false => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                          | ok _ =>
                            dsimp
                            cases p.allocId with
                            | none => rfl
                            | some aid =>
                              dsimp
                              cases findAllocation aid mem.allocations with
                              | none => rfl
                              | some a =>
                                dsimp
                                cases (!a.live || !isInBounds a p.offsetBytes.toNat ptLay.size ||
                                    !isAligned a p.offsetBytes.toNat ptLay.alignLog2) with
                                | true => rfl
                                | false => exact ⟨rfl, rfl, rfl, rfl, hslot, rfl⟩
                    | _ => rfl
              | _ => rfl
    | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
      dsimp [placeAddrV2]
      have hpr := promoteLocalToMemory_remap (mem := mem) hslot hne
      cases hp1 : promoteLocalToMemory body.locals locals mem lid with
      | error _ =>
        cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k lid) with
        | error _ => rw [hp1, hp2] at hpr; exact hpr
        | ok _ => rw [hp1, hp2] at hpr; exact False.elim hpr
      | ok r1 =>
        cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k lid) with
        | error _ => rw [hp1, hp2] at hpr; exact False.elim hpr
        | ok r2 =>
          rw [hp1, hp2] at hpr
          cases r1 with
          | mk lt1 r1 =>
            cases r1 with
            | mk mp1 r1 =>
              cases r1 with
              | mk l1 m1 =>
                cases r2 with
                | mk lt2 r2 =>
                  cases r2 with
                  | mk mp2 r2 =>
                    cases r2 with
                    | mk l2 m2 =>
                      let ⟨hlt, hmp, hl, hsl, hm⟩ := hpr
                      subst hlt; subst hmp; subst hl; subst hm
                      dsimp
                      cases projectMemoryLayoutV2 lt1 _ with
                      | error _ =>
                        dsimp
                        cases projectMemoryPlaceV2 m1 mp1.allocId mp1.offset lt1 [] _ with
                        | error _ => rfl
                        | ok _ => exact ⟨rfl, rfl, rfl, rfl, hsl, rfl⟩
                      | ok _ => exact ⟨rfl, rfl, rfl, rfl, hsl, rfl⟩
  | nil =>
    dsimp [placeAddrV2]
    have hpr := promoteLocalToMemory_remap (mem := mem) hslot hne
    cases hp1 : promoteLocalToMemory body.locals locals mem lid with
    | error _ =>
      cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k lid) with
      | error _ => rw [hp1, hp2] at hpr; exact hpr
      | ok _ => rw [hp1, hp2] at hpr; exact False.elim hpr
    | ok r1 =>
      cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k lid) with
      | error _ => rw [hp1, hp2] at hpr; exact False.elim hpr
      | ok r2 =>
        rw [hp1, hp2] at hpr
        cases r1 with
        | mk lt1 r1 =>
          cases r1 with
          | mk mp1 r1 =>
            cases r1 with
            | mk l1 m1 =>
              cases r2 with
              | mk lt2 r2 =>
                cases r2 with
                | mk mp2 r2 =>
                  cases r2 with
                  | mk l2 m2 =>
                    let ⟨hlt, hmp, hl, hsl, hm⟩ := hpr
                    subst hlt; subst hmp; subst hl; subst hm
                    dsimp
                    cases projectMemoryLayoutV2 lt1 [] with
                    | error _ =>
                      dsimp
                      cases projectMemoryPlaceV2 m1 mp1.allocId mp1.offset lt1 [] [] with
                      | error _ => rfl
                      | ok _ => exact ⟨rfl, rfl, rfl, rfl, hsl, rfl⟩
                    | ok _ => exact ⟨rfl, rfl, rfl, rfl, hsl, rfl⟩

theorem evalRefRvalueV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {dstTy : MirTy} {reqMut : Mutability}
    {place : Place} (hslot : UnitSlotInv body k locals)
    (hnm : placeMentionsLocalV2 k place = false) :
    match evalRefRvalueV2 body.locals locals mem dstTy reqMut place,
          evalRefRvalueV2 (removeAt k body.locals) (removeAt k locals) mem dstTy reqMut (remapPlace k place) with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [placeMentionsLocalV2] at hnm
  cases hl : Nat.beq place.localId k with
  | true => rw [hl] at hnm; cases hnm
  | false =>
    rw [hl] at hnm
    have hne : place.localId ≠ k := (nat_beq_false_iff _ _).mp hl
    dsimp [evalRefRvalueV2, remapPlace]
    cases hpr : place.projection with
    | nil =>
      dsimp [List.map]
      have hpr' := promoteLocalToMemory_remap (mem := mem) hslot hne
      cases hp1 : promoteLocalToMemory body.locals locals mem place.localId with
      | error _ =>
        cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k place.localId) with
        | error _ => rw [hp1, hp2] at hpr'; exact hpr'
        | ok _ => rw [hp1, hp2] at hpr'; exact False.elim hpr'
      | ok r1 =>
        cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k place.localId) with
        | error _ => rw [hp1, hp2] at hpr'; exact False.elim hpr'
        | ok r2 =>
          rw [hp1, hp2] at hpr'
          cases r1 with
          | mk lt1 r1 =>
            cases r1 with
            | mk mp1 r1 =>
              cases r1 with
              | mk l1 m1 =>
                cases r2 with
                | mk lt2 r2 =>
                  cases r2 with
                  | mk mp2 r2 =>
                    cases r2 with
                    | mk l2 m2 =>
                      let ⟨hlt, hmp, hloc, hsl, hm⟩ := hpr'
                      subst hlt; subst hmp; subst hloc; subst hm
                      dsimp
                      cases (!MirTy.beq dstTy (.ref reqMut lt1)) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases refValidInMem m1 reqMut lt1 _ with
                        | error _ => rfl
                        | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
    | cons e rest =>
      have hres_pr := resolveIndexProjsV2_remap (bodyLocals := body.locals) (locals := locals) (mem := mem)
        place.projection hnm
      rw [hpr] at hres_pr
      rw [hpr] at hnm
      cases e with
      | deref =>
        cases rest with
        | nil =>
          dsimp [List.map, remapProjElem]
          rw [getElem?_removeAt_remap body.locals k place.localId hne,
              getElem?_removeAt_remap locals k place.localId hne]
          cases MirSemantics.getElem? body.locals place.localId with
          | none => rfl
          | some baseTy =>
            cases MirSemantics.getElem? locals place.localId with
            | none => rfl
            | some slot =>
              cases slot with
              | dead => rfl
              | partialTuple _ =>
                dsimp
                cases baseTy with
                | ref srcMut pt =>
                  dsimp
                  cases (Mutability.beq srcMut .shared && Mutability.beq reqMut .mut) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases (!MirTy.beq dstTy (.ref reqMut pt)) <;> rfl
                | _ => rfl
              | immediate ov =>
                dsimp
                cases baseTy with
                | ref srcMut pt =>
                  dsimp
                  cases (Mutability.beq srcMut .shared && Mutability.beq reqMut .mut) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases (!MirTy.beq dstTy (.ref reqMut pt)) with
                    | true => rfl
                    | false =>
                      dsimp
                      cases ov with
                      | none => rfl
                      | some v =>
                        dsimp
                        cases refValidInMem mem reqMut pt v with
                        | error _ => rfl
                        | ok _ => exact ⟨rfl, rfl, hslot, rfl⟩
                | _ => rfl
              | indirect mplace =>
                dsimp
                cases baseTy with
                | ref srcMut pt =>
                  dsimp
                  cases (Mutability.beq srcMut .shared && Mutability.beq reqMut .mut) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases (!MirTy.beq dstTy (.ref reqMut pt)) with
                    | true => rfl
                    | false =>
                      dsimp
                      cases loadIndirectV2 mem (.ref srcMut pt) mplace with
                      | error _ => rfl
                      | ok ov =>
                        cases ov with
                        | none => rfl
                        | some v =>
                          dsimp
                          cases refValidInMem mem reqMut pt v with
                          | error _ => rfl
                          | ok _ => exact ⟨rfl, rfl, hslot, rfl⟩
                | _ => rfl
        | cons e2 r2 =>
          have hres := resolveIndexProjsV2_remap (bodyLocals := body.locals) (locals := locals) (mem := mem)
            (.deref :: e2 :: r2) hnm
          dsimp [List.map, remapProjElem] at hres; dsimp [List.map, remapProjElem]
          rw [hres]
          cases resolveIndexProjsV2 body.locals locals mem (.deref :: e2 :: r2) with
          | error _ => rfl
          | ok projs' =>
            dsimp
            rw [getElem?_removeAt_remap body.locals k place.localId hne]
            cases (Mutability.beq reqMut .mut &&
                projsDowncastMutUnsafeV2 ((MirSemantics.getElem? body.locals place.localId).getD .unsupported) projs') with
            | true => rfl
            | false =>
              dsimp
              have hpa := placeAddrV2_remap (mem := mem) (viaRef := true) (projs := projs') hslot hne
              cases h1 : placeAddrV2 body.locals locals mem true place.localId projs' with
              | error _ =>
                cases h2 : placeAddrV2 (removeAt k body.locals) (removeAt k locals) mem true (remapLocalId k place.localId) projs' with
                | error _ => rw [h1, h2] at hpa; exact hpa
                | ok _ => rw [h1, h2] at hpa; exact False.elim hpa
              | ok p1 =>
                cases h2 : placeAddrV2 (removeAt k body.locals) (removeAt k locals) mem true (remapLocalId k place.localId) projs' with
                | error _ => rw [h1, h2] at hpa; exact False.elim hpa
                | ok p2 =>
                  rw [h1, h2] at hpa
                  cases p1 with
                  | mk lt1 p1 =>
                    cases p1 with
                    | mk sm1 p1 =>
                      cases p1 with
                      | mk ptr1 p1 =>
                        cases p1 with
                        | mk l1 m1 =>
                          cases p2 with
                          | mk lt2 p2 =>
                            cases p2 with
                            | mk sm2 p2 =>
                              cases p2 with
                              | mk ptr2 p2 =>
                                cases p2 with
                                | mk l2 m2 =>
                                  let ⟨hlt, hsm, hpt, hloc, hsl, hm⟩ := hpa
                                  subst hlt; subst hsm; subst hpt; subst hloc; subst hm
                                  dsimp
                                  cases (Mutability.beq sm1 .shared && Mutability.beq reqMut .mut) with
                                  | true => rfl
                                  | false =>
                                    dsimp
                                    cases (!MirTy.beq dstTy (.ref reqMut lt1)) with
                                    | true => rfl
                                    | false =>
                                      dsimp
                                      cases refValidInMem m1 reqMut lt1 (.ptr ptr1) with
                                      | error _ => rfl
                                      | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
      | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
        dsimp [List.map, remapProjElem] at hres_pr; dsimp [List.map, remapProjElem]
        rw [hres_pr]
        cases resolveIndexProjsV2 body.locals locals mem _ with
        | error _ => rfl
        | ok projs' =>
          dsimp
          rw [getElem?_removeAt_remap body.locals k place.localId hne]
          cases (Mutability.beq reqMut .mut &&
              projsDowncastMutUnsafeV2 ((MirSemantics.getElem? body.locals place.localId).getD .unsupported) projs') with
          | true => rfl
          | false =>
            dsimp
            have hpa := placeAddrV2_remap (mem := mem) (viaRef := true) (projs := projs') hslot hne
            cases h1 : placeAddrV2 body.locals locals mem true place.localId projs' with
            | error _ =>
              cases h2 : placeAddrV2 (removeAt k body.locals) (removeAt k locals) mem true (remapLocalId k place.localId) projs' with
              | error _ => rw [h1, h2] at hpa; exact hpa
              | ok _ => rw [h1, h2] at hpa; exact False.elim hpa
            | ok p1 =>
              cases h2 : placeAddrV2 (removeAt k body.locals) (removeAt k locals) mem true (remapLocalId k place.localId) projs' with
              | error _ => rw [h1, h2] at hpa; exact False.elim hpa
              | ok p2 =>
                rw [h1, h2] at hpa
                cases p1 with
                | mk lt1 p1 =>
                  cases p1 with
                  | mk sm1 p1 =>
                    cases p1 with
                    | mk ptr1 p1 =>
                      cases p1 with
                      | mk l1 m1 =>
                        cases p2 with
                        | mk lt2 p2 =>
                          cases p2 with
                          | mk sm2 p2 =>
                            cases p2 with
                            | mk ptr2 p2 =>
                              cases p2 with
                              | mk l2 m2 =>
                                let ⟨hlt, hsm, hpt, hloc, hsl, hm⟩ := hpa
                                subst hlt; subst hsm; subst hpt; subst hloc; subst hm
                                dsimp
                                cases (Mutability.beq sm1 .shared && Mutability.beq reqMut .mut) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  cases (!MirTy.beq dstTy (.ref reqMut lt1)) with
                                  | true => rfl
                                  | false =>
                                    dsimp
                                    cases refValidInMem m1 reqMut lt1 (.ptr ptr1) with
                                    | error _ => rfl
                                    | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩

theorem evalAddressOfRvalueV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {dstTy : MirTy} {reqMut : Mutability}
    {place : Place} (hslot : UnitSlotInv body k locals)
    (hnm : placeMentionsLocalV2 k place = false) :
    match evalAddressOfRvalueV2 body.locals locals mem dstTy reqMut place,
          evalAddressOfRvalueV2 (removeAt k body.locals) (removeAt k locals) mem dstTy reqMut (remapPlace k place) with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [placeMentionsLocalV2] at hnm
  cases hl : Nat.beq place.localId k with
  | true => rw [hl] at hnm; cases hnm
  | false =>
    rw [hl] at hnm
    have hne : place.localId ≠ k := (nat_beq_false_iff _ _).mp hl
    dsimp [evalAddressOfRvalueV2, remapPlace]
    cases hpr : place.projection with
    | nil =>
      dsimp [List.map]
      have hpr' := promoteLocalToMemory_remap (mem := mem) hslot hne
      cases hp1 : promoteLocalToMemory body.locals locals mem place.localId with
      | error _ =>
        cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k place.localId) with
        | error _ => rw [hp1, hp2] at hpr'; exact hpr'
        | ok _ => rw [hp1, hp2] at hpr'; exact False.elim hpr'
      | ok r1 =>
        cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k place.localId) with
        | error _ => rw [hp1, hp2] at hpr'; exact False.elim hpr'
        | ok r2 =>
          rw [hp1, hp2] at hpr'
          cases r1 with
          | mk lt1 r1 =>
            cases r1 with
            | mk mp1 r1 =>
              cases r1 with
              | mk l1 m1 =>
                cases r2 with
                | mk lt2 r2 =>
                  cases r2 with
                  | mk mp2 r2 =>
                    cases r2 with
                    | mk l2 m2 =>
                      let ⟨hlt, hmp, hloc, hsl, hm⟩ := hpr'
                      subst hlt; subst hmp; subst hloc; subst hm
                      dsimp
                      cases (!MirTy.beq dstTy (.rawPtr reqMut lt1)) with
                      | true => rfl
                      | false => exact ⟨rfl, rfl, hsl, rfl⟩
    | cons e rest =>
      have hres_pr := resolveIndexProjsV2_remap (bodyLocals := body.locals) (locals := locals) (mem := mem)
        place.projection hnm
      rw [hpr] at hres_pr
      rw [hpr] at hnm
      cases e with
      | deref =>
        cases rest with
        | nil =>
          dsimp [List.map, remapProjElem]
          rw [getElem?_removeAt_remap body.locals k place.localId hne,
              getElem?_removeAt_remap locals k place.localId hne]
          cases MirSemantics.getElem? body.locals place.localId with
          | none => rfl
          | some baseTy =>
            cases MirSemantics.getElem? locals place.localId with
            | none => rfl
            | some slot =>
              cases slot with
              | dead => rfl
              | partialTuple _ =>
                dsimp
                cases baseTy with
                | rawPtr srcMut pt =>
                  dsimp
                  cases (Mutability.beq srcMut .shared && Mutability.beq reqMut .mut) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases (!MirTy.beq dstTy (.rawPtr reqMut pt)) <;> rfl
                | _ => rfl
              | immediate ov =>
                dsimp
                cases baseTy with
                | rawPtr srcMut pt =>
                  dsimp
                  cases (Mutability.beq srcMut .shared && Mutability.beq reqMut .mut) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases (!MirTy.beq dstTy (.rawPtr reqMut pt)) with
                    | true => rfl
                    | false =>
                      dsimp
                      cases ov with
                      | none => rfl
                      | some v => exact ⟨rfl, rfl, hslot, rfl⟩
                | _ => rfl
              | indirect mplace =>
                dsimp
                cases baseTy with
                | rawPtr srcMut pt =>
                  dsimp
                  cases (Mutability.beq srcMut .shared && Mutability.beq reqMut .mut) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases (!MirTy.beq dstTy (.rawPtr reqMut pt)) with
                    | true => rfl
                    | false =>
                      dsimp
                      cases loadIndirectV2 mem (.rawPtr srcMut pt) mplace with
                      | error _ => rfl
                      | ok ov =>
                        cases ov with
                        | none => rfl
                        | some v => exact ⟨rfl, rfl, hslot, rfl⟩
                | _ => rfl
        | cons e2 r2 =>
          have hres := resolveIndexProjsV2_remap (bodyLocals := body.locals) (locals := locals) (mem := mem)
            (.deref :: e2 :: r2) hnm
          dsimp [List.map, remapProjElem] at hres; dsimp [List.map, remapProjElem]
          rw [hres]
          cases resolveIndexProjsV2 body.locals locals mem (.deref :: e2 :: r2) with
          | error _ => rfl
          | ok projs' =>
            dsimp
            rw [getElem?_removeAt_remap body.locals k place.localId hne]
            cases (Mutability.beq reqMut .mut &&
                projsDowncastNonOptionV2 ((MirSemantics.getElem? body.locals place.localId).getD .unsupported) projs') with
            | true => rfl
            | false =>
              dsimp
              have hpa := placeAddrV2_remap (mem := mem) (viaRef := false) (projs := projs') hslot hne
              cases h1 : placeAddrV2 body.locals locals mem false place.localId projs' with
              | error _ =>
                cases h2 : placeAddrV2 (removeAt k body.locals) (removeAt k locals) mem false (remapLocalId k place.localId) projs' with
                | error _ => rw [h1, h2] at hpa; dsimp; exact hpa
                | ok _ => rw [h1, h2] at hpa; exact False.elim hpa
              | ok p1 =>
                cases h2 : placeAddrV2 (removeAt k body.locals) (removeAt k locals) mem false (remapLocalId k place.localId) projs' with
                | error _ => rw [h1, h2] at hpa; exact False.elim hpa
                | ok p2 =>
                  rw [h1, h2] at hpa
                  cases p1 with
                  | mk lt1 p1 =>
                    cases p1 with
                    | mk sm1 p1 =>
                      cases p1 with
                      | mk ptr1 p1 =>
                        cases p1 with
                        | mk l1 m1 =>
                          cases p2 with
                          | mk lt2 p2 =>
                            cases p2 with
                            | mk sm2 p2 =>
                              cases p2 with
                              | mk ptr2 p2 =>
                                cases p2 with
                                | mk l2 m2 =>
                                  let ⟨hlt, hsm, hpt, hloc, hsl, hm⟩ := hpa
                                  subst hlt; subst hsm; subst hpt; subst hloc; subst hm
                                  dsimp
                                  cases (Mutability.beq sm1 .shared && Mutability.beq reqMut .mut) with
                                  | true => rfl
                                  | false =>
                                    dsimp
                                    cases (!MirTy.beq dstTy (.rawPtr reqMut lt1)) with
                                    | true => rfl
                                    | false => exact ⟨rfl, rfl, hsl, rfl⟩
      | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
        dsimp [List.map, remapProjElem] at hres_pr; dsimp [List.map, remapProjElem]
        rw [hres_pr]
        cases resolveIndexProjsV2 body.locals locals mem _ with
        | error _ => rfl
        | ok projs' =>
          dsimp
          rw [getElem?_removeAt_remap body.locals k place.localId hne]
          cases (Mutability.beq reqMut .mut &&
              projsDowncastNonOptionV2 ((MirSemantics.getElem? body.locals place.localId).getD .unsupported) projs') with
          | true => rfl
          | false =>
            dsimp
            have hpa := placeAddrV2_remap (mem := mem) (viaRef := false) (projs := projs') hslot hne
            cases h1 : placeAddrV2 body.locals locals mem false place.localId projs' with
            | error _ =>
              cases h2 : placeAddrV2 (removeAt k body.locals) (removeAt k locals) mem false (remapLocalId k place.localId) projs' with
              | error _ => rw [h1, h2] at hpa; exact hpa
              | ok _ => rw [h1, h2] at hpa; exact False.elim hpa
            | ok p1 =>
              cases h2 : placeAddrV2 (removeAt k body.locals) (removeAt k locals) mem false (remapLocalId k place.localId) projs' with
              | error _ => rw [h1, h2] at hpa; exact False.elim hpa
              | ok p2 =>
                rw [h1, h2] at hpa
                cases p1 with
                | mk lt1 p1 =>
                  cases p1 with
                  | mk sm1 p1 =>
                    cases p1 with
                    | mk ptr1 p1 =>
                      cases p1 with
                      | mk l1 m1 =>
                        cases p2 with
                        | mk lt2 p2 =>
                          cases p2 with
                          | mk sm2 p2 =>
                            cases p2 with
                            | mk ptr2 p2 =>
                              cases p2 with
                              | mk l2 m2 =>
                                let ⟨hlt, hsm, hpt, hloc, hsl, hm⟩ := hpa
                                subst hlt; subst hsm; subst hpt; subst hloc; subst hm
                                dsimp
                                cases (Mutability.beq sm1 .shared && Mutability.beq reqMut .mut) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  cases (!MirTy.beq dstTy (.rawPtr reqMut lt1)) with
                                  | true => rfl
                                  | false => exact ⟨rfl, rfl, hsl, rfl⟩

theorem evalFakeAddressOfRvalueV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {dstTy : MirTy} {place : Place}
    (hslot : UnitSlotInv body k locals)
    (hnm : placeMentionsLocalV2 k place = false) :
    match evalFakeAddressOfRvalueV2 body.locals locals mem dstTy place,
          evalFakeAddressOfRvalueV2 (removeAt k body.locals) (removeAt k locals) mem dstTy (remapPlace k place) with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  have hne : place.localId ≠ k := place_localId_ne hnm
  dsimp [evalFakeAddressOfRvalueV2, remapPlace]
  cases hpr : place.projection with
  | nil => rfl
  | cons e rest =>
    cases e with
    | deref =>
      cases rest with
      | cons _ _ => rfl
      | nil =>
        dsimp [List.map, remapProjElem]
        rw [getElem?_removeAt_remap body.locals k place.localId hne,
            getElem?_removeAt_remap locals k place.localId hne]
        cases MirSemantics.getElem? body.locals place.localId with
        | none => rfl
        | some baseTy =>
          cases MirSemantics.getElem? locals place.localId with
          | none => rfl
          | some slot =>
            cases slot with
            | dead => rfl
            | partialTuple _ =>
              dsimp
              cases baseTy with
              | ref srcMut pt =>
                dsimp
                cases (isOverflowPairTy pt || !MirTy.beq dstTy (.rawPtr .shared pt)) <;> rfl
              | rawPtr _ pt =>
                dsimp
                cases (isOverflowPairTy pt || !MirTy.beq dstTy (.rawPtr .shared pt)) <;> rfl
              | _ => rfl
            | immediate ov =>
              dsimp
              cases baseTy with
              | ref srcMut pt =>
                dsimp
                cases (isOverflowPairTy pt || !MirTy.beq dstTy (.rawPtr .shared pt)) with
                | true => rfl
                | false =>
                  dsimp
                  cases ov with
                  | none => rfl
                  | some v =>
                    dsimp
                    cases refValidInMem mem srcMut pt v with
                    | error _ => rfl
                    | ok _ => exact ⟨rfl, rfl, hslot, rfl⟩
              | rawPtr _ pt =>
                dsimp
                cases (isOverflowPairTy pt || !MirTy.beq dstTy (.rawPtr .shared pt)) with
                | true => rfl
                | false =>
                  dsimp
                  cases ov with
                  | none => rfl
                  | some v => exact ⟨rfl, rfl, hslot, rfl⟩
              | _ => rfl
            | indirect mplace =>
              dsimp
              cases baseTy with
              | ref srcMut pt =>
                dsimp
                cases (isOverflowPairTy pt || !MirTy.beq dstTy (.rawPtr .shared pt)) with
                | true => rfl
                | false =>
                  dsimp
                  cases loadIndirectV2 mem (.ref srcMut pt) mplace with
                  | error _ => rfl
                  | ok ov =>
                    cases ov with
                    | none => rfl
                    | some v =>
                      dsimp
                      cases refValidInMem mem srcMut pt v with
                      | error _ => rfl
                      | ok _ => exact ⟨rfl, rfl, hslot, rfl⟩
              | rawPtr m pt =>
                dsimp
                cases (isOverflowPairTy pt || !MirTy.beq dstTy (.rawPtr .shared pt)) with
                | true => rfl
                | false =>
                  dsimp
                  cases loadIndirectV2 mem (.rawPtr m pt) mplace with
                  | error _ => rfl
                  | ok ov =>
                    cases ov with
                    | none => rfl
                    | some v => exact ⟨rfl, rfl, hslot, rfl⟩
              | _ => rfl
    | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported => rfl

theorem evalDiscriminantOfVal_locals {body : Body} {locals locals' : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {ety : EnumTy} {optVal : Option Val}
    (hl : removeAt k locals = locals') (hslot : UnitSlotInv body k locals) :
    match evalDiscriminantOfVal ety optVal locals mem,
          evalDiscriminantOfVal ety optVal locals' mem with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [evalDiscriminantOfVal]
  cases (!enumAdmitted ety) with
  | true => rfl
  | false =>
    dsimp
    cases ety.tagRepr with
    | zeroSized =>
      cases optVal with
      | none =>
        dsimp
        cases MirSemantics.getElem? ety.discriminants 0 with
        | none => rfl
        | some _ => exact ⟨rfl, hl, hslot, rfl⟩
      | some v =>
        cases v with
        | enumVal ety' vi =>
          dsimp
          cases (EnumTy.beq ety ety' && Nat.beq vi 0) with
          | false => rfl
          | true =>
            dsimp
            cases MirSemantics.getElem? ety.discriminants 0 with
            | none => rfl
            | some _ => exact ⟨rfl, hl, hslot, rfl⟩
        | _ => rfl
    | scalar _ _ =>
      cases optVal with
      | none => rfl
      | some v =>
        cases v with
        | enumVal ety' vi =>
          dsimp
          cases (EnumTy.beq ety ety' && Nat.blt vi ety.discriminants.length) with
          | false => rfl
          | true =>
            dsimp
            cases MirSemantics.getElem? ety.discriminants vi with
            | none => rfl
            | some _ => exact ⟨rfl, hl, hslot, rfl⟩
        | _ => rfl

theorem evalOrderingDiscriminantOfVal_locals {body : Body} {locals locals' : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {optVal : Option Val}
    (hl : removeAt k locals = locals') (hslot : UnitSlotInv body k locals) :
    match evalOrderingDiscriminantOfVal optVal locals mem,
          evalOrderingDiscriminantOfVal optVal locals' mem with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [evalOrderingDiscriminantOfVal]
  cases optVal with
  | none => rfl
  | some v =>
    cases v with
    | ordering _ => exact ⟨rfl, hl, hslot, rfl⟩
    | _ => rfl

theorem evalOptionDiscriminantOfVal_locals {body : Body} {locals locals' : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {optVal : Option Val}
    (hl : removeAt k locals = locals') (hslot : UnitSlotInv body k locals) :
    match evalOptionDiscriminantOfVal optVal locals mem,
          evalOptionDiscriminantOfVal optVal locals' mem with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [evalOptionDiscriminantOfVal]
  cases optVal with
  | none => rfl
  | some v =>
    cases v with
    | optionVal ov => cases ov <;> exact ⟨rfl, hl, hslot, rfl⟩
    | _ => rfl

theorem evalAdtDiscriminantOfVal_locals {body : Body} {locals locals' : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {l : AdtEnumLayout} {dstTy : MirTy} {optVal : Option Val}
    (hl : removeAt k locals = locals') (hslot : UnitSlotInv body k locals) :
    match evalAdtDiscriminantOfVal l dstTy optVal locals mem,
          evalAdtDiscriminantOfVal l dstTy optVal locals' mem with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [evalAdtDiscriminantOfVal]
  cases (!MirTy.beq dstTy (.int l.discrWidth l.discrSigned)) with
  | true => rfl
  | false =>
    dsimp
    cases optVal with
    | none => rfl
    | some v =>
      cases v with
      | adtVal vi _ =>
        dsimp
        cases MirSemantics.getElem? l.discriminants vi with
        | none => rfl
        | some _ => exact ⟨rfl, hl, hslot, rfl⟩
      | _ => rfl

theorem evalFieldlessEnumAggregateV2_locals {body : Body} {locals locals' : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {dstTy enumTy : MirTy} {vi : Nat} {fields : List Operand}
    (hl : removeAt k locals = locals') (hslot : UnitSlotInv body k locals) :
    match evalFieldlessEnumAggregateV2 locals mem dstTy enumTy vi fields,
          evalFieldlessEnumAggregateV2 locals' mem dstTy enumTy vi (fields.map (remapOperand k)) with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [evalFieldlessEnumAggregateV2]
  have hemp : (fields.map (remapOperand k)).isEmpty = fields.isEmpty := by
    cases fields <;> rfl
  rw [hemp]
  cases enumTy with
  | enum ety =>
    dsimp
    cases (!fields.isEmpty || !MirTy.beq dstTy (.enum ety) || !enumAdmitted ety ||
        !Nat.blt vi ety.discriminants.length) with
    | true => rfl
    | false => exact ⟨rfl, hl, hslot, rfl⟩
  | _ => rfl

theorem evalRvalueV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {dstTy : MirTy} {rv : Rvalue}
    (hslot : UnitSlotInv body k locals)
    (hnm : rvalueMentionsLocalV2 k rv = false) :
    match evalRvalueV2 body.locals locals mem dstTy rv,
          evalRvalueV2 (removeAt k body.locals) (removeAt k locals) mem dstTy (remapRvalue k rv) with
    | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
      v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  cases rv with
  | use opnd =>
    dsimp [evalRvalueV2, remapRvalue]
    have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
    cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
    | error _ =>
      cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
      | error _ => rw [h1, h2] at ho; exact ho
      | ok _ => rw [h1, h2] at ho; exact False.elim ho
    | ok r1 =>
      cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
      | error _ => rw [h1, h2] at ho; exact False.elim ho
      | ok r2 =>
        rw [h1, h2] at ho
        cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
        cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
        let ⟨ht, hov, hl, hsl, hm⟩ := ho
        subst ht; subst hov; subst hl; subst hm
        dsimp
        cases (!MirTy.beq t1 dstTy) with
        | true => rfl
        | false =>
          cases ov1 with
          | none => rfl
          | some v => exact ⟨rfl, rfl, hsl, rfl⟩
  | useRetag opnd =>
    dsimp [evalRvalueV2, remapRvalue]
    have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
    cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
    | error _ =>
      cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
      | error _ => rw [h1, h2] at ho; exact ho
      | ok _ => rw [h1, h2] at ho; exact False.elim ho
    | ok r1 =>
      cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
      | error _ => rw [h1, h2] at ho; exact False.elim ho
      | ok r2 =>
        rw [h1, h2] at ho
        cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
        cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
        let ⟨ht, hov, hl, hsl, hm⟩ := ho
        subst ht; subst hov; subst hl; subst hm
        dsimp
        cases (!MirTy.beq t1 dstTy) with
        | true => rfl
        | false =>
          dsimp
          cases ov1 with
          | none => rfl
          | some v =>
            dsimp
            cases (!refsValidInMem m1 t1 v) with
            | true => rfl
            | false => exact ⟨rfl, rfl, hsl, rfl⟩
  | binaryOp op lhs rhs =>
    dsimp [rvalueMentionsLocalV2] at hnm
    cases hl_nm : operandMentionsLocalV2 k lhs with
    | true => rw [hl_nm] at hnm; cases hnm
    | false =>
      rw [hl_nm] at hnm
      cases op with
      | offset =>
        dsimp [evalRvalueV2, remapRvalue]
        have ho1 := evalOperandToSlotV2_remap (mem := mem) hslot hl_nm
        cases h1 : evalOperandToSlotV2 body.locals locals mem lhs with
        | error _ =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k lhs) with
          | error _ => rw [h1, h2] at ho1; exact ho1
          | ok _ => rw [h1, h2] at ho1; exact False.elim ho1
        | ok r1 =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k lhs) with
          | error _ => rw [h1, h2] at ho1; exact False.elim ho1
          | ok r2 =>
            rw [h1, h2] at ho1
            cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨ht, hov, hl, hsl, hm⟩ := ho1
            subst ht; subst hov; subst hl; subst hm
            dsimp
            cases ov1 with
            | none => rfl
            | some v =>
              cases v with
              | ptr p =>
                cases t1 with
                | rawPtr rm pt =>
                  dsimp
                  cases (isUnsizedTy pt || !MirTy.beq dstTy (.rawPtr rm pt)) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases layoutOfTyV2 pt with
                    | none => rfl
                    | some lay =>
                      dsimp
                      have ho2 := evalOperandToSlotV2_remap (mem := m1) hsl hnm
                      cases hr1 : evalOperandToSlotV2 body.locals l1 m1 rhs with
                      | error _ =>
                        cases hr2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k l1) m1 (remapOperand k rhs) with
                        | error _ => rw [hr1, hr2] at ho2; exact ho2
                        | ok _ => rw [hr1, hr2] at ho2; exact False.elim ho2
                      | ok s1 =>
                        cases hr2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k l1) m1 (remapOperand k rhs) with
                        | error _ => rw [hr1, hr2] at ho2; exact False.elim ho2
                        | ok s2 =>
                          rw [hr1, hr2] at ho2
                          cases s1 with | mk st1 s1 => cases s1 with | mk sov1 s1 => cases s1 with | mk sl1 sm1 =>
                          cases s2 with | mk st2 s2 => cases s2 with | mk sov2 s2 => cases s2 with | mk sl2 sm2 =>
                          let ⟨hst, hsov, hsloc, hssl, hsm⟩ := ho2
                          subst hst; subst hsov; subst hsloc; subst hsm
                          cases sov1 with
                          | none => rfl
                          | some rv =>
                            dsimp
                            cases evalPtrOffsetV2 sm1 lay.size p rv with
                            | error _ => rfl
                            | ok _ => exact ⟨rfl, rfl, hssl, rfl⟩
                | _ => rfl
              | _ => rfl
      | add | sub | mul | div | rem | bitXor | bitAnd | bitOr | shl | shr
      | eq | ne | lt | le | gt | ge | cmp
      | addWithOverflow | subWithOverflow | mulWithOverflow
      | addUnchecked | subUnchecked | mulUnchecked | shlUnchecked | shrUnchecked =>
        dsimp [evalRvalueV2, remapRvalue]
        have ho1 := evalPrimitiveOperandV2_remap (mem := mem) hslot hl_nm
        cases h1 : evalPrimitiveOperandV2 body.locals locals mem lhs with
        | error _ =>
          cases h2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k lhs) with
          | error _ => rw [h1, h2] at ho1; exact ho1
          | ok _ => rw [h1, h2] at ho1; exact False.elim ho1
        | ok r1 =>
          cases h2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k lhs) with
          | error _ => rw [h1, h2] at ho1; exact False.elim ho1
          | ok r2 =>
            rw [h1, h2] at ho1
            cases r1 with | mk lv1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk lv2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨hlv, hl, hsl, hm⟩ := ho1
            subst hlv; subst hl; subst hm
            dsimp
            have ho2 := evalPrimitiveOperandV2_remap (mem := m1) hsl hnm
            cases hr1 : evalPrimitiveOperandV2 body.locals l1 m1 rhs with
            | error _ =>
              cases hr2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k l1) m1 (remapOperand k rhs) with
              | error _ => rw [hr1, hr2] at ho2; exact ho2
              | ok _ => rw [hr1, hr2] at ho2; exact False.elim ho2
            | ok s1 =>
              cases hr2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k l1) m1 (remapOperand k rhs) with
              | error _ => rw [hr1, hr2] at ho2; exact False.elim ho2
              | ok s2 =>
                rw [hr1, hr2] at ho2
                cases s1 with | mk rv1 s1 => cases s1 with | mk l2' m2' =>
                cases s2 with | mk rv2 s2 => cases s2 with | mk l2'' m2'' =>
                let ⟨hrv, hl2, hsl2, hm2⟩ := ho2
                subst hrv; subst hl2; subst hm2
                dsimp
                cases evalBinOp _ lv1 rv1 with
                | error _ => rfl
                | ok _ => exact ⟨rfl, rfl, hsl2, rfl⟩
  | unaryOp op opnd =>
    cases op with
    | ptrMetadata =>
      dsimp [evalRvalueV2, remapRvalue]
      have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
      cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
      | error _ =>
        cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact ho
        | ok _ => rw [h1, h2] at ho; exact False.elim ho
      | ok r1 =>
        cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r2 =>
          rw [h1, h2] at ho
          cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
          cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
          let ⟨ht, hov, hl, hsl, hm⟩ := ho
          subst ht; subst hov; subst hl; subst hm
          cases ov1 with
          | none => rfl
          | some v =>
            cases t1 with
            | ref sm pt =>
              cases pt with
              | slice elem =>
                cases v with
                | slicePtr p len =>
                  dsimp
                  cases (!MirTy.beq dstTy (.int .isize false)) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases refValidInMem m1 sm (.slice elem) (.slicePtr p len) with
                    | error _ => rfl
                    | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
                | ptr p =>
                  dsimp
                  cases (isUnsizedTy (.slice elem) || !MirTy.beq dstTy .unit) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases refValidInMem m1 sm (.slice elem) (.ptr p) with
                    | error _ => rfl
                    | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
                | _ => rfl
              | str =>
                cases sm with
                | «mut» =>
                  cases v with
                  | ptr p =>
                    dsimp
                    cases (isUnsizedTy .str || !MirTy.beq dstTy .unit) with
                    | true => rfl
                    | false =>
                      dsimp
                      cases refValidInMem m1 .mut .str (.ptr p) with
                      | error _ => rfl
                      | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
                  | _ => rfl
                | shared =>
                  cases v with
                  | slicePtr p len =>
                    dsimp
                    cases (!MirTy.beq dstTy (.int .isize false)) with
                    | true => rfl
                    | false =>
                      dsimp
                      cases refValidInMem m1 .shared .str (.slicePtr p len) with
                      | error _ => rfl
                      | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
                  | ptr p =>
                    dsimp
                    cases (isUnsizedTy .str || !MirTy.beq dstTy .unit) with
                    | true => rfl
                    | false =>
                      dsimp
                      cases refValidInMem m1 .shared .str (.ptr p) with
                      | error _ => rfl
                      | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
                  | _ => rfl
              | _ =>
                cases v with
                | ptr p =>
                  dsimp
                  cases (isUnsizedTy _ || !MirTy.beq dstTy .unit) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases refValidInMem m1 sm _ (.ptr p) with
                    | error _ => rfl
                    | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
                | _ => rfl
            | rawPtr _ pt =>
              cases pt with
              | slice elem =>
                cases v with
                | slicePtr _ _ =>
                  dsimp
                  cases (!MirTy.beq dstTy (.int .isize false)) with
                  | true => rfl
                  | false => exact ⟨rfl, rfl, hsl, rfl⟩
                | ptr _ =>
                  dsimp
                  cases (isUnsizedTy (.slice elem) || !MirTy.beq dstTy .unit) with
                  | true => rfl
                  | false => exact ⟨rfl, rfl, hsl, rfl⟩
                | _ => rfl
              | _ =>
                cases v with
                | ptr _ =>
                  dsimp
                  cases (isUnsizedTy _ || !MirTy.beq dstTy .unit) with
                  | true => rfl
                  | false => exact ⟨rfl, rfl, hsl, rfl⟩
                | _ => rfl
            | _ => rfl
    | neg | not =>
      dsimp [evalRvalueV2, remapRvalue]
      have ho := evalPrimitiveOperandV2_remap (mem := mem) hslot hnm
      cases h1 : evalPrimitiveOperandV2 body.locals locals mem opnd with
      | error _ =>
        cases h2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact ho
        | ok _ => rw [h1, h2] at ho; exact False.elim ho
      | ok r1 =>
        cases h2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r2 =>
          rw [h1, h2] at ho
          cases r1 with | mk v1 r1 => cases r1 with | mk l1 m1 =>
          cases r2 with | mk v2 r2 => cases r2 with | mk l2 m2 =>
          let ⟨hv, hl, hsl, hm⟩ := ho
          subst hv; subst hl; subst hm
          dsimp
          cases evalUnOp _ v1 with
          | error _ => rfl
          | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
  | cast kind opnd castTy =>
    cases kind with
    | intToInt =>
      dsimp [evalRvalueV2, remapRvalue]
      have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
      cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
      | error _ =>
        cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact ho
        | ok _ => rw [h1, h2] at ho; exact False.elim ho
      | ok r1 =>
        cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r2 =>
          rw [h1, h2] at ho
          cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
          cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
          let ⟨ht, hov, hl, hsl, hm⟩ := ho
          subst ht; subst hov; subst hl; subst hm
          dsimp
          cases (!isIntLikeTy t1 || !MirTy.beq dstTy castTy) with
          | true => rfl
          | false =>
            dsimp
            cases ov1 with
            | none => rfl
            | some v =>
              dsimp
              cases evalIntToIntCast v castTy with
              | error _ => rfl
              | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
    | ptrToPtr =>
      dsimp [evalRvalueV2, remapRvalue]
      cases (!MirTy.beq dstTy castTy) with
      | true => rfl
      | false =>
        dsimp
        have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
        cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
        | error _ =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
          | error _ => rw [h1, h2] at ho; exact ho
          | ok _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r1 =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
          | error _ => rw [h1, h2] at ho; exact False.elim ho
          | ok r2 =>
            rw [h1, h2] at ho
            cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨ht, hov, hl, hsl, hm⟩ := ho
            subst ht; subst hov; subst hl; subst hm
            cases ov1 with
            | none => rfl
            | some v =>
              dsimp
              cases evalPtrToPtrCastV2 t1 v castTy with
              | error _ => rfl
              | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
    | intToPtr =>
      dsimp [evalRvalueV2, remapRvalue]
      cases (!MirTy.beq dstTy castTy) with
      | true => rfl
      | false =>
        dsimp
        cases castTy with
        | rawPtr _ pt =>
          dsimp
          cases isUnsizedTy pt with
          | true => rfl
          | false =>
            dsimp
            have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
            cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
            | error _ =>
              cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
              | error _ => rw [h1, h2] at ho; exact ho
              | ok _ => rw [h1, h2] at ho; exact False.elim ho
            | ok r1 =>
              cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
              | error _ => rw [h1, h2] at ho; exact False.elim ho
              | ok r2 =>
                rw [h1, h2] at ho
                cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
                cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
                let ⟨ht, hov, hl, hsl, hm⟩ := ho
                subst ht; subst hov; subst hl; subst hm
                cases t1 with
                | int w sg =>
                  cases w <;> cases sg <;> cases ov1 with
                  | none => rfl
                  | some v =>
                    cases v <;> first | rfl | exact ⟨rfl, rfl, hsl, rfl⟩
                | _ => cases ov1 <;> rfl
        | _ => rfl
    | unsize =>
      dsimp [evalRvalueV2, remapRvalue]
      cases (!MirTy.beq dstTy castTy) with
      | true => rfl
      | false =>
        dsimp
        have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
        cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
        | error _ =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
          | error _ => rw [h1, h2] at ho; exact ho
          | ok _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r1 =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
          | error _ => rw [h1, h2] at ho; exact False.elim ho
          | ok r2 =>
            rw [h1, h2] at ho
            cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨ht, hov, hl, hsl, hm⟩ := ho
            subst ht; subst hov; subst hl; subst hm
            cases ov1 with
            | none => rfl
            | some v =>
              cases t1 with
              | ref sm pt1 =>
                cases pt1 with
                | array se len =>
                  cases castTy with
                  | ref dm pt2 =>
                    cases pt2 with
                    | slice de =>
                      cases v with
                      | ptr p =>
                        dsimp
                        cases (!MirTy.beq se de || !Nat.blt len (Nat.pow 2 64)) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases (Mutability.beq sm .shared && Mutability.beq dm .mut) with
                          | true => rfl
                          | false =>
                            dsimp
                            cases refValidInMem m1 sm (.array se len) (.ptr p) with
                            | error _ => rfl
                            | ok _ =>
                              dsimp
                              cases refValidInMem m1 dm (.slice de) (.slicePtr p (UInt64.ofNat len)) with
                              | error _ => rfl
                              | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
                      | _ => rfl
                    | _ => rfl
                  | _ => rfl
                | _ => rfl
              | rawPtr sm pt1 =>
                cases pt1 with
                | array se len =>
                  cases castTy with
                  | rawPtr dm pt2 =>
                    cases pt2 with
                    | slice de =>
                      cases v with
                      | ptr p =>
                        dsimp
                        cases (!MirTy.beq se de || !Nat.blt len (Nat.pow 2 64)) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases (Mutability.beq sm .shared && Mutability.beq dm .mut) with
                          | true => rfl
                          | false => exact ⟨rfl, rfl, hsl, rfl⟩
                      | _ => rfl
                    | _ => rfl
                  | _ => rfl
                | _ => rfl
              | _ => rfl
    | boxAsRef =>
      dsimp [evalRvalueV2, remapRvalue]
      have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
      cases h1 : evalOperandToSlotV2 body.locals locals mem opnd with
      | error _ =>
        cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact ho
        | ok _ => rw [h1, h2] at ho; exact False.elim ho
      | ok r1 =>
        cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k opnd) with
        | error _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r2 =>
          rw [h1, h2] at ho
          cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
          cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
          let ⟨ht, hov, hl, hsl, hm⟩ := ho
          subst ht; subst hov; subst hl; subst hm
          cases ov1 with
          | none => rfl
          | some v =>
            dsimp
            cases evalCastKindV2 m1 dstTy t1 v castTy with
            | error _ => rfl
            | ok _ => exact ⟨rfl, rfl, hsl, rfl⟩
    | unsupported => rfl
  | discriminant place =>
    dsimp [evalRvalueV2, remapRvalue]
    have hemp : (remapPlace k place).projection.isEmpty = place.projection.isEmpty := by
      dsimp [remapPlace]; cases place.projection <;> rfl
    rw [hemp]
    cases place.projection.isEmpty with
    | false =>
      have hr := readPlaceV2_remap (mem := mem) (isMove := false) hslot hnm
      cases h1 : readPlaceV2 body.locals locals mem false place with
      | error _ =>
        cases h2 : readPlaceV2 (removeAt k body.locals) (removeAt k locals) mem false (remapPlace k place) with
        | error _ => rw [h1, h2] at hr; exact hr
        | ok _ => rw [h1, h2] at hr; exact False.elim hr
      | ok r1 =>
        cases h2 : readPlaceV2 (removeAt k body.locals) (removeAt k locals) mem false (remapPlace k place) with
        | error _ => rw [h1, h2] at hr; exact False.elim hr
        | ok r2 =>
          rw [h1, h2] at hr
          cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
          cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
          let ⟨ht, hov, hl, hsl, hm⟩ := hr
          subst ht; subst hov; subst hm
          dsimp
          cases t1 with
          | enum ety =>
            dsimp
            cases (!MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned)) with
            | true => rfl
            | false => exact evalDiscriminantOfVal_locals hl hsl
          | ordering =>
            cases (!MirTy.beq dstTy (.int .i8 true)) with
            | true => rfl
            | false => exact evalOrderingDiscriminantOfVal_locals hl hsl
          | option _ =>
            cases (!MirTy.beq dstTy (.int .isize true)) with
            | true => rfl
            | false => exact evalOptionDiscriminantOfVal_locals hl hsl
          | adtEnum l _ => exact evalAdtDiscriminantOfVal_locals hl hsl
          | recAdt _ defn =>
            cases defn with
            | adtEnum l _ => exact evalAdtDiscriminantOfVal_locals hl hsl
            | _ => rfl
          | _ => rfl
    | true =>
      have hne : place.localId ≠ k := place_localId_ne hnm
      dsimp [remapPlace]
      rw [getElem?_removeAt_remap body.locals k place.localId hne,
          getElem?_removeAt_remap locals k place.localId hne]
      cases MirSemantics.getElem? body.locals place.localId with
      | none => rfl
      | some srcTy =>
        cases MirSemantics.getElem? locals place.localId with
        | none => rfl
        | some slot =>
          cases slot with
          | dead | partialTuple _ => rfl
          | immediate optVal =>
            cases srcTy with
            | enum ety =>
              dsimp
              cases (!MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned)) with
              | true => rfl
              | false => exact evalDiscriminantOfVal_locals rfl hslot
            | ordering =>
              cases (!MirTy.beq dstTy (.int .i8 true)) with
              | true => rfl
              | false => exact evalOrderingDiscriminantOfVal_locals rfl hslot
            | option _ =>
              cases (!MirTy.beq dstTy (.int .isize true)) with
              | true => rfl
              | false => exact evalOptionDiscriminantOfVal_locals rfl hslot
            | adtEnum l _ => exact evalAdtDiscriminantOfVal_locals rfl hslot
            | recAdt _ defn =>
              cases defn with
              | adtEnum l _ => exact evalAdtDiscriminantOfVal_locals rfl hslot
              | _ => rfl
            | _ => rfl
          | indirect mplace =>
            cases srcTy with
            | enum ety =>
              dsimp
              cases (!MirTy.beq dstTy (.int ety.discrWidth ety.discrSigned)) with
              | true => rfl
              | false =>
                dsimp
                cases loadIndirectV2 mem (.enum ety) mplace with
                | error _ => rfl
                | ok ov => exact evalDiscriminantOfVal_locals rfl hslot
            | ordering =>
              cases (!MirTy.beq dstTy (.int .i8 true)) with
              | true => rfl
              | false =>
                dsimp
                cases loadIndirectV2 mem .ordering mplace with
                | error _ => rfl
                | ok ov => exact evalOrderingDiscriminantOfVal_locals rfl hslot
            | option inner =>
              cases (!MirTy.beq dstTy (.int .isize true)) with
              | true => rfl
              | false =>
                dsimp
                cases loadIndirectV2 mem (.option inner) mplace with
                | error _ => rfl
                | ok ov => exact evalOptionDiscriminantOfVal_locals rfl hslot
            | adtEnum l vs =>
              dsimp
              cases loadIndirectV2 mem (.adtEnum l vs) mplace with
              | error _ => rfl
              | ok ov => exact evalAdtDiscriminantOfVal_locals rfl hslot
            | recAdt id defn =>
              cases defn with
              | adtEnum l vs =>
                dsimp
                cases loadIndirectV2 mem (.recAdt id (.adtEnum l vs)) mplace with
                | error _ => rfl
                | ok ov => exact evalAdtDiscriminantOfVal_locals rfl hslot
              | _ => rfl
            | _ => rfl
  | ref reqMut place => exact evalRefRvalueV2_remap hslot hnm
  | addressOf reqMut place => exact evalAddressOfRvalueV2_remap hslot hnm
  | fakeAddressOf place => exact evalFakeAddressOfRvalueV2_remap hslot hnm
  | aggregateTuple fields =>
    dsimp [evalRvalueV2, remapRvalue]
    cases dstTy with
    | unit =>
      have hemp : (fields.map (remapOperand k)).isEmpty = fields.isEmpty := by
        cases fields <;> rfl
      rw [hemp]
      cases fields.isEmpty with
      | true => exact ⟨rfl, rfl, hslot, rfl⟩
      | false => rfl
    | tuple fieldTys =>
      have ha := evalArgOperandsV2_remap fields locals mem hslot hnm
      cases h1 : evalArgOperandsV2 body.locals locals mem fields with
      | error _ =>
        cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (fields.map (remapOperand k)) with
        | error _ => rw [h1, h2] at ha; exact ha
        | ok _ => rw [h1, h2] at ha; exact False.elim ha
      | ok r1 =>
        cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (fields.map (remapOperand k)) with
        | error _ => rw [h1, h2] at ha; exact False.elim ha
        | ok r2 =>
          rw [h1, h2] at ha
          cases r1 with | mk vs1 r1 => cases r1 with | mk l1 m1 =>
          cases r2 with | mk vs2 r2 => cases r2 with | mk l2 m2 =>
          let ⟨hvs, hl, hsl, hm⟩ := ha
          subst hvs; subst hl; subst hm
          dsimp
          cases (!checkValV2List (argValues vs1) fieldTys) with
          | true => rfl
          | false => exact ⟨rfl, rfl, hsl, rfl⟩
    | _ => rfl
  | aggregateArray elemTy elems =>
    dsimp [evalRvalueV2, remapRvalue]
    rw [list_length_map]
    cases dstTy with
    | array dstElem dstLen =>
      dsimp
      cases (!MirTy.beq elemTy dstElem || !Nat.beq elems.length dstLen) with
      | true => rfl
      | false =>
        dsimp
        have ha := evalArgOperandsV2_remap elems locals mem hslot hnm
        cases h1 : evalArgOperandsV2 body.locals locals mem elems with
        | error _ =>
          cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (elems.map (remapOperand k)) with
          | error _ => rw [h1, h2] at ha; exact ha
          | ok _ => rw [h1, h2] at ha; exact False.elim ha
        | ok r1 =>
          cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (elems.map (remapOperand k)) with
          | error _ => rw [h1, h2] at ha; exact False.elim ha
          | ok r2 =>
            rw [h1, h2] at ha
            cases r1 with | mk vs1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk vs2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨hvs, hl, hsl, hm⟩ := ha
            subst hvs; subst hl; subst hm
            dsimp
            cases (!checkValUniformV2 (fun v => checkValV2 v dstElem) (argValues vs1)) with
            | true => rfl
            | false => exact ⟨rfl, rfl, hsl, rfl⟩
    | _ => rfl
  | repeat_ op elemTy count =>
    dsimp [evalRvalueV2, remapRvalue]
    cases dstTy with
    | array dstElem dstLen =>
      dsimp
      cases (!MirTy.beq elemTy dstElem || !Nat.beq count dstLen) with
      | true => rfl
      | false =>
        dsimp
        have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
        cases h1 : evalOperandToSlotV2 body.locals locals mem op with
        | error _ =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k op) with
          | error _ => rw [h1, h2] at ho; exact ho
          | ok _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r1 =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k op) with
          | error _ => rw [h1, h2] at ho; exact False.elim ho
          | ok r2 =>
            rw [h1, h2] at ho
            cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨ht, hov, hl, hsl, hm⟩ := ho
            subst ht; subst hov; subst hl; subst hm
            dsimp
            cases (!MirTy.beq t1 elemTy) with
            | true => rfl
            | false =>
              dsimp
              cases ov1 with
              | none => rfl
              | some v =>
                dsimp
                cases (!checkValV2 v elemTy) with
                | true => rfl
                | false => exact ⟨rfl, rfl, hsl, rfl⟩
    | _ => rfl
  | aggregateRangeTo elemTy endOp =>
    dsimp [evalRvalueV2, remapRvalue]
    cases elemTy with
    | int w sg =>
      cases w <;> cases sg <;> first | rfl | dsimp
      cases (!MirTy.beq dstTy (.rangeTo (.int .isize false))) with
      | true => rfl
      | false =>
        dsimp
        have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
        cases h1 : evalOperandToSlotV2 body.locals locals mem endOp with
        | error _ =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k endOp) with
          | error _ => rw [h1, h2] at ho; exact ho
          | ok _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r1 =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k endOp) with
          | error _ => rw [h1, h2] at ho; exact False.elim ho
          | ok r2 =>
            rw [h1, h2] at ho
            cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨ht, hov, hl, hsl, hm⟩ := ho
            subst ht; subst hov; subst hl; subst hm
            cases t1 with
            | int w' sg' =>
              cases w' <;> cases sg' <;> cases ov1 with
              | none => rfl
              | some v =>
                cases v <;> first | rfl | exact ⟨rfl, rfl, hsl, rfl⟩
            | _ => cases ov1 <;> rfl
    | _ => rfl
  | aggregateRangeFrom elemTy startOp =>
    dsimp [evalRvalueV2, remapRvalue]
    cases elemTy with
    | int w sg =>
      cases w <;> cases sg <;> first | rfl | dsimp
      cases (!MirTy.beq dstTy (.rangeFrom (.int .isize false))) with
      | true => rfl
      | false =>
        dsimp
        have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
        cases h1 : evalOperandToSlotV2 body.locals locals mem startOp with
        | error _ =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k startOp) with
          | error _ => rw [h1, h2] at ho; exact ho
          | ok _ => rw [h1, h2] at ho; exact False.elim ho
        | ok r1 =>
          cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k startOp) with
          | error _ => rw [h1, h2] at ho; exact False.elim ho
          | ok r2 =>
            rw [h1, h2] at ho
            cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨ht, hov, hl, hsl, hm⟩ := ho
            subst ht; subst hov; subst hl; subst hm
            cases t1 with
            | int w' sg' =>
              cases w' <;> cases sg' <;> cases ov1 with
              | none => rfl
              | some v =>
                cases v <;> first | rfl | exact ⟨rfl, rfl, hsl, rfl⟩
            | _ => cases ov1 <;> rfl
    | _ => rfl
  | aggregateRange elemTy startOp endOp =>
    dsimp [rvalueMentionsLocalV2] at hnm
    cases hs_nm : operandMentionsLocalV2 k startOp with
    | true => rw [hs_nm] at hnm; cases hnm
    | false =>
      rw [hs_nm] at hnm
      dsimp [evalRvalueV2, remapRvalue]
      cases elemTy with
      | int w sg =>
        cases w <;> cases sg <;> first | rfl | dsimp
        cases (!MirTy.beq dstTy (.range (.int .isize false))) with
        | true => rfl
        | false =>
          dsimp
          have ho1 := evalOperandToSlotV2_remap (mem := mem) hslot hs_nm
          cases h1 : evalOperandToSlotV2 body.locals locals mem startOp with
          | error _ =>
            cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k startOp) with
            | error _ => rw [h1, h2] at ho1; exact ho1
            | ok _ => rw [h1, h2] at ho1; exact False.elim ho1
          | ok r1 =>
            cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k startOp) with
            | error _ => rw [h1, h2] at ho1; exact False.elim ho1
            | ok r2 =>
              rw [h1, h2] at ho1
              cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
              cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
              let ⟨ht, hov, hl, hsl, hm⟩ := ho1
              subst ht; subst hov; subst hl; subst hm
              cases t1 with
              | int w' sg' =>
                cases w' with
                | isize =>
                  cases sg' with
                  | true => cases ov1 <;> rfl
                  | false =>
                    cases ov1 with
                    | none => rfl
                    | some v =>
                      cases v with
                      | scalar _ =>
                        dsimp
                        have ho2 := evalOperandToSlotV2_remap (mem := m1) hsl hnm
                        cases hr1 : evalOperandToSlotV2 body.locals l1 m1 endOp with
                        | error _ =>
                          cases hr2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k l1) m1 (remapOperand k endOp) with
                          | error _ => rw [hr1, hr2] at ho2; exact ho2
                          | ok _ => rw [hr1, hr2] at ho2; exact False.elim ho2
                        | ok s1 =>
                          cases hr2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k l1) m1 (remapOperand k endOp) with
                          | error _ => rw [hr1, hr2] at ho2; exact False.elim ho2
                          | ok s2 =>
                            rw [hr1, hr2] at ho2
                            cases s1 with | mk st1 s1 => cases s1 with | mk sov1 s1 => cases s1 with | mk sl1 sm1 =>
                            cases s2 with | mk st2 s2 => cases s2 with | mk sov2 s2 => cases s2 with | mk sl2 sm2 =>
                            let ⟨hst, hsov, hsloc, hssl, hsm⟩ := ho2
                            subst hst; subst hsov; subst hsloc; subst hsm
                            cases st1 with
                            | int w'' sg'' =>
                              cases w'' with
                              | isize =>
                                cases sg'' with
                                | true => cases sov1 <;> rfl
                                | false =>
                                  cases sov1 with
                                  | none => rfl
                                  | some v2 =>
                                    cases v2 with
                                    | scalar _ => exact ⟨rfl, rfl, hssl, rfl⟩
                                    | _ => rfl
                              | _ => cases sov1 <;> rfl
                            | _ => cases sov1 <;> rfl
                      | _ => rfl
                | _ => cases ov1 <;> rfl
              | _ => cases ov1 <;> rfl
      | _ => rfl
  | aggregateOption variantIdx innerTy payload =>
    dsimp [evalRvalueV2, remapRvalue]
    cases (!MirTy.beq dstTy (.option innerTy)) with
    | true => rfl
    | false =>
      dsimp
      cases variantIdx with
      | zero =>
        cases payload with
        | none => exact ⟨rfl, rfl, hslot, rfl⟩
        | some _ => rfl
      | succ vn =>
        cases vn with
        | succ _ => rfl
        | zero =>
          cases payload with
          | none => rfl
          | some pOp =>
            change match (match evalOperandToSlotV2 body.locals locals mem pOp with
                          | .error err => Except.error err
                          | .ok (pTy, some pVal, locals1, mem1) =>
                            if !MirTy.beq pTy innerTy || !checkValV2 pVal innerTy then Except.error FaultKind.unsupported
                            else Except.ok (Val.optionVal (some pVal), locals1, mem1)
                          | .ok (_, none, _, _) => Except.error FaultKind.undefined),
                         (match evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k pOp) with
                          | .error err => Except.error err
                          | .ok (pTy, some pVal, locals1, mem1) =>
                            if !MirTy.beq pTy innerTy || !checkValV2 pVal innerTy then Except.error FaultKind.unsupported
                            else Except.ok (Val.optionVal (some pVal), locals1, mem1)
                          | .ok (_, none, _, _) => Except.error FaultKind.undefined) with
                   | .ok (v1, l1, m1), .ok (v2, l2, m2) =>
                     v1 = v2 ∧ removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
                   | .error f1, .error f2 => f1 = f2
                   | _, _ => False
            have ho := evalOperandToSlotV2_remap (mem := mem) hslot hnm
            cases h1 : evalOperandToSlotV2 body.locals locals mem pOp with
            | error _ =>
              cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k pOp) with
              | error _ => rw [h1, h2] at ho; exact ho
              | ok _ => rw [h1, h2] at ho; exact False.elim ho
            | ok r1 =>
              cases h2 : evalOperandToSlotV2 (removeAt k body.locals) (removeAt k locals) mem (remapOperand k pOp) with
              | error _ => rw [h1, h2] at ho; exact False.elim ho
              | ok r2 =>
                rw [h1, h2] at ho
                cases r1 with | mk t1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
                cases r2 with | mk t2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
                let ⟨ht, hov, hl, hsl, hm⟩ := ho
                subst ht; subst hov; subst hl; subst hm
                cases ov1 with
                | none => rfl
                | some pv =>
                  dsimp
                  cases (!MirTy.beq t1 innerTy || !checkValV2 pv innerTy) with
                  | true => rfl
                  | false => exact ⟨rfl, rfl, hsl, rfl⟩
  | aggregateStruct structTy fields =>
    dsimp [evalRvalueV2, remapRvalue]
    cases structTy with
    | struct_ sLay fieldTys =>
      dsimp
      cases (!MirTy.beq dstTy (.struct_ sLay fieldTys)) with
      | true => rfl
      | false =>
        dsimp
        have ha := evalArgOperandsV2_remap fields locals mem hslot hnm
        cases h1 : evalArgOperandsV2 body.locals locals mem fields with
        | error _ =>
          cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (fields.map (remapOperand k)) with
          | error _ => rw [h1, h2] at ha; exact ha
          | ok _ => rw [h1, h2] at ha; exact False.elim ha
        | ok r1 =>
          cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (fields.map (remapOperand k)) with
          | error _ => rw [h1, h2] at ha; exact False.elim ha
          | ok r2 =>
            rw [h1, h2] at ha
            cases r1 with | mk vs1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk vs2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨hvs, hl, hsl, hm⟩ := ha
            subst hvs; subst hl; subst hm
            dsimp
            cases (!typedArgsMatchV2 vs1 fieldTys || !checkValV2List (argValues vs1) fieldTys) with
            | true => rfl
            | false => exact ⟨rfl, rfl, hsl, rfl⟩
    | recAdt id defn =>
      dsimp
      cases unfoldRecV2 id defn with
      | struct_ _ fieldTys =>
        dsimp
        cases (!MirTy.beq dstTy (.recAdt id defn)) with
        | true => rfl
        | false =>
          dsimp
          have ha := evalArgOperandsV2_remap fields locals mem hslot hnm
          cases h1 : evalArgOperandsV2 body.locals locals mem fields with
          | error _ =>
            cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (fields.map (remapOperand k)) with
            | error _ => rw [h1, h2] at ha; exact ha
            | ok _ => rw [h1, h2] at ha; exact False.elim ha
          | ok r1 =>
            cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (fields.map (remapOperand k)) with
            | error _ => rw [h1, h2] at ha; exact False.elim ha
            | ok r2 =>
              rw [h1, h2] at ha
              cases r1 with | mk vs1 r1 => cases r1 with | mk l1 m1 =>
              cases r2 with | mk vs2 r2 => cases r2 with | mk l2 m2 =>
              let ⟨hvs, hl, hsl, hm⟩ := ha
              subst hvs; subst hl; subst hm
              dsimp
              cases (!typedArgsMatchV2 vs1 fieldTys || !checkValV2List (argValues vs1) fieldTys) with
              | true => rfl
              | false => exact ⟨rfl, rfl, hsl, rfl⟩
      | _ => rfl
    | _ => rfl
  | aggregateAdtEnum enumTy vi fields =>
    dsimp [evalRvalueV2, remapRvalue]
    cases adtVariantsV2 enumTy with
    | none => exact evalFieldlessEnumAggregateV2_locals rfl hslot
    | some vs =>
      cases layoutOfTyV2 enumTy with
      | none => exact evalFieldlessEnumAggregateV2_locals rfl hslot
      | some _ =>
        dsimp
        cases MirSemantics.getElem? vs vi with
        | none => rfl
        | some vt =>
          cases vt with
          | struct_ _ fieldTys =>
            dsimp
            cases (!MirTy.beq dstTy enumTy) with
            | true => rfl
            | false =>
              dsimp
              have ha := evalArgOperandsV2_remap fields locals mem hslot hnm
              cases h1 : evalArgOperandsV2 body.locals locals mem fields with
              | error _ =>
                cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (fields.map (remapOperand k)) with
                | error _ => rw [h1, h2] at ha; exact ha
                | ok _ => rw [h1, h2] at ha; exact False.elim ha
              | ok r1 =>
                cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k locals) mem (fields.map (remapOperand k)) with
                | error _ => rw [h1, h2] at ha; exact False.elim ha
                | ok r2 =>
                  rw [h1, h2] at ha
                  cases r1 with | mk vs1 r1 => cases r1 with | mk l1 m1 =>
                  cases r2 with | mk vs2 r2 => cases r2 with | mk l2 m2 =>
                  let ⟨hvs, hl, hsl, hm⟩ := ha
                  subst hvs; subst hl; subst hm
                  dsimp
                  cases (!typedArgsMatchV2 vs1 fieldTys || !checkValV2List (argValues vs1) fieldTys) with
                  | true => rfl
                  | false => exact ⟨rfl, rfl, hsl, rfl⟩
          | _ => rfl
  | aggregateOrdering tagBits =>
    dsimp [evalRvalueV2, remapRvalue]
    cases (!MirTy.beq dstTy .ordering) with
    | true => rfl
    | false =>
      dsimp
      cases orderingOfTagBits tagBits with
      | none => rfl
      | some _ => exact ⟨rfl, rfl, hslot, rfl⟩
  | unsupported => rfl

/-- Remap local indices stored inside a resolved `PlaceDestV2`. -/
noncomputable def remapPlaceDestV2 (k : LocalId) : PlaceDestV2 → PlaceDestV2
  | .local lid => .local (remapLocalId k lid)
  | .localProj lid baseTy projs => .localProj (remapLocalId k lid) baseTy projs
  | .indirectProj leafTy mp subOff => .indirectProj leafTy mp subOff
  | .deref pt lay pv => .deref pt lay pv
  | .derefProjected pt ptLay leafTy subOff pv =>
    .derefProjected pt ptLay leafTy subOff pv
  | .derefSlice leafTy aid off => .derefSlice leafTy aid off

/-- Predicate asserting a resolved `PlaceDestV2` does not reference local
`k`. -/
def placeDestNeK (k : LocalId) : PlaceDestV2 → Prop
  | .local lid => lid ≠ k
  | .localProj lid _ _ => lid ≠ k
  | .indirectProj _ _ _ | .deref _ _ _ | .derefProjected _ _ _ _ _
  | .derefSlice _ _ _ => True

private theorem resolvePlaceDestV2_nonDeref_remap {bodyLocals : List MirTy}
    {locals : List LocalSlot} {k : LocalId} {lid : LocalId} {dstTy : MirTy}
    {projs : List ProjectionElem} (hne : lid ≠ k) :
    match (match MirSemantics.getElem? bodyLocals lid, MirSemantics.getElem? locals lid with
           | some _, some .dead => Except.error FaultKind.undefined
           | some baseTy, some (.immediate _) =>
             match validatePlaceProjV2 baseTy projs with
             | .error err => .error err
             | .ok leafTy =>
               if !MirTy.beq leafTy dstTy then .error .unsupported
               else .ok (PlaceDestV2.localProj lid baseTy projs)
           | some baseTy, some (.indirect mplace) =>
             match projectMemoryLayoutV2 baseTy projs with
             | .error err => .error err
             | .ok (leafTy, subOff) =>
               if !MirTy.beq leafTy dstTy then .error .unsupported
               else .ok (PlaceDestV2.indirectProj leafTy mplace subOff)
           | some _, some (.partialTuple _) => .error .unsupported
           | _, _ => .error .unsupported),
          (match MirSemantics.getElem? (removeAt k bodyLocals) (remapLocalId k lid),
                 MirSemantics.getElem? (removeAt k locals) (remapLocalId k lid) with
           | some _, some .dead => Except.error FaultKind.undefined
           | some baseTy, some (.immediate _) =>
             match validatePlaceProjV2 baseTy projs with
             | .error err => .error err
             | .ok leafTy =>
               if !MirTy.beq leafTy dstTy then .error .unsupported
               else .ok (PlaceDestV2.localProj (remapLocalId k lid) baseTy projs)
           | some baseTy, some (.indirect mplace) =>
             match projectMemoryLayoutV2 baseTy projs with
             | .error err => .error err
             | .ok (leafTy, subOff) =>
               if !MirTy.beq leafTy dstTy then .error .unsupported
               else .ok (PlaceDestV2.indirectProj leafTy mplace subOff)
           | some _, some (.partialTuple _) => .error .unsupported
           | _, _ => .error .unsupported) with
    | .ok d1, .ok d2 => d2 = remapPlaceDestV2 k d1 ∧ placeDestNeK k d1
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  rw [getElem?_removeAt_remap bodyLocals k lid hne,
      getElem?_removeAt_remap locals k lid hne]
  cases MirSemantics.getElem? bodyLocals lid with
  | none => rfl
  | some baseTy =>
    cases MirSemantics.getElem? locals lid with
    | none => rfl
    | some slot =>
      cases slot with
      | dead | partialTuple _ => rfl
      | immediate _ =>
        dsimp
        cases validatePlaceProjV2 baseTy projs with
        | error _ => rfl
        | ok lt =>
          dsimp
          cases (!MirTy.beq lt dstTy) with
          | true => rfl
          | false => exact ⟨rfl, hne⟩
      | indirect mplace =>
        dsimp
        cases projectMemoryLayoutV2 baseTy projs with
        | error _ => rfl
        | ok pair =>
          cases pair with | mk lt subOff =>
          dsimp
          cases (!MirTy.beq lt dstTy) with
          | true => rfl
          | false => exact ⟨rfl, trivial⟩

theorem resolvePlaceDestV2_remap {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {dst : Place} {dstTy : MirTy}
    (hnm : placeMentionsLocalV2 k dst = false) :
    match resolvePlaceDestV2 bodyLocals locals mem dst dstTy,
          resolvePlaceDestV2 (removeAt k bodyLocals) (removeAt k locals) mem (remapPlace k dst) dstTy with
    | .ok d1, .ok d2 => d2 = remapPlaceDestV2 k d1 ∧ placeDestNeK k d1
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [placeMentionsLocalV2] at hnm
  cases hl : Nat.beq dst.localId k with
  | true => rw [hl] at hnm; cases hnm
  | false =>
    rw [hl] at hnm
    have hne : dst.localId ≠ k := (nat_beq_false_iff _ _).mp hl
    dsimp [resolvePlaceDestV2, remapPlace]
    cases hpr : dst.projection with
    | nil =>
      exact ⟨rfl, hne⟩
    | cons e rest =>
      rw [hpr] at hnm
      have hres := resolveIndexProjsV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem)
        (e :: rest) hnm
      dsimp [List.map, remapProjElem] at hres; dsimp [List.map, remapProjElem]
      rw [hres]
      cases resolveIndexProjsV2 bodyLocals locals mem (e :: rest) with
      | error _ => rfl
      | ok projs =>
        cases projs with
        | nil => exact ⟨rfl, hne⟩
        | cons pe prest =>
          cases pe with
          | deref =>
            cases prest with
            | nil =>
              rw [getElem?_removeAt_remap bodyLocals k dst.localId hne,
                  getElem?_removeAt_remap locals k dst.localId hne]
              cases MirSemantics.getElem? bodyLocals dst.localId with
              | none => rfl
              | some ptrTy =>
                cases MirSemantics.getElem? locals dst.localId with
                | none => rfl
                | some slot =>
                  cases ptrTy with
                  | ref ptrMut pt | rawPtr ptrMut pt =>
                    cases slot with
                    | dead => rfl
                    | partialTuple _ =>
                      dsimp
                      cases (isUnsizedTy pt || !MirTy.beq pt dstTy) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases (!Mutability.beq ptrMut .mut) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases layoutOfTyV2 pt <;> rfl
                    | immediate ov =>
                      dsimp
                      cases (isUnsizedTy pt || !MirTy.beq pt dstTy) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases (!Mutability.beq ptrMut .mut) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases layoutOfTyV2 pt with
                          | none => rfl
                          | some lay =>
                            dsimp
                            cases ov with
                            | none => rfl
                            | some v =>
                              cases v with
                              | ptr pv => exact ⟨rfl, trivial⟩
                              | _ => rfl
                    | indirect mplace =>
                      dsimp
                      cases (isUnsizedTy pt || !MirTy.beq pt dstTy) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases (!Mutability.beq ptrMut .mut) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases layoutOfTyV2 pt with
                          | none => rfl
                          | some lay =>
                            dsimp
                            cases loadIndirectV2 mem _ mplace with
                            | error _ => rfl
                            | ok ov =>
                              cases ov with
                              | none => rfl
                              | some v =>
                                cases v with
                                | ptr pv => exact ⟨rfl, trivial⟩
                                | _ => rfl
                  | _ => cases slot <;> rfl
            | cons p2 pr2 =>
              rw [getElem?_removeAt_remap bodyLocals k dst.localId hne,
                  getElem?_removeAt_remap locals k dst.localId hne]
              cases MirSemantics.getElem? bodyLocals dst.localId with
              | none => rfl
              | some ptrTy =>
                cases MirSemantics.getElem? locals dst.localId with
                | none => rfl
                | some slot =>
                  cases ptrTy with
                  | ref ptrMut pt | rawPtr ptrMut pt =>
                    cases slot with
                    | dead => rfl
                    | partialTuple _ =>
                      dsimp
                      cases isUnsizedTy pt with
                      | true =>
                        dsimp
                        cases (!Mutability.beq ptrMut .mut) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases pt <;> rfl
                      | false =>
                        dsimp
                        cases (!Mutability.beq ptrMut .mut) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases layoutOfTyV2 pt with
                          | none => rfl
                          | some ptLay =>
                            cases projectMemoryLayoutV2 pt (p2 :: pr2) with
                            | error _ => rfl
                            | ok pair =>
                              cases pair with | mk lt subOff =>
                              dsimp
                              cases (!MirTy.beq lt dstTy) <;> rfl
                    | immediate ov =>
                      dsimp
                      cases isUnsizedTy pt with
                      | true =>
                        dsimp
                        cases (!Mutability.beq ptrMut .mut) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases pt with
                          | slice elem =>
                            dsimp
                            cases ov with
                            | none => rfl
                            | some v =>
                              cases v with
                              | slicePtr p len =>
                                dsimp
                                cases sliceElemAddrV2 mem elem p len.toNat (p2 :: pr2) with
                                | error _ => rfl
                                | ok res =>
                                  cases res with | mk lt res => cases res with | mk aid off =>
                                  dsimp
                                  cases (!MirTy.beq lt dstTy) with
                                  | true => rfl
                                  | false => exact ⟨rfl, trivial⟩
                              | _ => rfl
                          | _ => rfl
                      | false =>
                        dsimp
                        cases (!Mutability.beq ptrMut .mut) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases layoutOfTyV2 pt with
                          | none => rfl
                          | some ptLay =>
                            cases projectMemoryLayoutV2 pt (p2 :: pr2) with
                            | error _ => rfl
                            | ok pair =>
                              cases pair with | mk lt subOff =>
                              dsimp
                              cases (!MirTy.beq lt dstTy) with
                              | true => rfl
                              | false =>
                                dsimp
                                cases ov with
                                | none => rfl
                                | some v =>
                                  cases v with
                                  | ptr pv => exact ⟨rfl, trivial⟩
                                  | _ => rfl
                    | indirect mplace =>
                      dsimp
                      cases isUnsizedTy pt with
                      | true =>
                        dsimp
                        cases (!Mutability.beq ptrMut .mut) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases pt with
                          | slice elem =>
                            dsimp
                            cases loadIndirectV2 mem _ mplace with
                            | error _ => rfl
                            | ok ov =>
                              cases ov with
                              | none => rfl
                              | some v =>
                                cases v with
                                | slicePtr p len =>
                                  dsimp
                                  cases sliceElemAddrV2 mem elem p len.toNat (p2 :: pr2) with
                                  | error _ => rfl
                                  | ok res =>
                                    cases res with | mk lt res => cases res with | mk aid off =>
                                    dsimp
                                    cases (!MirTy.beq lt dstTy) with
                                    | true => rfl
                                    | false => exact ⟨rfl, trivial⟩
                                | _ => rfl
                          | _ => rfl
                      | false =>
                        dsimp
                        cases (!Mutability.beq ptrMut .mut) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases layoutOfTyV2 pt with
                          | none => rfl
                          | some ptLay =>
                            cases projectMemoryLayoutV2 pt (p2 :: pr2) with
                            | error _ => rfl
                            | ok pair =>
                              cases pair with | mk lt subOff =>
                              dsimp
                              cases (!MirTy.beq lt dstTy) with
                              | true => rfl
                              | false =>
                                dsimp
                                cases loadIndirectV2 mem _ mplace with
                                | error _ => rfl
                                | ok ov =>
                                  cases ov with
                                  | none => rfl
                                  | some v =>
                                    cases v with
                                    | ptr pv => exact ⟨rfl, trivial⟩
                                    | _ => rfl
                  | _ => cases slot <;> rfl
          | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
            rw [getElem?_removeAt_remap bodyLocals k dst.localId hne,
                getElem?_removeAt_remap locals k dst.localId hne]
            cases MirSemantics.getElem? bodyLocals dst.localId with
            | none => rfl
            | some baseTy =>
              cases MirSemantics.getElem? locals dst.localId with
              | none => rfl
              | some slot =>
                cases slot with
                | dead | partialTuple _ => rfl
                | immediate _ =>
                  dsimp
                  cases validatePlaceProjV2 baseTy _ with
                  | error _ => rfl
                  | ok lt =>
                    dsimp
                    cases (!MirTy.beq lt dstTy) with
                    | true => rfl
                    | false => exact ⟨rfl, hne⟩
                | indirect mplace =>
                  dsimp
                  cases projectMemoryLayoutV2 baseTy _ with
                  | error _ => rfl
                  | ok pair =>
                    cases pair with | mk lt subOff =>
                    dsimp
                    cases (!MirTy.beq lt dstTy) with
                    | true => rfl
                    | false => exact ⟨rfl, trivial⟩

theorem writePlaceDestV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {dest : PlaceDestV2} {dstTy : MirTy}
    {val : Val} (hslot : UnitSlotInv body k locals) (hdne : placeDestNeK k dest) :
    match writePlaceDestV2 locals mem dest dstTy val,
          writePlaceDestV2 (removeAt k locals) mem (remapPlaceDestV2 k dest) dstTy val with
    | .ok (l1, m1), .ok (l2, m2) =>
      removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [writePlaceDestV2]
  cases (!checkValV2 val dstTy) with
  | true => rfl
  | false =>
    dsimp
    cases dest with
    | «local» lid =>
      dsimp [remapPlaceDestV2]
      dsimp [placeDestNeK] at hdne
      rw [getElem?_removeAt_remap locals k lid hdne]
      cases MirSemantics.getElem? locals lid with
      | none => rfl
      | some slot =>
        cases slot with
        | dead => rfl
        | immediate _ | partialTuple _ =>
          have hs := setElem?_removeAt_sim (v := .immediate (some val)) hslot hdne
          cases h1 : MirSemantics.setElem? locals lid (.immediate (some val)) with
          | none =>
            cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (.immediate (some val)) with
            | none => rfl
            | some _ => rw [h1, h2] at hs; exact False.elim hs
          | some l1 =>
            cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (.immediate (some val)) with
            | none => rw [h1, h2] at hs; exact False.elim hs
            | some l2 => rw [h1, h2] at hs; exact ⟨hs.1, hs.2, rfl⟩
        | indirect mplace =>
          dsimp
          cases storeIndirectV2 mem dstTy mplace val with
          | error _ => rfl
          | ok _ => exact ⟨rfl, hslot, rfl⟩
    | localProj lid baseTy projs =>
      dsimp [remapPlaceDestV2]
      dsimp [placeDestNeK] at hdne
      rw [getElem?_removeAt_remap locals k lid hdne]
      cases MirSemantics.getElem? locals lid with
      | none => rfl
      | some slot =>
        cases slot with
        | dead | partialTuple _ => rfl
        | immediate ov =>
          cases ov with
          | none => rfl
          | some oldVal =>
            dsimp
            cases updateValAtProjV2 baseTy oldVal projs val with
            | error _ => rfl
            | ok updated =>
              dsimp
              have hs := setElem?_removeAt_sim (v := .immediate (some updated)) hslot hdne
              cases h1 : MirSemantics.setElem? locals lid (.immediate (some updated)) with
              | none =>
                cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (.immediate (some updated)) with
                | none => rfl
                | some _ => rw [h1, h2] at hs; exact False.elim hs
              | some l1 =>
                cases h2 : MirSemantics.setElem? (removeAt k locals) (remapLocalId k lid) (.immediate (some updated)) with
                | none => rw [h1, h2] at hs; exact False.elim hs
                | some l2 => rw [h1, h2] at hs; exact ⟨hs.1, hs.2, rfl⟩
        | indirect mplace =>
          dsimp
          cases projectMemoryLayoutV2 baseTy projs with
          | error _ => rfl
          | ok pair =>
            cases pair with | mk lt subOff =>
            dsimp
            cases (!MirTy.beq lt dstTy) with
            | true => rfl
            | false =>
              dsimp
              cases storeIndirectV2 mem lt ⟨mplace.allocId, mplace.offset + subOff⟩ val with
              | error _ => rfl
              | ok _ => exact ⟨rfl, hslot, rfl⟩
    | indirectProj leafTy mplace subOff =>
      dsimp [remapPlaceDestV2]
      cases storeIndirectV2 mem leafTy ⟨mplace.allocId, mplace.offset + subOff⟩ val with
      | error _ => rfl
      | ok _ => exact ⟨rfl, hslot, rfl⟩
    | deref pt lay pv =>
      dsimp [remapPlaceDestV2]
      cases pv.allocId with
      | none =>
        dsimp
        cases (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 lay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 lay.alignLog2)) 0) with
        | true => rfl
        | false =>
          dsimp
          cases encodeValV2 profileV2TargetEndian pt val with
          | error _ => rfl
          | ok bs =>
            cases bs with
            | nil => exact ⟨rfl, hslot, rfl⟩
            | cons _ _ => rfl
      | some aid =>
        dsimp
        cases findAllocation aid mem.allocations with
        | none => rfl
        | some a =>
          dsimp
          cases (Nat.blt 0 lay.size && (!a.live || !Mutability.beq a.mutability .mut)) with
          | true => rfl
          | false =>
            dsimp
            cases storeIndirectV2 mem pt ⟨aid, pv.offsetBytes.toNat⟩ val with
            | error _ => rfl
            | ok _ => exact ⟨rfl, hslot, rfl⟩
    | derefProjected _pt ptLay leafTy subOff pv =>
      dsimp [remapPlaceDestV2]
      cases pv.allocId with
      | none =>
        dsimp
        cases (Nat.beq pv.offsetBytes.toNat 0 || Nat.blt 0 ptLay.size ||
            !Nat.beq (Nat.mod pv.offsetBytes.toNat (Nat.pow 2 ptLay.alignLog2)) 0) with
        | true => rfl
        | false =>
          dsimp
          cases encodeValV2 profileV2TargetEndian leafTy val with
          | error _ => rfl
          | ok bs =>
            cases bs with
            | nil => exact ⟨rfl, hslot, rfl⟩
            | cons _ _ => rfl
      | some aid =>
        dsimp
        cases findAllocation aid mem.allocations with
        | none => rfl
        | some a =>
          dsimp
          cases (!a.live || !isInBounds a pv.offsetBytes.toNat ptLay.size ||
              !isAligned a pv.offsetBytes.toNat ptLay.alignLog2) with
          | true => rfl
          | false =>
            dsimp
            cases storeIndirectV2 mem leafTy ⟨aid, pv.offsetBytes.toNat + subOff⟩ val with
            | error _ => rfl
            | ok _ => exact ⟨rfl, hslot, rfl⟩
    | derefSlice leafTy aid off =>
      dsimp [remapPlaceDestV2]
      cases findAllocation aid mem.allocations with
      | none => rfl
      | some a =>
        dsimp
        cases (!a.live) with
        | true => rfl
        | false =>
          dsimp
          cases storeIndirectV2 mem leafTy ⟨aid, off⟩ val with
          | error _ => rfl
          | ok _ => exact ⟨rfl, hslot, rfl⟩

theorem writePlaceV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {dst : Place} {dstTy : MirTy} {val : Val}
    (hslot : UnitSlotInv body k locals)
    (hnm : placeMentionsLocalV2 k dst = false) :
    match writePlaceV2 body.locals locals mem dst dstTy val,
          writePlaceV2 (removeAt k body.locals) (removeAt k locals) mem (remapPlace k dst) dstTy val with
    | .ok (l1, m1), .ok (l2, m2) =>
      removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [writePlaceV2]
  have hres := resolvePlaceDestV2_remap (bodyLocals := body.locals) (locals := locals)
    (mem := mem) (dstTy := dstTy) hnm
  cases h1 : resolvePlaceDestV2 body.locals locals mem dst dstTy with
  | error _ =>
    cases h2 : resolvePlaceDestV2 (removeAt k body.locals) (removeAt k locals) mem (remapPlace k dst) dstTy with
    | error _ => rw [h1, h2] at hres; exact hres
    | ok _ => rw [h1, h2] at hres; exact False.elim hres
  | ok d1 =>
    cases h2 : resolvePlaceDestV2 (removeAt k body.locals) (removeAt k locals) mem (remapPlace k dst) dstTy with
    | error _ => rw [h1, h2] at hres; exact False.elim hres
    | ok d2 =>
      rw [h1, h2] at hres
      let ⟨hd_eq, hdne⟩ := hres
      subst hd_eq
      exact writePlaceDestV2_remap hslot hdne

/-! ### Copy-Hazard Check Lockstep (`checkAssignCopyHazardV2`) -/

noncomputable def remapCopyPlaceSpanV2 (k : LocalId) :
    CopyPlaceSpanV2 → CopyPlaceSpanV2
  | .memRange aid off sz => .memRange aid off sz
  | .immPath lid steps => .immPath (remapLocalId k lid) steps

def copySpanNeK (k : LocalId) : CopyPlaceSpanV2 → Prop
  | .memRange _ _ _ => True
  | .immPath lid _ => lid ≠ k

def optCopySpanNeK (k : LocalId) : Option CopyPlaceSpanV2 → Prop
  | none => True
  | some s => copySpanNeK k s

theorem copySpansOverlapV2_remap {k : LocalId} {s1 s2 : CopyPlaceSpanV2}
    (h1 : copySpanNeK k s1) (h2 : copySpanNeK k s2) :
    copySpansOverlapV2 (remapCopyPlaceSpanV2 k s1) (remapCopyPlaceSpanV2 k s2) =
      copySpansOverlapV2 s1 s2 := by
  cases s1 with
  | memRange aid1 off1 sz1 =>
    cases s2 with
    | memRange aid2 off2 sz2 => rfl
    | immPath lid2 steps2 => rfl
  | immPath lid1 steps1 =>
    cases s2 with
    | memRange aid2 off2 sz2 => rfl
    | immPath lid2 steps2 =>
      dsimp [remapCopyPlaceSpanV2, copySpansOverlapV2]
      dsimp [copySpanNeK] at h1 h2
      rw [nat_beq_remap h1 h2]

theorem list_any_copySpansOverlapV2_remap {k : LocalId} {sp : CopyPlaceSpanV2}
    (hsp : copySpanNeK k sp) :
    ∀ (ws : List CopyPlaceSpanV2),
      (∀ w, w ∈ ws → copySpanNeK k w) →
      (ws.map (remapCopyPlaceSpanV2 k)).any (fun w => copySpansOverlapV2 w (remapCopyPlaceSpanV2 k sp)) =
        ws.any (fun w => copySpansOverlapV2 w sp)
  | [], _ => rfl
  | w :: rest, hall => by
    dsimp [List.map, List.any]
    have hw : copySpanNeK k w := hall w (List.Mem.head rest)
    have hrest : ∀ u, u ∈ rest → copySpanNeK k u := fun u hu => hall u (List.Mem.tail w hu)
    rw [copySpansOverlapV2_remap hw hsp, list_any_copySpansOverlapV2_remap hsp rest hrest]

theorem destCopySpanV2_remap {locals : List LocalSlot} {k : LocalId}
    {dest : PlaceDestV2} {dstTy : MirTy} (hdne : placeDestNeK k dest) :
    destCopySpanV2 (removeAt k locals) (remapPlaceDestV2 k dest) dstTy =
      (destCopySpanV2 locals dest dstTy).map (remapCopyPlaceSpanV2 k) ∧
    optCopySpanNeK k (destCopySpanV2 locals dest dstTy) := by
  cases dest with
  | «local» lid =>
    dsimp [destCopySpanV2, remapPlaceDestV2]
    dsimp [placeDestNeK] at hdne
    rw [getElem?_removeAt_remap locals k lid hdne]
    cases MirSemantics.getElem? locals lid with
    | none => exact ⟨rfl, trivial⟩
    | some slot =>
      cases slot with
      | dead => exact ⟨rfl, trivial⟩
      | immediate _ | partialTuple _ => exact ⟨rfl, hdne⟩
      | indirect mplace =>
        cases layoutOfTyV2 dstTy with
        | none => exact ⟨rfl, trivial⟩
        | some lay => exact ⟨rfl, trivial⟩
  | localProj lid baseTy projs =>
    dsimp [destCopySpanV2, remapPlaceDestV2]
    dsimp [placeDestNeK] at hdne
    rw [getElem?_removeAt_remap locals k lid hdne]
    cases MirSemantics.getElem? locals lid with
    | none => exact ⟨rfl, trivial⟩
    | some slot =>
      cases slot with
      | dead => exact ⟨rfl, trivial⟩
      | immediate _ | partialTuple _ =>
        cases normalizeImmProjPathV2 baseTy projs with
        | none => exact ⟨rfl, trivial⟩
        | some steps => exact ⟨rfl, hdne⟩
      | indirect mplace =>
        cases projectMemoryLayoutV2 baseTy projs with
        | error _ => exact ⟨rfl, trivial⟩
        | ok pair =>
          cases layoutOfTyV2 dstTy with
          | none => exact ⟨rfl, trivial⟩
          | some lay => exact ⟨rfl, trivial⟩
  | indirectProj leafTy mplace subOff =>
    dsimp [destCopySpanV2, remapPlaceDestV2]
    cases layoutOfTyV2 leafTy with
    | none => exact ⟨rfl, trivial⟩
    | some _ => exact ⟨rfl, trivial⟩
  | deref _ lay pv =>
    dsimp [destCopySpanV2, remapPlaceDestV2]
    cases pv.allocId with
    | none => exact ⟨rfl, trivial⟩
    | some _ => exact ⟨rfl, trivial⟩
  | derefProjected _ _ leafTy subOff pv =>
    dsimp [destCopySpanV2, remapPlaceDestV2]
    cases pv.allocId with
    | none => exact ⟨rfl, trivial⟩
    | some _ =>
      cases layoutOfTyV2 leafTy with
      | none => exact ⟨rfl, trivial⟩
      | some _ => exact ⟨rfl, trivial⟩
  | derefSlice leafTy aid off =>
    dsimp [destCopySpanV2, remapPlaceDestV2]
    cases layoutOfTyV2 leafTy with
    | none => exact ⟨rfl, trivial⟩
    | some _ => exact ⟨rfl, trivial⟩

theorem destAggregateSubSpanV2_remap {k : LocalId} {base : CopyPlaceSpanV2}
    {aggTy elemTy : MirTy} {isArray : Bool} {idx : Nat} (hb : copySpanNeK k base) :
    destAggregateSubSpanV2 (remapCopyPlaceSpanV2 k base) aggTy elemTy isArray idx =
      (destAggregateSubSpanV2 base aggTy elemTy isArray idx).map (remapCopyPlaceSpanV2 k) ∧
    optCopySpanNeK k (destAggregateSubSpanV2 base aggTy elemTy isArray idx) := by
  cases base with
  | immPath lid steps =>
    dsimp [destAggregateSubSpanV2, remapCopyPlaceSpanV2]
    exact ⟨rfl, hb⟩
  | memRange aid baseOff sz =>
    dsimp [destAggregateSubSpanV2, remapCopyPlaceSpanV2]
    cases isArray with
    | true =>
      cases layoutOfTyV2 elemTy with
      | none => exact ⟨rfl, trivial⟩
      | some _ => exact ⟨rfl, trivial⟩
    | false =>
      cases aggTy with
      | tuple fs =>
        cases fs with
        | cons t1 rest =>
          cases t1 with
          | int w s =>
            cases rest with
            | cons t2 rest2 =>
              cases t2 with
              | bool =>
                cases rest2 with
                | nil =>
                  cases Nat.beq idx 0 with
                  | true => exact ⟨rfl, trivial⟩
                  | false =>
                    cases Nat.beq idx 1 with
                    | true => exact ⟨rfl, trivial⟩
                    | false => exact ⟨rfl, trivial⟩
                | cons _ _ => exact ⟨rfl, trivial⟩
              | _ => exact ⟨rfl, trivial⟩
            | nil => exact ⟨rfl, trivial⟩
          | _ => exact ⟨rfl, trivial⟩
        | nil => exact ⟨rfl, trivial⟩
      | _ => exact ⟨rfl, trivial⟩

theorem destOptionSomeSpanV2_remap {k : LocalId} {base : CopyPlaceSpanV2}
    {elemTy : MirTy} (hb : copySpanNeK k base) :
    destOptionSomeSpanV2 (remapCopyPlaceSpanV2 k base) elemTy =
      (destOptionSomeSpanV2 base elemTy).map (remapCopyPlaceSpanV2 k) ∧
    optCopySpanNeK k (destOptionSomeSpanV2 base elemTy) := by
  cases base with
  | immPath lid steps => exact ⟨rfl, hb⟩
  | memRange aid baseOff sz =>
    dsimp [destOptionSomeSpanV2, remapCopyPlaceSpanV2]
    cases optionSomeOffsetV2 elemTy with
    | none => exact ⟨rfl, trivial⟩
    | some _ =>
      cases layoutOfTyV2 elemTy with
      | none => exact ⟨rfl, trivial⟩
      | some _ => exact ⟨rfl, trivial⟩

theorem srcPlaceCopySpanV2_remap {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {place : Place}
    (hnm : placeMentionsLocalV2 k place = false) :
    srcPlaceCopySpanV2 (removeAt k bodyLocals) (removeAt k locals) mem (remapPlace k place) =
      (srcPlaceCopySpanV2 bodyLocals locals mem place).map (remapCopyPlaceSpanV2 k) ∧
    optCopySpanNeK k (srcPlaceCopySpanV2 bodyLocals locals mem place) := by
  dsimp [placeMentionsLocalV2] at hnm
  cases hl : Nat.beq place.localId k with
  | true => rw [hl] at hnm; cases hnm
  | false =>
    rw [hl] at hnm
    have hne : place.localId ≠ k := (nat_beq_false_iff _ _).mp hl
    dsimp [srcPlaceCopySpanV2, remapPlace]
    rw [getElem?_removeAt_remap bodyLocals k place.localId hne,
        getElem?_removeAt_remap locals k place.localId hne]
    cases MirSemantics.getElem? bodyLocals place.localId with
    | none => exact ⟨rfl, trivial⟩
    | some baseTy =>
      cases MirSemantics.getElem? locals place.localId with
      | none => exact ⟨rfl, trivial⟩
      | some slot =>
        cases hpr : place.projection with
        | nil =>
          dsimp [List.map]
          cases slot with
          | dead => exact ⟨rfl, trivial⟩
          | immediate _ | partialTuple _ => exact ⟨rfl, hne⟩
          | indirect mplace =>
            cases layoutOfTyV2 baseTy with
            | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
            | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
        | cons e rest =>
          have hres_pr := resolveIndexProjsV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem)
            place.projection hnm
          rw [hpr] at hres_pr
          rw [hpr] at hnm
          cases e with
          | deref =>
            dsimp [List.any, projElemMentionsLocalV2] at hnm
            dsimp [List.map, remapProjElem]
            cases baseTy with
            | ref _ pt | rawPtr _ pt =>
              dsimp
              cases slot with
              | dead | partialTuple _ => exact ⟨rfl, trivial⟩
              | immediate ov =>
                dsimp
                cases ov with
                | none => exact ⟨rfl, trivial⟩
                | some v =>
                  cases v with
                  | ptr pv =>
                    dsimp
                    cases pv.allocId with
                    | none => exact ⟨rfl, trivial⟩
                    | some aid =>
                      dsimp
                      have hemp : (rest.map (remapProjElem k)).isEmpty = rest.isEmpty := by
                        cases rest <;> rfl
                      rw [hemp]
                      cases rest.isEmpty with
                      | true =>
                        dsimp
                        cases layoutOfTyV2 pt with
                        | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                        | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                      | false =>
                        dsimp
                        rw [resolveIndexProjsV2_remap rest hnm]
                        cases resolveIndexProjsV2 bodyLocals locals mem rest with
                        | error _ => exact ⟨rfl, trivial⟩
                        | ok rest' =>
                          dsimp
                          cases projectMemoryLayoutV2 pt rest' with
                          | ok pair =>
                            dsimp
                            cases layoutOfTyV2 pair.1 with
                            | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                            | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                          | error _ =>
                            dsimp
                            cases projectMemoryPlaceV2 mem aid pv.offsetBytes.toNat pt [] rest' with
                            | error _ => exact ⟨rfl, trivial⟩
                            | ok pair =>
                              dsimp
                              cases layoutOfTyV2 pair.1 with
                              | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                              | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                  | slicePtr p len =>
                    cases pt with
                    | slice elem =>
                      dsimp
                      rw [resolveIndexProjsV2_remap rest hnm]
                      cases resolveIndexProjsV2 bodyLocals locals mem rest with
                      | error _ => exact ⟨rfl, trivial⟩
                      | ok rest' =>
                        dsimp
                        cases sliceElemAddrV2 mem elem p len.toNat rest' with
                        | error _ => exact ⟨rfl, trivial⟩
                        | ok res =>
                          dsimp
                          cases layoutOfTyV2 res.1 with
                          | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                          | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                    | _ => exact ⟨rfl, trivial⟩
                  | _ => exact ⟨rfl, trivial⟩
              | indirect mplace =>
                dsimp
                cases loadIndirectV2 mem _ mplace with
                | error _ => exact ⟨rfl, trivial⟩
                | ok ov =>
                  cases ov with
                  | none => exact ⟨rfl, trivial⟩
                  | some v =>
                    cases v with
                    | ptr pv =>
                      dsimp
                      cases pv.allocId with
                      | none => exact ⟨rfl, trivial⟩
                      | some aid =>
                        dsimp
                        have hemp : (rest.map (remapProjElem k)).isEmpty = rest.isEmpty := by
                          cases rest <;> rfl
                        rw [hemp]
                        cases rest.isEmpty with
                        | true =>
                          dsimp
                          cases layoutOfTyV2 pt with
                          | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                          | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                        | false =>
                          dsimp
                          rw [resolveIndexProjsV2_remap rest hnm]
                          cases resolveIndexProjsV2 bodyLocals locals mem rest with
                          | error _ => exact ⟨rfl, trivial⟩
                          | ok rest' =>
                            dsimp
                            cases projectMemoryLayoutV2 pt rest' with
                            | ok pair =>
                              dsimp
                              cases layoutOfTyV2 pair.1 with
                              | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                              | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                            | error _ =>
                              dsimp
                              cases projectMemoryPlaceV2 mem aid pv.offsetBytes.toNat pt [] rest' with
                              | error _ => exact ⟨rfl, trivial⟩
                              | ok pair =>
                                dsimp
                                cases layoutOfTyV2 pair.1 with
                                | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                                | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                    | slicePtr p len =>
                      cases pt with
                      | slice elem =>
                        dsimp
                        rw [resolveIndexProjsV2_remap rest hnm]
                        cases resolveIndexProjsV2 bodyLocals locals mem rest with
                        | error _ => exact ⟨rfl, trivial⟩
                        | ok rest' =>
                          dsimp
                          cases sliceElemAddrV2 mem elem p len.toNat rest' with
                          | error _ => exact ⟨rfl, trivial⟩
                          | ok res =>
                            dsimp
                            cases layoutOfTyV2 res.1 with
                            | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                            | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                      | _ => exact ⟨rfl, trivial⟩
                    | _ => exact ⟨rfl, trivial⟩
            | _ => exact ⟨rfl, trivial⟩
          | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
            dsimp [List.map, remapProjElem] at hres_pr; dsimp [List.map, remapProjElem]
            rw [hres_pr]
            cases resolveIndexProjsV2 bodyLocals locals mem _ with
            | error _ => exact ⟨rfl, trivial⟩
            | ok projs' =>
              dsimp
              cases slot with
              | dead => exact ⟨rfl, trivial⟩
              | immediate _ | partialTuple _ =>
                dsimp
                cases normalizeImmProjPathV2 baseTy projs' with
                | none => exact ⟨rfl, trivial⟩
                | some _ => exact ⟨rfl, hne⟩
              | indirect mplace =>
                dsimp
                cases projsHaveDowncastV2 projs' with
                | true =>
                  dsimp
                  cases projectMemoryPlaceV2 mem mplace.allocId mplace.offset baseTy [] projs' with
                  | error _ => exact ⟨rfl, trivial⟩
                  | ok pair =>
                    dsimp
                    cases layoutOfTyV2 pair.1 with
                    | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                    | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                | false =>
                  dsimp
                  cases projectMemoryLayoutV2 baseTy projs' with
                  | error _ => exact ⟨rfl, trivial⟩
                  | ok pair =>
                    dsimp
                    cases layoutOfTyV2 pair.1 with
                    | none => dsimp [Option.map]; exact ⟨rfl, trivial⟩
                    | some _ => dsimp [Option.map]; exact ⟨rfl, trivial⟩

theorem operandCopySpanV2_remap {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {op : Operand}
    (hnm : operandMentionsLocalV2 k op = false) :
    operandCopySpanV2 (removeAt k bodyLocals) (removeAt k locals) mem (remapOperand k op) =
      (operandCopySpanV2 bodyLocals locals mem op).map (remapCopyPlaceSpanV2 k) ∧
    optCopySpanNeK k (operandCopySpanV2 bodyLocals locals mem op) := by
  cases op with
  | copy p | move p => exact srcPlaceCopySpanV2_remap hnm
  | constant _ => exact ⟨rfl, trivial⟩

theorem operandDerefBaseSpanV2_remap {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {op : Operand}
    (hnm : operandMentionsLocalV2 k op = false) :
    operandDerefBaseSpanV2 (removeAt k bodyLocals) (removeAt k locals) mem (remapOperand k op) =
      (operandDerefBaseSpanV2 bodyLocals locals mem op).map (fun o => o.map (remapCopyPlaceSpanV2 k)) ∧
    (match operandDerefBaseSpanV2 bodyLocals locals mem op with
     | some (some sp) => copySpanNeK k sp
     | _ => True) := by
  cases op with
  | constant _ => exact ⟨rfl, trivial⟩
  | copy p | move p =>
    dsimp [operandDerefBaseSpanV2, remapOperand, remapPlace]
    have hderef :
        (p.projection.map (remapProjElem k)).any (fun e => match e with | .deref => true | _ => false) =
        p.projection.any (fun e => match e with | .deref => true | _ => false) := by
      apply list_any_map_eq
      intro e _
      cases e <;> rfl
    change (if (p.projection.map (remapProjElem k)).any (fun e => match e with | .deref => true | _ => false) then
        some (srcPlaceCopySpanV2 (removeAt k bodyLocals) (removeAt k locals) mem
          { localId := remapLocalId k p.localId, projection := [] })
      else none) =
      (if p.projection.any (fun e => match e with | .deref => true | _ => false) then
        some (srcPlaceCopySpanV2 bodyLocals locals mem
          { localId := p.localId, projection := [] })
      else none).map (fun o => o.map (remapCopyPlaceSpanV2 k)) ∧ _
    rw [hderef]
    cases p.projection.any (fun e => match e with | .deref => true | _ => false) with
    | false => dsimp; exact ⟨rfl, trivial⟩
    | true =>
      dsimp
      have hne : p.localId ≠ k := place_localId_ne hnm
      have hnm0 : placeMentionsLocalV2 k { localId := p.localId, projection := [] } = false := by
        dsimp [placeMentionsLocalV2]
        rw [(nat_beq_false_iff p.localId k).mpr hne]; rfl
      have hs := srcPlaceCopySpanV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem) hnm0
      dsimp [remapPlace, List.map] at hs
      rw [hs.1]
      refine ⟨rfl, ?_⟩
      cases hsp : srcPlaceCopySpanV2 bodyLocals locals mem { localId := p.localId, projection := [] } with
      | none => exact True.intro
      | some sp =>
        have h2 := hs.2
        rw [hsp] at h2
        exact h2

theorem operandIndexClobberedByV2_remap {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {ws : List CopyPlaceSpanV2} {op : Operand}
    (hws : ∀ w, w ∈ ws → copySpanNeK k w)
    (hnm : operandMentionsLocalV2 k op = false) :
    operandIndexClobberedByV2 (removeAt k bodyLocals) (removeAt k locals) mem
        (ws.map (remapCopyPlaceSpanV2 k)) (remapOperand k op) =
      operandIndexClobberedByV2 bodyLocals locals mem ws op := by
  cases op with
  | constant _ => rfl
  | copy p | move p =>
    dsimp [operandIndexClobberedByV2, remapOperand, remapPlace]
    dsimp [operandMentionsLocalV2, placeMentionsLocalV2] at hnm
    cases hl : Nat.beq p.localId k with
    | true => rw [hl] at hnm; cases hnm
    | false =>
      rw [hl] at hnm
      apply list_any_map_eq_getElem?
      intro i e hget
      cases e with
      | index idxLid =>
        dsimp [remapProjElem]
        have hidx_ne : idxLid ≠ k := by
          have hall : ∀ (ps : List ProjectionElem) (j : Nat) (x : ProjectionElem),
              ps.any (projElemMentionsLocalV2 k) = false →
              MirSemantics.getElem? ps j = some x → projElemMentionsLocalV2 k x = false := by
            intro ps
            induction ps with
            | nil => intro j _ _ hg; cases j <;> cases hg
            | cons a r ih =>
              intro j x ha hg
              dsimp [List.any] at ha
              cases hpa : projElemMentionsLocalV2 k a with
              | true => rw [hpa] at ha; cases ha
              | false =>
                rw [hpa] at ha
                cases j with
                | zero =>
                  dsimp [MirSemantics.getElem?] at hg
                  injection hg with hax; subst hax; exact hpa
                | succ j' => exact ih j' x ha hg
          have h0 := hall p.projection i (.index idxLid) hnm hget
          exact (nat_beq_false_iff idxLid k).mp h0
        have hnm0 : placeMentionsLocalV2 k { localId := idxLid, projection := [] } = false := by
          dsimp [placeMentionsLocalV2]
          rw [(nat_beq_false_iff idxLid k).mpr hidx_ne]; rfl
        have hs := srcPlaceCopySpanV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem) hnm0
        dsimp [remapPlace, List.map] at hs
        rw [hs.1]
        cases hsp : srcPlaceCopySpanV2 bodyLocals locals mem { localId := idxLid, projection := [] } with
        | none =>
          dsimp [Option.map]
          cases ws <;> rfl
        | some sp =>
          dsimp [Option.map]
          have hsp_ne : copySpanNeK k sp := by have h2 := hs.2; rw [hsp] at h2; exact h2
          exact list_any_copySpansOverlapV2_remap hsp_ne ws hws
      | deref | field _ _ | constantIndex _ _ _ | downcast _ | unsupported => rfl

private theorem ite_bool_congr {α : Type} {b1 b2 : Bool} {x y : α} (h : b1 = b2) :
    (if b1 then x else y) = (if b2 then x else y) := by
  subst h; rfl

private theorem ite_bool_eq {α : Type} {b : Bool} {x1 x2 y1 y2 : α}
    (hx : b = true → x1 = x2) (hy : b = false → y1 = y2) :
    (if b then x1 else y1) = (if b then x2 else y2) := by
  cases b with
  | true => exact hx rfl
  | false => exact hy rfl

theorem checkAggregateCopyHazardLoopV2_remap {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {baseSpan : CopyPlaceSpanV2}
    {aggTy : MirTy} {isArray : Bool} (hbase : copySpanNeK k baseSpan) :
    ∀ (fieldTys : List MirTy) (ops : List Operand) (idx : Nat) (ws : List CopyPlaceSpanV2),
      (∀ w, w ∈ ws → copySpanNeK k w) →
      operandListMentionsLocalV2 k ops = false →
      checkAggregateCopyHazardLoopV2 (removeAt k bodyLocals) (removeAt k locals) mem
          (remapCopyPlaceSpanV2 k baseSpan) aggTy isArray idx
          (ws.map (remapCopyPlaceSpanV2 k)) fieldTys (ops.map (remapOperand k)) =
        checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan aggTy isArray idx
          ws fieldTys ops
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _ => rfl
  | fieldTy :: restTys, op :: restOps, idx, ws, hws, hnm => by
    dsimp [operandListMentionsLocalV2] at hnm
    cases ho_nm : operandMentionsLocalV2 k op with
    | true => rw [ho_nm] at hnm; cases hnm
    | false =>
      rw [ho_nm] at hnm
      dsimp [List.map, checkAggregateCopyHazardLoopV2]
      have hops := operandCopySpanV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem) ho_nm
      have hdb := operandDerefBaseSpanV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem) ho_nm
      have hic := operandIndexClobberedByV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem) hws ho_nm
      have hws_emp : (ws.map (remapCopyPlaceSpanV2 k)).isEmpty = ws.isEmpty := by
        cases ws <;> rfl
      rw [hops.1, hdb.1, hic]
      have htail :
          ∀ (opSpanOpt : Option CopyPlaceSpanV2),
            optCopySpanNeK k opSpanOpt →
            (match destAggregateSubSpanV2 (remapCopyPlaceSpanV2 k baseSpan) aggTy fieldTy isArray idx with
             | none =>
               if (match opSpanOpt.map (remapCopyPlaceSpanV2 k) with
                   | none => false
                   | some opSpan => copySpansOverlapV2 (remapCopyPlaceSpanV2 k baseSpan) opSpan) then
                 Except.error FaultKind.unsupported
               else
                 checkAggregateCopyHazardLoopV2 (removeAt k bodyLocals) (removeAt k locals) mem
                   (remapCopyPlaceSpanV2 k baseSpan) aggTy isArray (idx + 1)
                   (remapCopyPlaceSpanV2 k baseSpan :: ws.map (remapCopyPlaceSpanV2 k)) restTys (restOps.map (remapOperand k))
             | some subSpan =>
               if (match opSpanOpt.map (remapCopyPlaceSpanV2 k) with
                   | none => false
                   | some opSpan => copySpansOverlapV2 subSpan opSpan) &&
                   isMemoryCopyReprTyV2 fieldTy then
                 .error .undefined
               else
                 checkAggregateCopyHazardLoopV2 (removeAt k bodyLocals) (removeAt k locals) mem
                   (remapCopyPlaceSpanV2 k baseSpan) aggTy isArray (idx + 1)
                   (subSpan :: ws.map (remapCopyPlaceSpanV2 k)) restTys (restOps.map (remapOperand k))) =
            (match destAggregateSubSpanV2 baseSpan aggTy fieldTy isArray idx with
             | none =>
               if (match opSpanOpt with
                   | none => false
                   | some opSpan => copySpansOverlapV2 baseSpan opSpan) then
                 .error .unsupported
               else
                 checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan aggTy isArray (idx + 1)
                   (baseSpan :: ws) restTys restOps
             | some subSpan =>
               if (match opSpanOpt with
                   | none => false
                   | some opSpan => copySpansOverlapV2 subSpan opSpan) &&
                   isMemoryCopyReprTyV2 fieldTy then
                 .error .undefined
               else
                 checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan aggTy isArray (idx + 1)
                   (subSpan :: ws) restTys restOps) := by
        intro opSpanOpt hop_ne
        have hsub := destAggregateSubSpanV2_remap (aggTy := aggTy) (elemTy := fieldTy)
          (isArray := isArray) (idx := idx) hbase
        rw [hsub.1]
        cases hss : destAggregateSubSpanV2 baseSpan aggTy fieldTy isArray idx with
        | none =>
          dsimp [Option.map]
          have hws' : ∀ w, w ∈ baseSpan :: ws → copySpanNeK k w := by
            intro w hw; cases hw with | head => exact hbase | tail _ hm => exact hws w hm
          cases opSpanOpt with
          | none =>
            dsimp [Option.map]
            exact checkAggregateCopyHazardLoopV2_remap hbase restTys restOps (idx + 1) (baseSpan :: ws) hws' hnm
          | some sp =>
            dsimp [Option.map]
            rw [ite_bool_congr (copySpansOverlapV2_remap hbase hop_ne)]
            exact ite_bool_eq (fun _ => rfl) (fun _ =>
              checkAggregateCopyHazardLoopV2_remap hbase restTys restOps (idx + 1) (baseSpan :: ws) hws' hnm)
        | some subSpan =>
          dsimp [Option.map]
          have hsub_ne : copySpanNeK k subSpan := by have h2 := hsub.2; rw [hss] at h2; exact h2
          have hws' : ∀ w, w ∈ subSpan :: ws → copySpanNeK k w := by
            intro w hw; cases hw with | head => exact hsub_ne | tail _ hm => exact hws w hm
          cases opSpanOpt with
          | none =>
            dsimp [Option.map]
            exact checkAggregateCopyHazardLoopV2_remap hbase restTys restOps (idx + 1) (subSpan :: ws) hws' hnm
          | some sp =>
            dsimp [Option.map]
            rw [ite_bool_congr (congrArg (fun b => b && isMemoryCopyReprTyV2 fieldTy) (copySpansOverlapV2_remap hsub_ne hop_ne))]
            exact ite_bool_eq (fun _ => rfl) (fun _ =>
              checkAggregateCopyHazardLoopV2_remap hbase restTys restOps (idx + 1) (subSpan :: ws) hws' hnm)
      cases hsp : operandCopySpanV2 bodyLocals locals mem op with
      | none =>
        dsimp [Option.map]
        cases op with
        | constant _ =>
          dsimp [remapOperand]
          cases hdbv : operandDerefBaseSpanV2 bodyLocals locals mem (.constant _) with
          | none =>
            dsimp [Option.map]
            cases operandIndexClobberedByV2 bodyLocals locals mem ws (.constant _) with
            | true => rfl
            | false => exact htail none trivial
          | some inner =>
            cases inner with
            | none =>
              dsimp [Option.map]; rw [hws_emp]
              cases (!ws.isEmpty) with
              | true => rfl
              | false =>
                dsimp
                cases operandIndexClobberedByV2 bodyLocals locals mem ws (.constant _) with
                | true => rfl
                | false => exact htail none trivial
            | some ptrSp =>
              dsimp [Option.map]
              have hp_ne : copySpanNeK k ptrSp := by have h2 := hdb.2; rw [hdbv] at h2; exact h2
              rw [ite_bool_congr (list_any_copySpansOverlapV2_remap hp_ne ws hws)]
              apply ite_bool_eq (fun _ => rfl)
              intro _
              cases operandIndexClobberedByV2 bodyLocals locals mem ws (.constant _) with
              | true => rfl
              | false => exact htail none trivial
        | copy _ | move _ =>
          dsimp [remapOperand]
          rw [hws_emp]
          cases (!ws.isEmpty || isMemoryCopyReprTyV2 fieldTy) with
          | true => rfl
          | false =>
            dsimp
            cases hdbv : operandDerefBaseSpanV2 bodyLocals locals mem _ with
            | none =>
              dsimp [Option.map]
              cases operandIndexClobberedByV2 bodyLocals locals mem ws _ with
              | true => rfl
              | false => exact htail none trivial
            | some inner =>
              cases inner with
              | none =>
                dsimp [Option.map]
                cases (!ws.isEmpty) with
                | true => rfl
                | false =>
                  dsimp
                  cases operandIndexClobberedByV2 bodyLocals locals mem ws _ with
                  | true => rfl
                  | false => exact htail none trivial
              | some ptrSp =>
                dsimp [Option.map]
                have hp_ne : copySpanNeK k ptrSp := by have h2 := hdb.2; rw [hdbv] at h2; exact h2
                rw [ite_bool_congr (list_any_copySpansOverlapV2_remap hp_ne ws hws)]
                apply ite_bool_eq (fun _ => rfl)
                intro _
                cases operandIndexClobberedByV2 bodyLocals locals mem ws _ with
                | true => rfl
                | false => exact htail none trivial
      | some sp =>
        dsimp [Option.map]
        have hsp_ne : copySpanNeK k sp := by have h2 := hops.2; rw [hsp] at h2; exact h2
        rw [ite_bool_congr (list_any_copySpansOverlapV2_remap hsp_ne ws hws)]
        apply ite_bool_eq (fun _ => rfl)
        intro _
        cases op <;> (
          dsimp [remapOperand]
          cases hdbv : operandDerefBaseSpanV2 bodyLocals locals mem _ with
          | none =>
            dsimp [Option.map]
            cases operandIndexClobberedByV2 bodyLocals locals mem ws _ with
            | true => rfl
            | false => exact htail (some sp) hsp_ne
          | some inner =>
            cases inner with
            | none =>
              dsimp [Option.map]; rw [hws_emp]
              cases (!ws.isEmpty) with
              | true => rfl
              | false =>
                dsimp
                cases operandIndexClobberedByV2 bodyLocals locals mem ws _ with
                | true => rfl
                | false => exact htail (some sp) hsp_ne
            | some ptrSp =>
              dsimp [Option.map]
              have hp_ne : copySpanNeK k ptrSp := by have h2 := hdb.2; rw [hdbv] at h2; exact h2
              rw [ite_bool_congr (list_any_copySpansOverlapV2_remap hp_ne ws hws)]
              apply ite_bool_eq (fun _ => rfl)
              intro _
              cases operandIndexClobberedByV2 bodyLocals locals mem ws _ with
              | true => rfl
              | false => exact htail (some sp) hsp_ne)

theorem checkAssignCopyHazardV2_remap {bodyLocals : List MirTy} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {dest : PlaceDestV2} {dstTy : MirTy} {rv : Rvalue}
    (hdne : placeDestNeK k dest) (hnm : rvalueMentionsLocalV2 k rv = false) :
    checkAssignCopyHazardV2 (removeAt k bodyLocals) (removeAt k locals) mem
        (remapPlaceDestV2 k dest) dstTy (remapRvalue k rv) =
      checkAssignCopyHazardV2 bodyLocals locals mem dest dstTy rv := by
  have hdsp := destCopySpanV2_remap (locals := locals) (dstTy := dstTy) hdne
  cases rv with
  | use op | useRetag op =>
    cases op with
    | constant _ => rfl
    | copy src | move src =>
      dsimp [checkAssignCopyHazardV2, remapRvalue, remapOperand]
      cases (!isMemoryCopyReprTyV2 dstTy) with
      | true => rfl
      | false =>
        have hssp := srcPlaceCopySpanV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem) hnm
        rw [hdsp.1, hssp.1]
        cases h1 : destCopySpanV2 locals dest dstTy with
        | none => rfl
        | some dSpan =>
          cases h2 : srcPlaceCopySpanV2 bodyLocals locals mem src with
          | none => rfl
          | some sSpan =>
            dsimp [Option.map]
            have hd_ne : copySpanNeK k dSpan := by have h := hdsp.2; rw [h1] at h; exact h
            have hs_ne : copySpanNeK k sSpan := by have h := hssp.2; rw [h2] at h; exact h
            rw [copySpansOverlapV2_remap hd_ne hs_ne]
  | aggregateTuple fields =>
    dsimp [checkAssignCopyHazardV2, remapRvalue]
    cases copyReprOfTyV2 dstTy with
    | zst _ => rfl
    | scalar _ | scalarPair _ | memoryCopy =>
      rw [hdsp.1]
      cases dstTy with
      | tuple fieldTys =>
        cases h1 : destCopySpanV2 locals dest (.tuple fieldTys) with
        | none => rfl
        | some baseSpan =>
          dsimp [Option.map]
          have hb_ne : copySpanNeK k baseSpan := by have h := hdsp.2; rw [h1] at h; exact h
          exact checkAggregateCopyHazardLoopV2_remap hb_ne fieldTys fields 0 [] (fun _ h => by cases h) hnm
      | _ => rfl
  | aggregateStruct sTy fields =>
    dsimp [checkAssignCopyHazardV2, remapRvalue]
    cases copyReprOfTyV2 dstTy with
    | zst _ => rfl
    | scalar _ | scalarPair _ | memoryCopy =>
      rw [hdsp.1]
      cases dstTy with
      | struct_ sLay fieldTys =>
        cases h1 : destCopySpanV2 locals dest (.struct_ sLay fieldTys) with
        | none => rfl
        | some baseSpan =>
          dsimp [Option.map]
          have hb_ne : copySpanNeK k baseSpan := by have h := hdsp.2; rw [h1] at h; exact h
          exact checkAggregateCopyHazardLoopV2_remap hb_ne fieldTys fields 0 [] (fun _ h => by cases h) hnm
      | recAdt id defn =>
        cases h1 : destCopySpanV2 locals dest (.recAdt id defn) with
        | none => rfl
        | some baseSpan =>
          dsimp [Option.map]
          cases unfoldRecV2 id defn with
          | struct_ _ fieldTys =>
            have hb_ne : copySpanNeK k baseSpan := by have h := hdsp.2; rw [h1] at h; exact h
            exact checkAggregateCopyHazardLoopV2_remap hb_ne fieldTys fields 0 [] (fun _ h => by cases h) hnm
          | _ => rfl
      | _ => rfl
  | aggregateAdtEnum enumTy vi fields =>
    dsimp [checkAssignCopyHazardV2, remapRvalue]
    have hemp : (fields.map (remapOperand k)).isEmpty = fields.isEmpty := by cases fields <;> rfl
    rw [hemp]
    cases fields.isEmpty with
    | true => rfl
    | false =>
      dsimp
      cases copyReprOfTyV2 dstTy with
      | zst _ => rfl
      | scalar _ | scalarPair _ | memoryCopy =>
        rw [hdsp.1]
        cases adtVariantsV2 dstTy with
        | none => rfl
        | some vs =>
          dsimp
          cases h1 : destCopySpanV2 locals dest dstTy with
          | none => rfl
          | some baseSpan =>
            dsimp [Option.map]
            cases MirSemantics.getElem? vs vi with
            | none => rfl
            | some vt =>
              cases vt with
              | struct_ _ fieldTys =>
                have hb_ne : copySpanNeK k baseSpan := by have h := hdsp.2; rw [h1] at h; exact h
                have hany :
                    (fields.map (remapOperand k)).any (fun op =>
                      match operandCopySpanV2 (removeAt k bodyLocals) (removeAt k locals) mem op with
                      | some opSpan => copySpansOverlapV2 (remapCopyPlaceSpanV2 k baseSpan) opSpan
                      | none => false) =
                    fields.any (fun op =>
                      match operandCopySpanV2 bodyLocals locals mem op with
                      | some opSpan => copySpansOverlapV2 baseSpan opSpan
                      | none => false) := by
                  have hwalk : ∀ (ops : List Operand),
                      operandListMentionsLocalV2 k ops = false →
                      (ops.map (remapOperand k)).any (fun op =>
                        match operandCopySpanV2 (removeAt k bodyLocals) (removeAt k locals) mem op with
                        | some opSpan => copySpansOverlapV2 (remapCopyPlaceSpanV2 k baseSpan) opSpan
                        | none => false) =
                      ops.any (fun op =>
                        match operandCopySpanV2 bodyLocals locals mem op with
                        | some opSpan => copySpansOverlapV2 baseSpan opSpan
                        | none => false) := by
                    intro ops
                    induction ops with
                    | nil => intro _; rfl
                    | cons o rs ih =>
                      intro hmn
                      dsimp [operandListMentionsLocalV2] at hmn
                      cases ho : operandMentionsLocalV2 k o with
                      | true => rw [ho] at hmn; cases hmn
                      | false =>
                        rw [ho] at hmn
                        dsimp [List.map, List.any]
                        have hsp := operandCopySpanV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem) ho
                        rw [hsp.1]
                        have hhead :
                            (match (operandCopySpanV2 bodyLocals locals mem o).map (remapCopyPlaceSpanV2 k) with
                             | some opSpan => copySpansOverlapV2 (remapCopyPlaceSpanV2 k baseSpan) opSpan
                             | none => false) =
                            (match operandCopySpanV2 bodyLocals locals mem o with
                             | some opSpan => copySpansOverlapV2 baseSpan opSpan
                             | none => false) := by
                          cases hcur : operandCopySpanV2 bodyLocals locals mem o with
                          | none => rfl
                          | some sp =>
                            have hsp_ne : copySpanNeK k sp := by have h2 := hsp.2; rw [hcur] at h2; exact h2
                            exact copySpansOverlapV2_remap hb_ne hsp_ne
                        rw [hhead, ih hmn]
                  exact hwalk fields hnm
                change (if (fields.map (remapOperand k)).any (fun op =>
                              match operandCopySpanV2 (removeAt k bodyLocals) (removeAt k locals) mem op with
                              | some opSpan => copySpansOverlapV2 (remapCopyPlaceSpanV2 k baseSpan) opSpan
                              | none => false) then
                          Except.error FaultKind.unsupported
                        else
                          checkAggregateCopyHazardLoopV2 (removeAt k bodyLocals) (removeAt k locals) mem
                            (remapCopyPlaceSpanV2 k baseSpan) dstTy false 0 [] fieldTys (fields.map (remapOperand k))) =
                       (if fields.any (fun op =>
                              match operandCopySpanV2 bodyLocals locals mem op with
                              | some opSpan => copySpansOverlapV2 baseSpan opSpan
                              | none => false) then
                          .error .unsupported
                        else
                          checkAggregateCopyHazardLoopV2 bodyLocals locals mem baseSpan dstTy false 0 [] fieldTys fields)
                rw [hany]
                cases fields.any (fun op =>
                      match operandCopySpanV2 bodyLocals locals mem op with
                      | some opSpan => copySpansOverlapV2 baseSpan opSpan
                      | none => false) with
                | true => rfl
                | false =>
                  exact checkAggregateCopyHazardLoopV2_remap hb_ne fieldTys fields 0 [] (fun _ h => by cases h) hnm
              | _ => rfl
  | aggregateArray elemTy elems =>
    dsimp [checkAssignCopyHazardV2, remapRvalue]
    cases copyReprOfTyV2 dstTy with
    | zst _ => rfl
    | scalar _ | scalarPair _ | memoryCopy =>
      rw [hdsp.1, list_length_map]
      cases h1 : destCopySpanV2 locals dest dstTy with
      | none => rfl
      | some baseSpan =>
        dsimp [Option.map]
        have hb_ne : copySpanNeK k baseSpan := by have h := hdsp.2; rw [h1] at h; exact h
        exact checkAggregateCopyHazardLoopV2_remap hb_ne (List.replicate elems.length elemTy) elems 0 []
          (fun _ h => by cases h) hnm
  | repeat_ op elemTy count =>
    dsimp [checkAssignCopyHazardV2, remapRvalue]
    cases (Nat.beq count 0 || !isMemoryCopyReprTyV2 elemTy) with
    | true => rfl
    | false =>
      cases op with
      | constant _ => rfl
      | copy src | move src =>
        dsimp [remapOperand]
        have hssp := srcPlaceCopySpanV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem) hnm
        rw [hdsp.1, hssp.1]
        cases h1 : destCopySpanV2 locals dest dstTy with
        | none => rfl
        | some baseSpan =>
          cases h2 : srcPlaceCopySpanV2 bodyLocals locals mem src with
          | none => rfl
          | some opSpan =>
            dsimp [Option.map]
            have hb_ne : copySpanNeK k baseSpan := by have h := hdsp.2; rw [h1] at h; exact h
            have ho_ne : copySpanNeK k opSpan := by have h := hssp.2; rw [h2] at h; exact h
            have hsub := destAggregateSubSpanV2_remap (aggTy := dstTy) (elemTy := elemTy)
              (isArray := true) (idx := 0) hb_ne
            rw [hsub.1]
            cases h3 : destAggregateSubSpanV2 baseSpan dstTy elemTy true 0 with
            | none =>
              dsimp [Option.map]
              rw [copySpansOverlapV2_remap hb_ne ho_ne]
            | some firstSpan =>
              dsimp [Option.map]
              have hf_ne : copySpanNeK k firstSpan := by have h := hsub.2; rw [h3] at h; exact h
              rw [copySpansOverlapV2_remap hf_ne ho_ne]
  | aggregateRange elemTy startOp endOp =>
    dsimp [rvalueMentionsLocalV2] at hnm
    cases hs_nm : operandMentionsLocalV2 k startOp with
    | true => rw [hs_nm] at hnm; cases hnm
    | false =>
      rw [hs_nm] at hnm
      dsimp [checkAssignCopyHazardV2, remapRvalue]
      cases copyReprOfTyV2 dstTy with
      | zst _ => rfl
      | scalar _ | scalarPair _ | memoryCopy =>
        rw [hdsp.1]
        cases h1 : destCopySpanV2 locals dest dstTy with
        | none => rfl
        | some baseSpan =>
          dsimp [Option.map]
          have hb_ne : copySpanNeK k baseSpan := by have h := hdsp.2; rw [h1] at h; exact h
          have hops_nm : operandListMentionsLocalV2 k [startOp, endOp] = false := by
            dsimp [operandListMentionsLocalV2]
            rw [hs_nm]
            cases he : operandMentionsLocalV2 k endOp with
            | false => rfl
            | true => rw [he] at hnm; cases hnm
          exact checkAggregateCopyHazardLoopV2_remap hb_ne [elemTy, elemTy] [startOp, endOp] 0 []
            (fun _ h => by cases h) hops_nm
  | aggregateOption vi elemTy payload =>
    cases payload with
    | none => rfl
    | some op =>
      cases op with
      | constant _ => rfl
      | copy src | move src =>
        dsimp [checkAssignCopyHazardV2, remapRvalue, remapOptOperand, remapOperand]
        cases (!isMemoryCopyReprTyV2 elemTy) with
        | true => rfl
        | false =>
          have hssp := srcPlaceCopySpanV2_remap (bodyLocals := bodyLocals) (locals := locals) (mem := mem) hnm
          rw [hdsp.1, hssp.1]
          cases h1 : destCopySpanV2 locals dest dstTy with
          | none => rfl
          | some baseSpan =>
            cases h2 : srcPlaceCopySpanV2 bodyLocals locals mem src with
            | none => rfl
            | some opSpan =>
              dsimp [Option.map]
              have hb_ne : copySpanNeK k baseSpan := by have h := hdsp.2; rw [h1] at h; exact h
              have ho_ne : copySpanNeK k opSpan := by have h := hssp.2; rw [h2] at h; exact h
              have hsub := destOptionSomeSpanV2_remap (elemTy := elemTy) hb_ne
              rw [hsub.1]
              cases h3 : destOptionSomeSpanV2 baseSpan elemTy with
              | none =>
                dsimp [Option.map]
                rw [copySpansOverlapV2_remap hb_ne ho_ne]
              | some someSpan =>
                dsimp [Option.map]
                have hf_ne : copySpanNeK k someSpan := by have h := hsub.2; rw [h3] at h; exact h
                rw [copySpansOverlapV2_remap hf_ne ho_ne]
  | binaryOp _ _ _ | unaryOp _ _ | cast _ _ _ | discriminant _
  | ref _ _ | addressOf _ _ | fakeAddressOf _ | aggregateRangeTo _ _
  | aggregateRangeFrom _ _ | aggregateOrdering _ | unsupported => rfl

theorem placeMentionZstDerefV2_remap {k : LocalId} (place : Place) (ty : MirTy) :
    placeMentionZstDerefV2 (remapPlace k place) ty = placeMentionZstDerefV2 place ty := by
  dsimp [placeMentionZstDerefV2, remapPlace]
  cases place.projection with
  | nil => rfl
  | cons e rest => cases e <;> rfl

theorem evalStatementV2_remap {body : Body} {bIdx : DefId} {k : LocalId}
    {f1 f2 : FrameState} {mem : MemoryState} {callerMem : CallerMemory}
    {stmt : StatementKind} {bb : BasicBlock}
    (hk0 : 0 < k)
    (hdef1 : f1.defId = bIdx) (hdef2 : f2.defId = bIdx)
    (hsys1 : f1.sysrootOp? = none) (hsys2 : f2.sysrootOp? = none)
    (hblk : f1.blockIdx = f2.blockIdx)
    (hrt : f1.retTarget? = f2.retTarget?)
    (hloc : removeAt k f1.locals = f2.locals)
    (hslot : UnitSlotInv body k f1.locals)
    (hbb : MirSemantics.getElem? body.basicBlocks f1.blockIdx = some bb)
    (hcur' : StmtCursorSim k bb.statements (f1.stmtIdx + 1) (f2.stmtIdx + 1))
    (hnm : stmtMentionsLocal k stmt = false) :
    match evalStatementV2 body f1 mem callerMem stmt,
          evalStatementV2 (compactBodyUnitLocal body k) f2 mem callerMem (remapStmt k stmt) with
    | .step s1, .step s2 =>
      (∃ f1' f2',
        s1.frames = [f1'] ∧ s2.frames = [f2'] ∧
        FrameSim body bIdx k f1' f2' ∧
        f1'.retDst? = f1.retDst? ∧ f2'.retDst? = f2.retDst?) ∧
      s1.callerMem = s2.callerMem ∧ s1.mem = s2.mem
    | .done o1, .done o2 => o1 = o2
    | .fault k1, .fault k2 => k1 = k2
    | _, _ => False := by
  have mkFrame : ∀ (l1 l2 : List LocalSlot),
      removeAt k l1 = l2 → UnitSlotInv body k l1 →
      FrameSim body bIdx k
        { f1 with stmtIdx := f1.stmtIdx + 1, locals := l1 }
        { f2 with stmtIdx := f2.stmtIdx + 1, locals := l2 } := by
    intro l1 l2 hl hsl
    refine ⟨by rw [hdef1, hdef2], hblk, by rw [hsys1, hsys2], hrt, ?_⟩
    dsimp [Option.isNone]
    rw [hsys1, hdef1, Nat.beq_refl]
    dsimp [Option.isNone]
    refine ⟨hl, hsl, ?_⟩
    rw [hbb]
    exact hcur'
  cases stmt with
  | nop =>
    dsimp [evalStatementV2, remapStmt]
    exact ⟨⟨_, _, rfl, rfl, mkFrame f1.locals f2.locals hloc hslot, rfl, rfl⟩, rfl, rfl⟩
  | unsupported => rfl
  | storageLive lid =>
    have hne : lid ≠ k := (nat_beq_false_iff lid k).mp hnm
    dsimp [evalStatementV2, remapStmt, compactBodyUnitLocal]
    rw [← hloc, getElem?_removeAt_remap body.locals k lid hne,
        getElem?_removeAt_remap f1.locals k lid hne]
    cases MirSemantics.getElem? body.locals lid with
    | none => rfl
    | some localTy =>
      cases MirSemantics.getElem? f1.locals lid with
      | none => rfl
      | some old =>
        dsimp
        have hs := setElem?_removeAt_sim (v := liveUninitSlot localTy) hslot hne
        cases h1 : MirSemantics.setElem? f1.locals lid (liveUninitSlot localTy) with
        | none =>
          cases h2 : MirSemantics.setElem? (removeAt k f1.locals) (remapLocalId k lid) (liveUninitSlot localTy) with
          | none => rfl
          | some _ => rw [h1, h2] at hs; exact False.elim hs
        | some l1 =>
          cases h2 : MirSemantics.setElem? (removeAt k f1.locals) (remapLocalId k lid) (liveUninitSlot localTy) with
          | none => rw [h1, h2] at hs; exact False.elim hs
          | some l2 =>
            rw [h1, h2] at hs
            dsimp
            cases deallocateLocal mem old with
            | error _ => rfl
            | ok mem1 =>
              exact ⟨⟨_, _, rfl, rfl, mkFrame l1 l2 hs.1 hs.2, rfl, rfl⟩, rfl, rfl⟩
  | storageDead lid =>
    have hne : lid ≠ k := (nat_beq_false_iff lid k).mp hnm
    dsimp [evalStatementV2, remapStmt]
    have hz : Nat.beq (remapLocalId k lid) 0 = Nat.beq lid 0 := by
      have hk_ne : (0 : Nat) ≠ k := Nat.ne_of_lt hk0
      have h := nat_beq_remap hne hk_ne
      rw [remapLocalId_zero hk0] at h
      exact h
    rw [hz]
    cases Nat.beq lid 0 with
    | true => rfl
    | false =>
      dsimp
      rw [← hloc, getElem?_removeAt_remap f1.locals k lid hne]
      cases MirSemantics.getElem? f1.locals lid with
      | none => rfl
      | some old =>
        dsimp
        have hs := setElem?_removeAt_sim (v := .dead) hslot hne
        cases h1 : MirSemantics.setElem? f1.locals lid .dead with
        | none =>
          cases h2 : MirSemantics.setElem? (removeAt k f1.locals) (remapLocalId k lid) .dead with
          | none => rfl
          | some _ => rw [h1, h2] at hs; exact False.elim hs
        | some l1 =>
          cases h2 : MirSemantics.setElem? (removeAt k f1.locals) (remapLocalId k lid) .dead with
          | none => rw [h1, h2] at hs; exact False.elim hs
          | some l2 =>
            rw [h1, h2] at hs
            dsimp
            cases deallocateLocal mem old with
            | error _ => rfl
            | ok mem1 =>
              exact ⟨⟨_, _, rfl, rfl, mkFrame l1 l2 hs.1 hs.2, rfl, rfl⟩, rfl, rfl⟩
  | assign dst rv =>
    dsimp [stmtMentionsLocal] at hnm
    cases hdn : placeMentionsLocalV2 k dst with
    | true => rw [hdn] at hnm; cases hnm
    | false =>
      rw [hdn] at hnm
      dsimp [evalStatementV2, remapStmt, compactBodyUnitLocal]
      rw [← hloc, placeStaticTyV2_remap hdn]
      cases placeStaticTyV2 body.locals dst with
      | none => rfl
      | some dstTy =>
        dsimp
        have hres := resolvePlaceDestV2_remap (bodyLocals := body.locals) (locals := f1.locals)
          (mem := mem) (dstTy := dstTy) hdn
        cases hd1 : resolvePlaceDestV2 body.locals f1.locals mem dst dstTy with
        | error _ =>
          cases hd2 : resolvePlaceDestV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapPlace k dst) dstTy with
          | error _ => rw [hd1, hd2] at hres; exact hres
          | ok _ => rw [hd1, hd2] at hres; exact False.elim hres
        | ok d1 =>
          cases hd2 : resolvePlaceDestV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapPlace k dst) dstTy with
          | error _ => rw [hd1, hd2] at hres; exact False.elim hres
          | ok d2 =>
            rw [hd1, hd2] at hres
            let ⟨hd_eq, hdne⟩ := hres
            subst hd_eq
            dsimp
            have hrv := evalRvalueV2_remap (mem := mem) (dstTy := dstTy) hslot hnm
            cases hr1 : evalRvalueV2 body.locals f1.locals mem dstTy rv with
            | error _ =>
              cases hr2 : evalRvalueV2 (removeAt k body.locals) (removeAt k f1.locals) mem dstTy (remapRvalue k rv) with
              | error _ => rw [hr1, hr2] at hrv; exact hrv
              | ok _ => rw [hr1, hr2] at hrv; exact False.elim hrv
            | ok r1 =>
              cases hr2 : evalRvalueV2 (removeAt k body.locals) (removeAt k f1.locals) mem dstTy (remapRvalue k rv) with
              | error _ => rw [hr1, hr2] at hrv; exact False.elim hrv
              | ok r2 =>
                rw [hr1, hr2] at hrv
                cases r1 with | mk v1 r1 => cases r1 with | mk l1 m1 =>
                cases r2 with | mk v2 r2 => cases r2 with | mk l2 m2 =>
                let ⟨hv, hl1, hsl1, hm1⟩ := hrv
                subst hv; subst hl1; subst hm1
                dsimp
                have hw := writePlaceDestV2_remap (mem := m1) (dstTy := dstTy) (val := v1) hsl1 hdne
                cases hw1 : writePlaceDestV2 l1 m1 d1 dstTy v1 with
                | error _ =>
                  cases hw2 : writePlaceDestV2 (removeAt k l1) m1 (remapPlaceDestV2 k d1) dstTy v1 with
                  | error _ => rw [hw1, hw2] at hw; exact hw
                  | ok _ => rw [hw1, hw2] at hw; exact False.elim hw
                | ok w1 =>
                  cases hw2 : writePlaceDestV2 (removeAt k l1) m1 (remapPlaceDestV2 k d1) dstTy v1 with
                  | error _ => rw [hw1, hw2] at hw; exact False.elim hw
                  | ok w2 =>
                    rw [hw1, hw2] at hw
                    cases w1 with | mk l2a m2a =>
                    cases w2 with | mk l2b m2b =>
                    let ⟨hl2, hsl2, hm2⟩ := hw
                    subst hl2; subst hm2
                    dsimp
                    rw [checkAssignCopyHazardV2_remap hdne hnm]
                    cases checkAssignCopyHazardV2 body.locals f1.locals mem d1 dstTy rv with
                    | error _ => rfl
                    | ok _ =>
                      exact ⟨⟨_, _, rfl, rfl, mkFrame l2a (removeAt k l2a) rfl hsl2, rfl, rfl⟩, rfl, rfl⟩
  | placeMention place =>
    dsimp [evalStatementV2, remapStmt, compactBodyUnitLocal]
    rw [← hloc]
    have hr := readPlaceV2_remap (mem := mem) (isMove := false) hslot hnm
    cases h1 : readPlaceV2 body.locals f1.locals mem false place with
    | error _ =>
      cases h2 : readPlaceV2 (removeAt k body.locals) (removeAt k f1.locals) mem false (remapPlace k place) with
      | error _ => rw [h1, h2] at hr; exact hr
      | ok _ => rw [h1, h2] at hr; exact False.elim hr
    | ok r1 =>
      cases h2 : readPlaceV2 (removeAt k body.locals) (removeAt k f1.locals) mem false (remapPlace k place) with
      | error _ => rw [h1, h2] at hr; exact False.elim hr
      | ok r2 =>
        rw [h1, h2] at hr
        cases r1 with | mk ty1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
        cases r2 with | mk ty2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
        let ⟨hty, _, _, _, _⟩ := hr
        subst hty
        dsimp
        rw [placeMentionZstDerefV2_remap place ty1]
        cases placeMentionZstDerefV2 place ty1 with
        | true => rfl
        | false =>
          exact ⟨⟨_, _, rfl, rfl, mkFrame f1.locals (removeAt k f1.locals) rfl hslot, rfl, rfl⟩, rfl, rfl⟩

/-! ## Section 4: Profile v2 Memory/Drop Helpers & Terminator Lockstep -/

theorem frameLocalAllocIds_removeAt {body : Body} {k : LocalId} :
    ∀ (locals : List LocalSlot) (idx : Nat),
      MirSemantics.getElem? locals idx =
        some (if hasStorageAnnotation body k then .dead else .immediate (some .unit)) →
      frameLocalAllocIds (removeAt idx locals) = frameLocalAllocIds locals
  | [], _, h => by cases h
  | slot :: rest, 0, h => by
    dsimp [MirSemantics.getElem?] at h
    injection h with hs
    subst hs
    dsimp [removeAt]
    cases hasStorageAnnotation body k <;> rfl
  | slot :: rest, idx + 1, h => by
    dsimp [removeAt, frameLocalAllocIds]
    cases slot <;> dsimp [frameLocalAllocIds]
    · exact frameLocalAllocIds_removeAt rest idx h
    · exact frameLocalAllocIds_removeAt rest idx h
    · exact congrArg (_ :: ·) (frameLocalAllocIds_removeAt rest idx h)
    · exact frameLocalAllocIds_removeAt rest idx h

theorem extractReturnMemoryV2_removeAt {body : Body} {k : LocalId}
    {callerMem : CallerMemory} {mem : MemoryState} {locals : List LocalSlot}
    (hslot : UnitSlotInv body k locals) :
    extractReturnMemoryV2 callerMem mem (removeAt k locals) =
      extractReturnMemoryV2 callerMem mem locals := by
  dsimp [extractReturnMemoryV2]
  rw [frameLocalAllocIds_removeAt locals k hslot]

theorem deallocateFrameLocalsV2_removeAt {body : Body} {k : LocalId} :
    ∀ (locals : List LocalSlot) (idx : Nat) (mem : MemoryState),
      MirSemantics.getElem? locals idx =
        some (if hasStorageAnnotation body k then .dead else .immediate (some .unit)) →
      deallocateFrameLocalsV2 mem (removeAt idx locals) =
        deallocateFrameLocalsV2 mem locals
  | [], _, _, h => by cases h
  | slot :: rest, 0, mem, h => by
    dsimp [MirSemantics.getElem?] at h
    injection h with hs
    subst hs
    dsimp [removeAt, deallocateFrameLocalsV2]
    cases hasStorageAnnotation body k <;> rfl
  | slot :: rest, idx + 1, mem, h => by
    dsimp [removeAt, deallocateFrameLocalsV2]
    cases deallocateLocal mem slot with
    | error _ => rfl
    | ok mem1 => exact deallocateFrameLocalsV2_removeAt rest idx mem1 h

theorem isDropHandleRefV2_remap {bodyLocals : List MirTy} {k lid : LocalId}
    (hne : lid ≠ k) :
    isDropHandleRefV2 (removeAt k bodyLocals) (remapLocalId k lid) =
      isDropHandleRefV2 bodyLocals lid := by
  dsimp [isDropHandleRefV2]
  rw [getElem?_removeAt_remap bodyLocals k lid hne]

theorem dropLocalPlaceV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {place : Place}
    (hslot : UnitSlotInv body k locals)
    (hnm : placeMentionsLocalV2 k place = false) :
    match dropLocalPlaceV2 body.locals locals mem place,
          dropLocalPlaceV2 (removeAt k body.locals) (removeAt k locals) mem (remapPlace k place) with
    | .ok (l1, m1), .ok (l2, m2) =>
      removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  dsimp [placeMentionsLocalV2] at hnm
  cases hl : Nat.beq place.localId k with
  | true => rw [hl] at hnm; cases hnm
  | false =>
    rw [hl] at hnm
    have hne : place.localId ≠ k := (nat_beq_false_iff _ _).mp hl
    dsimp [dropLocalPlaceV2, remapPlace]
    have hpr := promoteLocalToMemory_remap (mem := mem) hslot hne
    cases hp1 : promoteLocalToMemory body.locals locals mem place.localId with
    | error _ =>
      cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k place.localId) with
      | error _ => rw [hp1, hp2] at hpr; exact hpr
      | ok _ => rw [hp1, hp2] at hpr; exact False.elim hpr
    | ok r1 =>
      cases hp2 : promoteLocalToMemory (removeAt k body.locals) (removeAt k locals) mem (remapLocalId k place.localId) with
      | error _ => rw [hp1, hp2] at hpr; exact False.elim hpr
      | ok r2 =>
        rw [hp1, hp2] at hpr
        cases r1 with | mk lt1 r1 => cases r1 with | mk mp1 r1 => cases r1 with | mk l1 m1 =>
        cases r2 with | mk lt2 r2 => cases r2 with | mk mp2 r2 => cases r2 with | mk l2 m2 =>
        let ⟨hlt, hmp, hloc, hsl, hm⟩ := hpr
        subst hlt; subst hmp; subst hloc; subst hm
        dsimp
        cases (!Nat.beq mp1.offset 0) with
        | true => rfl
        | false =>
          dsimp
          rw [resolveIndexProjsV2_remap place.projection hnm]
          cases resolveIndexProjsV2 body.locals l1 m1 place.projection with
          | error _ => rfl
          | ok resolved =>
            dsimp
            cases projsHaveDowncastV2 resolved with
            | true =>
              dsimp
              cases projectMemoryPlaceV2 m1 mp1.allocId mp1.offset lt1 [] resolved with
              | error _ => rfl
              | ok pair =>
                cases pair with | mk leafTy off =>
                dsimp
                cases (!isSupportedV2LocalTy leafTy || !tyNeedsDropV2 leafTy) with
                | true => rfl
                | false =>
                  dsimp
                  cases loadIndirectV2 m1 leafTy ⟨mp1.allocId, off⟩ with
                  | error _ => rfl
                  | ok ov =>
                    cases ov with
                    | none => rfl
                    | some v =>
                      dsimp
                      cases dropGlueV2 m1 leafTy v with
                      | error _ => rfl
                      | ok _ => exact ⟨rfl, hsl, rfl⟩
            | false =>
              dsimp
              cases dropDerefPlaceV2 m1 lt1 ⟨some mp1.allocId, 0, .isize⟩ resolved with
              | error _ => rfl
              | ok _ => exact ⟨rfl, hsl, rfl⟩

theorem dropProjectedV2_remap {body : Body} {locals : List LocalSlot}
    {mem : MemoryState} {k : LocalId} {place : Place}
    (hslot : UnitSlotInv body k locals)
    (hnm : placeMentionsLocalV2 k place = false) :
    match dropProjectedV2 body.locals locals mem place,
          dropProjectedV2 (removeAt k body.locals) (removeAt k locals) mem (remapPlace k place) with
    | .ok (l1, m1), .ok (l2, m2) =>
      removeAt k l1 = l2 ∧ UnitSlotInv body k l1 ∧ m1 = m2
    | .error f1, .error f2 => f1 = f2
    | _, _ => False := by
  have hnm_copy := hnm
  dsimp [placeMentionsLocalV2] at hnm
  cases hl : Nat.beq place.localId k with
  | true => rw [hl] at hnm; cases hnm
  | false =>
    rw [hl] at hnm
    have hne : place.localId ≠ k := (nat_beq_false_iff _ _).mp hl
    dsimp [dropProjectedV2, remapPlace]
    cases hpr : place.projection with
    | nil => rfl
    | cons e rest =>
      have hres_pr := resolveIndexProjsV2_remap (bodyLocals := body.locals) (locals := locals) (mem := mem)
        place.projection hnm
      rw [hpr] at hres_pr
      rw [hpr] at hnm
      cases e with
      | deref =>
        dsimp [List.any, projElemMentionsLocalV2] at hnm
        dsimp [List.map, remapProjElem]
        rw [getElem?_removeAt_remap body.locals k place.localId hne,
            getElem?_removeAt_remap locals k place.localId hne]
        cases MirSemantics.getElem? body.locals place.localId with
        | none => rfl
        | some baseTy =>
          cases baseTy with
          | ref m pt =>
            cases m with
            | shared => rfl
            | «mut» =>
              cases MirSemantics.getElem? locals place.localId with
              | none => rfl
              | some slot =>
                dsimp
                cases slot with
                | dead | partialTuple _ => rfl
                | immediate ov =>
                  dsimp
                  cases ov with
                  | none => rfl
                  | some v =>
                    cases v with
                    | ptr pv =>
                      dsimp
                      rw [resolveIndexProjsV2_remap rest hnm]
                      cases resolveIndexProjsV2 body.locals locals mem rest with
                      | error _ => rfl
                      | ok resolved =>
                        dsimp
                        cases dropDerefPlaceV2 mem pt pv resolved with
                        | error _ => rfl
                        | ok _ => exact ⟨rfl, hslot, rfl⟩
                    | _ => rfl
                | indirect mp =>
                  dsimp
                  cases loadIndirectV2 mem (.ref .mut pt) mp with
                  | error _ => rfl
                  | ok ov =>
                    cases ov with
                    | none => rfl
                    | some v =>
                      cases v with
                      | ptr pv =>
                        dsimp
                        rw [resolveIndexProjsV2_remap rest hnm]
                        cases resolveIndexProjsV2 body.locals locals mem rest with
                        | error _ => rfl
                        | ok resolved =>
                          dsimp
                          cases dropDerefPlaceV2 mem pt pv resolved with
                          | error _ => rfl
                          | ok _ => exact ⟨rfl, hslot, rfl⟩
                      | _ => rfl
          | _ => rfl
      | field idx fTy =>
        dsimp [List.map, remapProjElem]
        rw [getElem?_removeAt_remap body.locals k place.localId hne,
            getElem?_removeAt_remap locals k place.localId hne]
        cases MirSemantics.getElem? body.locals place.localId with
        | none =>
          have hd := dropLocalPlaceV2_remap (mem := mem) hslot hnm_copy
          dsimp [remapPlace] at hd; rw [hpr] at hd; exact hd
        | some baseTy =>
          cases baseTy with
          | tuple _ =>
            cases MirSemantics.getElem? locals place.localId with
            | none =>
              have hd := dropLocalPlaceV2_remap (mem := mem) hslot hnm_copy
              dsimp [remapPlace] at hd; rw [hpr] at hd; exact hd
            | some slot =>
              cases slot with
              | immediate _ | partialTuple _ =>
                have hr := readPlaceV2_remap (mem := mem) (isMove := true) hslot hnm_copy
                dsimp [remapPlace] at hr; rw [hpr] at hr
                dsimp [List.map, remapProjElem] at hr
                cases h1 : readPlaceV2 body.locals locals mem true place with
                | error _ =>
                  cases h2 : readPlaceV2 (removeAt k body.locals) (removeAt k locals) mem true { localId := remapLocalId k place.localId, projection := .field idx fTy :: rest.map (remapProjElem k) } with
                  | error _ => rw [h1, h2] at hr; exact hr
                  | ok _ => rw [h1, h2] at hr; exact False.elim hr
                | ok r1 =>
                  cases h2 : readPlaceV2 (removeAt k body.locals) (removeAt k locals) mem true { localId := remapLocalId k place.localId, projection := .field idx fTy :: rest.map (remapProjElem k) } with
                  | error _ => rw [h1, h2] at hr; exact False.elim hr
                  | ok r2 =>
                    rw [h1, h2] at hr
                    cases r1 with | mk fTy1 r1 => cases r1 with | mk ov1 r1 => cases r1 with | mk l1 m1 =>
                    cases r2 with | mk fTy2 r2 => cases r2 with | mk ov2 r2 => cases r2 with | mk l2 m2 =>
                    let ⟨hft, hov, hloc, hsl, hm⟩ := hr
                    subst hft; subst hov; subst hloc; subst hm
                    dsimp
                    cases ov1 with
                    | none => rfl
                    | some v =>
                      dsimp
                      cases (!isSupportedV2LocalTy fTy1 || !tyNeedsDropV2 fTy1) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases dropGlueV2 m1 fTy1 v with
                        | error _ => rfl
                        | ok _ => exact ⟨rfl, hsl, rfl⟩
              | dead | indirect _ =>
                have hd := dropLocalPlaceV2_remap (mem := mem) hslot hnm_copy
                dsimp [remapPlace] at hd; rw [hpr] at hd; exact hd
          | _ =>
            have hd := dropLocalPlaceV2_remap (mem := mem) hslot hnm_copy
            dsimp [remapPlace] at hd; rw [hpr] at hd; exact hd
      | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
        have hd := dropLocalPlaceV2_remap (mem := mem) hslot hnm_copy
        dsimp [remapPlace] at hd; rw [hpr] at hd; exact hd

theorem localIsIndirectV2_remap {locals : List LocalSlot} {k lid : LocalId}
    (hne : lid ≠ k) :
    localIsIndirectV2 (removeAt k locals) (remapLocalId k lid) =
      localIsIndirectV2 locals lid := by
  dsimp [localIsIndirectV2]
  rw [getElem?_removeAt_remap locals k lid hne]

theorem coreCallOperandsAdmittedV2_remap {k : LocalId}
    (locals : List LocalSlot) (op : CoreCallOp) (args : List Operand) (dst : Place)
    (ha : operandListMentionsLocalV2 k args = false)
    (hd : placeMentionsLocalV2 k dst = false) :
    coreCallOperandsAdmittedV2 (removeAt k locals) op (args.map (remapOperand k)) (remapPlace k dst) =
      coreCallOperandsAdmittedV2 locals op args dst := by
  have hdne : dst.localId ≠ k := place_localId_ne hd
  dsimp [coreCallOperandsAdmittedV2]
  cases op with
  | memReplace _ =>
    rw [moveDefinitelyDisjoint_remap ha hd,
        remapPlace_localId, localIsIndirectV2_remap hdne]
    cases args with
    | nil => rfl
    | cons a0 r1 =>
      cases r1 with
      | nil => rfl
      | cons a1 r2 =>
        cases a1 <;> cases r2 <;> rfl
  | optionTake _ =>
    rw [moveDefinitelyDisjoint_remap ha hd,
        remapPlace_localId, localIsIndirectV2_remap hdne]
  | _ => rfl

theorem evalTerminatorV2_remap {body : Body} {bIdx : DefId} {k : LocalId}
    {bb : BasicBlock} {f1 f2 : FrameState} {mem : MemoryState}
    {callerMem : CallerMemory} {ps : PanicStrategy}
    {hasLocalPanicHandler overflowChecks : Bool}
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hdef1 : f1.defId = bIdx) (hdef2 : f2.defId = bIdx)
    (hsys1 : f1.sysrootOp? = none) (hsys2 : f2.sysrootOp? = none)
    (hrt : f1.retTarget? = f2.retTarget?)
    (hloc : removeAt k f1.locals = f2.locals)
    (hslot : UnitSlotInv body k f1.locals)
    (hnm : terminatorMentionsLocalV2 k bb.terminator = false) :
    let bb' : BasicBlock :=
      { bb with
        statements := (elideUnitMarkerTriples k bb.statements).map (remapStmt k)
        terminator := remapTerminator k bb.terminator }
    match evalTerminatorV2 body bb f1 mem callerMem ps hasLocalPanicHandler overflowChecks,
          evalTerminatorV2 (compactBodyUnitLocal body k) bb' f2 mem callerMem ps hasLocalPanicHandler overflowChecks with
    | .step s1, .step s2 =>
      (∃ f1' f2',
        s1.frames = [f1'] ∧ s2.frames = [f2'] ∧
        FrameSim body bIdx k f1' f2' ∧
        f1'.retDst? = f1.retDst? ∧ f2'.retDst? = f2.retDst?) ∧
      s1.callerMem = s2.callerMem ∧ s1.mem = s2.mem
    | .done o1, .done o2 => o1 = o2
    | .fault k1, .fault k2 => k1 = k2
    | _, _ => False := by
  let ⟨harg, _, _⟩ := isolation_parts hiso
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le body.argumentCount) harg
  have mkJump : ∀ (tgt : BasicBlockId) (l1 l2 : List LocalSlot),
      removeAt k l1 = l2 → UnitSlotInv body k l1 →
      FrameSim body bIdx k
        { f1 with blockIdx := tgt, stmtIdx := 0, locals := l1 }
        { f2 with blockIdx := tgt, stmtIdx := 0, locals := l2 } := by
    intro tgt l1 l2 hl hsl
    refine ⟨by rw [hdef1, hdef2], rfl, by rw [hsys1, hsys2], hrt, ?_⟩
    dsimp [Option.isNone]
    rw [hsys1, hdef1, Nat.beq_refl]
    dsimp [Option.isNone]
    refine ⟨hl, hsl, ?_⟩
    cases MirSemantics.getElem? body.basicBlocks tgt with
    | none => rfl
    | some tbb => exact StmtCursorSim.zero tbb.statements
  dsimp [evalTerminatorV2, compactBodyUnitLocal]
  cases hterm : bb.terminator with
  | goto tgt =>
    dsimp [remapTerminator, jumpToBlock]
    exact ⟨⟨_, _, rfl, rfl, mkJump tgt f1.locals f2.locals hloc hslot, rfl, rfl⟩, rfl, rfl⟩
  | return_ =>
    dsimp [remapTerminator]
    cases bb.cleanup with
    | true => rfl
    | false =>
      dsimp
      rw [← hloc, getElem?_removeAt_lt body.locals k 0 hk0,
          getElem?_removeAt_lt f1.locals k 0 hk0]
      cases MirSemantics.getElem? body.locals 0 with
      | none => rfl
      | some retTy =>
        dsimp
        cases MirSemantics.getElem? f1.locals 0 with
        | none => rfl
        | some slot =>
          cases slot with
          | dead | partialTuple _ => rfl
          | immediate ov =>
            cases ov with
            | none => rfl
            | some retVal =>
              dsimp
              cases hasEscapingRodataPtr callerMem mem retTy retVal with
              | true => rfl
              | false =>
                dsimp
                cases (!refsStayInCallerMem callerMem retTy retVal ||
                    !refsValidInMem mem retTy retVal ||
                    !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal)) with
                | true => rfl
                | false =>
                  dsimp
                  rw [extractReturnMemoryV2_removeAt hslot]
          | indirect mplace =>
            dsimp
            cases loadIndirectV2 mem retTy mplace with
            | error _ => rfl
            | ok ov =>
              cases ov with
              | none => rfl
              | some retVal =>
                dsimp
                cases hasEscapingRodataPtr callerMem mem retTy retVal with
                | true => rfl
                | false =>
                  dsimp
                  cases (!refsStayInCallerMem callerMem retTy retVal ||
                      !refsValidInMem mem retTy retVal ||
                      !spansPairwiseDisjoint (valueAccessSpans mem retTy retVal)) with
                  | true => rfl
                  | false =>
                    dsimp
                    rw [extractReturnMemoryV2_removeAt hslot]
  | unreachable | unwindResume | call _ _ _ _ _ | callNe _ _ _ _ _
  | callVia _ _ _ _ _ _ | unsupported => rfl
  | switchInt discr targets =>
    rw [hterm] at hnm
    dsimp [remapTerminator]
    rw [← hloc]
    have ho := evalPrimitiveOperandV2_remap (mem := mem) hslot hnm
    cases h1 : evalPrimitiveOperandV2 body.locals f1.locals mem discr with
    | error _ =>
      cases h2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapOperand k discr) with
      | error _ => rw [h1, h2] at ho; exact ho
      | ok _ => rw [h1, h2] at ho; exact False.elim ho
    | ok r1 =>
      cases h2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapOperand k discr) with
      | error _ => rw [h1, h2] at ho; exact False.elim ho
      | ok r2 =>
        rw [h1, h2] at ho
        cases r1 with | mk dv1 r1 => cases r1 with | mk l1 m1 =>
        cases r2 with | mk dv2 r2 => cases r2 with | mk l2 m2 =>
        let ⟨hdv, hl, hsl, hm⟩ := ho
        subst hdv; subst hl; subst hm
        dsimp
        cases dv1 with
        | scalar sv =>
          dsimp
          cases evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches with
          | error _ => rfl
          | ok tgt =>
            dsimp [jumpToBlock]
            exact ⟨⟨_, _, rfl, rfl, mkJump tgt l1 (removeAt k l1) rfl hsl, rfl, rfl⟩, rfl, rfl⟩
        | bool b =>
          dsimp
          cases evalBoolSwitchBranches b targets.otherwise targets.branches with
          | error _ => rfl
          | ok tgt =>
            dsimp [jumpToBlock]
            exact ⟨⟨_, _, rfl, rfl, mkJump tgt l1 (removeAt k l1) rfl hsl, rfl, rfl⟩, rfl, rfl⟩
        | char c =>
          dsimp
          cases evalCharSwitchBranches c targets.otherwise targets.branches with
          | error _ => rfl
          | ok tgt =>
            dsimp [jumpToBlock]
            exact ⟨⟨_, _, rfl, rfl, mkJump tgt l1 (removeAt k l1) rfl hsl, rfl, rfl⟩, rfl, rfl⟩
        | _ =>
          dsimp
          cases targets.branches with
          | cons _ _ => rfl
          | nil =>
            dsimp [jumpToBlock]
            exact ⟨⟨_, _, rfl, rfl, mkJump targets.otherwise l1 (removeAt k l1) rfl hsl, rfl, rfl⟩, rfl, rfl⟩
  | assert cond expected msg tgt unwind =>
    rw [hterm] at hnm
    dsimp [remapTerminator]
    rw [← hloc]
    have ho := evalPrimitiveOperandV2_remap (mem := mem) hslot hnm
    cases h1 : evalPrimitiveOperandV2 body.locals f1.locals mem cond with
    | error _ =>
      cases h2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapOperand k cond) with
      | error _ => rw [h1, h2] at ho; exact ho
      | ok _ => rw [h1, h2] at ho; exact False.elim ho
    | ok r1 =>
      cases h2 : evalPrimitiveOperandV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapOperand k cond) with
      | error _ => rw [h1, h2] at ho; exact False.elim ho
      | ok r2 =>
        rw [h1, h2] at ho
        cases r1 with | mk cv1 r1 => cases r1 with | mk l1 m1 =>
        cases r2 with | mk cv2 r2 => cases r2 with | mk l2 m2 =>
        let ⟨hcv, hl, hsl, hm⟩ := ho
        subst hcv; subst hl; subst hm
        dsimp
        cases cv1 with
        | bool b =>
          dsimp
          cases (b == expected) with
          | true =>
            dsimp [jumpToBlock]
            exact ⟨⟨_, _, rfl, rfl, mkJump tgt l1 (removeAt k l1) rfl hsl, rfl, rfl⟩, rfl, rfl⟩
          | false =>
            dsimp
            have hns := evalAssertFailure_not_step msg ps unwind (extractCallerMemory callerMem m1)
              hasLocalPanicHandler overflowChecks
            cases hfail : evalAssertFailure msg ps unwind (extractCallerMemory callerMem m1)
                hasLocalPanicHandler overflowChecks with
            | step s => exact False.elim (hns s hfail)
            | done _ => rfl
            | fault _ => rfl
        | _ => rfl
  | coreCall op args dst optTgt unwind =>
    rw [hterm] at hnm
    dsimp [terminatorMentionsLocalV2] at hnm
    cases ha_nm : operandListMentionsLocalV2 k args with
    | true => rw [ha_nm] at hnm; cases hnm
    | false =>
      rw [ha_nm] at hnm
      have hdne : dst.localId ≠ k := place_localId_ne hnm
      cases optTgt with
      | some tgt =>
        dsimp [remapTerminator]
        rw [remapPlace_projection_isEmpty, ← hloc,
            coreCallOperandsAdmittedV2_remap f1.locals op args dst ha_nm hnm]
        cases (!dst.projection.isEmpty || !coreCallOperandsAdmittedV2 f1.locals op args dst) with
        | true => rfl
        | false =>
          dsimp
          rw [remapPlace_localId,
              getElem?_removeAt_remap body.locals k dst.localId hdne]
          cases MirSemantics.getElem? body.locals dst.localId with
          | none => rfl
          | some dstTy =>
            dsimp
            have ha := evalArgOperandsV2_remap args f1.locals mem hslot ha_nm
            cases h1 : evalArgOperandsV2 body.locals f1.locals mem args with
            | error _ =>
              cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
              | error _ => rw [h1, h2] at ha; exact ha
              | ok _ => rw [h1, h2] at ha; exact False.elim ha
            | ok r1 =>
              cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
              | error _ => rw [h1, h2] at ha; exact False.elim ha
              | ok r2 =>
                rw [h1, h2] at ha
                cases r1 with | mk targs1 r1 => cases r1 with | mk l1 m1 =>
                cases r2 with | mk targs2 r2 => cases r2 with | mk l2 m2 =>
                let ⟨htargs, hl1, hsl1, hm1⟩ := ha
                subst htargs; subst hl1; subst hm1
                dsimp
                rw [getElem?_removeAt_remap l1 k dst.localId hdne]
                cases MirSemantics.getElem? l1 dst.localId with
                | none => rfl
                | some slot =>
                  cases slot with
                  | dead => rfl
                  | immediate _ | indirect _ | partialTuple _ =>
                    dsimp
                    cases execCoreCallOpWithMemOutcome m1 op targs1 dstTy with
                    | fault _ => rfl
                    | panicked =>
                      dsimp [evalCorePanicAbort]
                      cases ps <;> cases hasLocalPanicHandler <;> cases unwind <;> rfl
                    | ok resVal m2 =>
                      dsimp
                      have hw := writePlaceV2_remap (mem := m2) (dstTy := dstTy) (val := resVal) hsl1 hnm
                      cases hw1 : writePlaceV2 body.locals l1 m2 dst dstTy resVal with
                      | error _ =>
                        cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k l1) m2 (remapPlace k dst) dstTy resVal with
                        | error _ => rw [hw1, hw2] at hw; exact hw
                        | ok _ => rw [hw1, hw2] at hw; exact False.elim hw
                      | ok w1 =>
                        cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k l1) m2 (remapPlace k dst) dstTy resVal with
                        | error _ => rw [hw1, hw2] at hw; exact False.elim hw
                        | ok w2 =>
                          rw [hw1, hw2] at hw
                          cases w1 with | mk l2a m3a =>
                          cases w2 with | mk l2b m3b =>
                          let ⟨hl2, hsl2, hm3⟩ := hw
                          subst hl2; subst hm3
                          dsimp [jumpToBlock]
                          exact ⟨⟨_, _, rfl, rfl, mkJump tgt l2a (removeAt k l2a) rfl hsl2, rfl, rfl⟩, rfl, rfl⟩
      | none =>
        cases op with
        | panicAbort =>
          dsimp [remapTerminator]
          rw [remapPlace_projection_isEmpty]
          cases (!dst.projection.isEmpty) with
          | true => rfl
          | false =>
            dsimp
            rw [remapPlace_localId, ← hloc,
                getElem?_removeAt_remap body.locals k dst.localId hdne,
                getElem?_removeAt_remap f1.locals k dst.localId hdne]
            cases MirSemantics.getElem? body.locals dst.localId with
            | none => rfl
            | some dTy =>
              cases dTy with
              | never =>
                cases MirSemantics.getElem? f1.locals dst.localId with
                | none => rfl
                | some slot =>
                  cases slot with
                  | dead | partialTuple _ => rfl
                  | immediate _ | indirect _ =>
                    dsimp
                    have ha := evalArgOperandsV2_remap args f1.locals mem hslot ha_nm
                    cases h1 : evalArgOperandsV2 body.locals f1.locals mem args with
                    | error _ =>
                      cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                      | error _ => rw [h1, h2] at ha; exact ha
                      | ok _ => rw [h1, h2] at ha; exact False.elim ha
                    | ok r1 =>
                      cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                      | error _ => rw [h1, h2] at ha; exact False.elim ha
                      | ok r2 =>
                        rw [h1, h2] at ha
                        cases r1 with | mk targs1 r1 => cases r1 with | mk l1 m1 =>
                        cases r2 with | mk targs2 r2 => cases r2 with | mk l2 m2 =>
                        let ⟨htargs, hl1, hsl1, hm1⟩ := ha
                        subst htargs; subst hl1; subst hm1
                        dsimp
                        cases validatePanicAbortArgs m1 targs1 with
                        | error _ => rfl
                        | ok _ =>
                          dsimp [evalCorePanicAbort]
                          cases ps <;> cases hasLocalPanicHandler <;> cases unwind <;> rfl
              | _ => rfl
        | _ => rfl
  | drop place tgt unwind =>
    rw [hterm] at hnm
    have hpne : place.localId ≠ k := place_localId_ne hnm
    dsimp [remapTerminator]
    rw [← hloc]
    have hpr_r : (remapPlace k place).projection = place.projection.map (remapProjElem k) := rfl
    have hlid_r : (remapPlace k place).localId = remapLocalId k place.localId := rfl
    rw [hpr_r, hlid_r]
    cases hpr : place.projection with
    | nil =>
      dsimp [List.map]
      rw [getElem?_removeAt_remap body.locals k place.localId hpne,
          getElem?_removeAt_remap f1.locals k place.localId hpne]
      cases MirSemantics.getElem? body.locals place.localId with
      | none => rfl
      | some ty =>
        cases MirSemantics.getElem? f1.locals place.localId with
        | none => rfl
        | some slot =>
          cases slot with
          | dead | partialTuple _ => rfl
          | immediate optVal =>
            dsimp
            cases (!isSupportedV2LocalTy ty) with
            | true => rfl
            | false =>
              dsimp
              cases (!tyNeedsDropV2 ty) with
              | true =>
                dsimp
                have hs := setElem?_removeAt_sim (v := liveUninitSlot ty) hslot hpne
                cases h1 : MirSemantics.setElem? f1.locals place.localId (liveUninitSlot ty) with
                | none =>
                  cases h2 : MirSemantics.setElem? (removeAt k f1.locals) (remapLocalId k place.localId) (liveUninitSlot ty) with
                  | none => rfl
                  | some _ => rw [h1, h2] at hs; exact False.elim hs
                | some l1 =>
                  cases h2 : MirSemantics.setElem? (removeAt k f1.locals) (remapLocalId k place.localId) (liveUninitSlot ty) with
                  | none => rw [h1, h2] at hs; exact False.elim hs
                  | some l2 =>
                    rw [h1, h2] at hs
                    dsimp [jumpToBlock]
                    exact ⟨⟨_, _, rfl, rfl, mkJump tgt l1 l2 hs.1 hs.2, rfl, rfl⟩, rfl, rfl⟩
              | false =>
                dsimp
                cases optVal with
                | none => rfl
                | some v =>
                  dsimp
                  cases dropGlueV2 mem ty v with
                  | error _ => rfl
                  | ok mem1 =>
                    dsimp
                    have hs := setElem?_removeAt_sim (v := liveUninitSlot ty) hslot hpne
                    cases h1 : MirSemantics.setElem? f1.locals place.localId (liveUninitSlot ty) with
                    | none =>
                      cases h2 : MirSemantics.setElem? (removeAt k f1.locals) (remapLocalId k place.localId) (liveUninitSlot ty) with
                      | none => rfl
                      | some _ => rw [h1, h2] at hs; exact False.elim hs
                    | some l1 =>
                      cases h2 : MirSemantics.setElem? (removeAt k f1.locals) (remapLocalId k place.localId) (liveUninitSlot ty) with
                      | none => rw [h1, h2] at hs; exact False.elim hs
                      | some l2 =>
                        rw [h1, h2] at hs
                        dsimp [jumpToBlock]
                        exact ⟨⟨_, _, rfl, rfl, mkJump tgt l1 l2 hs.1 hs.2, rfl, rfl⟩, rfl, rfl⟩
          | indirect mplace =>
            dsimp
            cases (!isSupportedV2LocalTy ty) with
            | true => rfl
            | false =>
              dsimp
              cases (!tyNeedsDropV2 ty) with
              | true =>
                dsimp
                cases deinitIndirectV2 mem ty mplace with
                | error _ => rfl
                | ok mem2 =>
                  dsimp [jumpToBlock]
                  exact ⟨⟨_, _, rfl, rfl, mkJump tgt f1.locals f2.locals hloc hslot, rfl, rfl⟩, rfl, rfl⟩
              | false =>
                dsimp
                cases loadIndirectV2 mem ty mplace with
                | error _ => rfl
                | ok ov =>
                  cases ov with
                  | none => rfl
                  | some v =>
                    dsimp
                    cases dropGlueV2 mem ty v with
                    | error _ => rfl
                    | ok mem1 =>
                      dsimp
                      cases deinitIndirectV2 mem1 ty mplace with
                      | error _ => rfl
                      | ok mem2 =>
                        dsimp [jumpToBlock]
                        exact ⟨⟨_, _, rfl, rfl, mkJump tgt f1.locals f2.locals hloc hslot, rfl, rfl⟩, rfl, rfl⟩
    | cons e rest =>
      have hd_all := dropProjectedV2_remap (mem := mem) hslot hnm
      cases e with
      | deref =>
        cases rest with
        | nil =>
          dsimp [List.map, remapProjElem]
          rw [isDropHandleRefV2_remap hpne]
          cases (!isDropHandleRefV2 body.locals place.localId) with
          | true =>
            dsimp
            cases hd1 : dropProjectedV2 body.locals f1.locals mem place with
            | error _ =>
              cases hd2 : dropProjectedV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapPlace k place) with
              | error _ => rw [hd1, hd2] at hd_all; exact hd_all
              | ok _ => rw [hd1, hd2] at hd_all; exact False.elim hd_all
            | ok w1 =>
              cases hd2 : dropProjectedV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapPlace k place) with
              | error _ => rw [hd1, hd2] at hd_all; exact False.elim hd_all
              | ok w2 =>
                rw [hd1, hd2] at hd_all
                cases w1 with | mk l1 m1 =>
                cases w2 with | mk l2 m2 =>
                let ⟨hl, hsl, hm⟩ := hd_all
                subst hl; subst hm
                dsimp [jumpToBlock]
                exact ⟨⟨_, _, rfl, rfl, mkJump tgt l1 (removeAt k l1) rfl hsl, rfl, rfl⟩, rfl, rfl⟩
          | false =>
            dsimp
            rw [getElem?_removeAt_remap body.locals k place.localId hpne,
                getElem?_removeAt_remap f1.locals k place.localId hpne]
            cases MirSemantics.getElem? body.locals place.localId with
            | none => rfl
            | some ty =>
              cases ty with
              | ref m pt =>
                cases m with
                | shared => rfl
                | «mut» =>
                  cases MirSemantics.getElem? f1.locals place.localId with
                  | none => rfl
                  | some slot =>
                    dsimp
                    cases slot with
                    | dead | partialTuple _ => rfl
                    | immediate ov =>
                      dsimp
                      cases ov with
                      | none => rfl
                      | some v =>
                        cases v with
                        | ptr selfPtr =>
                          cases pt with
                          | vec elem =>
                            dsimp
                            cases readVecFromRef mem true elem selfPtr with
                            | error _ => rfl
                            | ok vv =>
                              dsimp
                              cases selfPtr.allocId with
                              | none => rfl
                              | some aid =>
                                dsimp
                                cases dropGlueV2 mem (.vec elem) vv.toVal with
                                | error _ => rfl
                                | ok mem1 =>
                                  dsimp
                                  cases deinitIndirectV2 mem1 (.vec elem) ⟨aid, selfPtr.offsetBytes.toNat⟩ with
                                  | error _ => rfl
                                  | ok mem2 =>
                                    dsimp [jumpToBlock]
                                    exact ⟨⟨_, _, rfl, rfl, mkJump tgt f1.locals f2.locals hloc hslot, rfl, rfl⟩, rfl, rfl⟩
                          | box pointee =>
                            dsimp
                            cases readBoxFromRef mem true pointee selfPtr with
                            | error _ => rfl
                            | ok b =>
                              dsimp
                              cases selfPtr.allocId with
                              | none => rfl
                              | some aid =>
                                dsimp
                                cases dropGlueV2 mem (.box pointee) (.boxPtr b.ptr b.len) with
                                | error _ => rfl
                                | ok mem1 =>
                                  dsimp
                                  cases deinitIndirectV2 mem1 (.box pointee) ⟨aid, selfPtr.offsetBytes.toNat⟩ with
                                  | error _ => rfl
                                  | ok mem2 =>
                                    dsimp [jumpToBlock]
                                    exact ⟨⟨_, _, rfl, rfl, mkJump tgt f1.locals f2.locals hloc hslot, rfl, rfl⟩, rfl, rfl⟩
                          | _ => rfl
                        | _ => rfl
                    | indirect mplace =>
                      dsimp
                      cases loadIndirectV2 mem (.ref .mut pt) mplace with
                      | error _ => rfl
                      | ok ov =>
                        cases ov with
                        | none => rfl
                        | some v =>
                          cases v with
                          | ptr selfPtr =>
                            cases pt with
                            | vec elem =>
                              dsimp
                              cases readVecFromRef mem true elem selfPtr with
                              | error _ => rfl
                              | ok vv =>
                                dsimp
                                cases selfPtr.allocId with
                                | none => rfl
                                | some aid =>
                                  dsimp
                                  cases dropGlueV2 mem (.vec elem) vv.toVal with
                                  | error _ => rfl
                                  | ok mem1 =>
                                    dsimp
                                    cases deinitIndirectV2 mem1 (.vec elem) ⟨aid, selfPtr.offsetBytes.toNat⟩ with
                                    | error _ => rfl
                                    | ok mem2 =>
                                      dsimp [jumpToBlock]
                                      exact ⟨⟨_, _, rfl, rfl, mkJump tgt f1.locals f2.locals hloc hslot, rfl, rfl⟩, rfl, rfl⟩
                            | box pointee =>
                              dsimp
                              cases readBoxFromRef mem true pointee selfPtr with
                              | error _ => rfl
                              | ok b =>
                                dsimp
                                cases selfPtr.allocId with
                                | none => rfl
                                | some aid =>
                                  dsimp
                                  cases dropGlueV2 mem (.box pointee) (.boxPtr b.ptr b.len) with
                                  | error _ => rfl
                                  | ok mem1 =>
                                    dsimp
                                    cases deinitIndirectV2 mem1 (.box pointee) ⟨aid, selfPtr.offsetBytes.toNat⟩ with
                                    | error _ => rfl
                                    | ok mem2 =>
                                      dsimp [jumpToBlock]
                                      exact ⟨⟨_, _, rfl, rfl, mkJump tgt f1.locals f2.locals hloc hslot, rfl, rfl⟩, rfl, rfl⟩
                            | _ => rfl
                          | _ => rfl
              | _ => rfl
        | cons e2 r2 =>
          dsimp [List.map, remapProjElem]
          cases hd1 : dropProjectedV2 body.locals f1.locals mem place with
          | error _ =>
            cases hd2 : dropProjectedV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapPlace k place) with
            | error _ => rw [hd1, hd2] at hd_all; exact hd_all
            | ok _ => rw [hd1, hd2] at hd_all; exact False.elim hd_all
          | ok w1 =>
            cases hd2 : dropProjectedV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapPlace k place) with
            | error _ => rw [hd1, hd2] at hd_all; exact False.elim hd_all
            | ok w2 =>
              rw [hd1, hd2] at hd_all
              cases w1 with | mk l1 m1 =>
              cases w2 with | mk l2 m2 =>
              let ⟨hl, hsl, hm⟩ := hd_all
              subst hl; subst hm
              dsimp [jumpToBlock]
              exact ⟨⟨_, _, rfl, rfl, mkJump tgt l1 (removeAt k l1) rfl hsl, rfl, rfl⟩, rfl, rfl⟩
      | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
        dsimp [List.map, remapProjElem]
        cases hd1 : dropProjectedV2 body.locals f1.locals mem place with
        | error _ =>
          cases hd2 : dropProjectedV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapPlace k place) with
          | error _ => rw [hd1, hd2] at hd_all; exact hd_all
          | ok _ => rw [hd1, hd2] at hd_all; exact False.elim hd_all
        | ok w1 =>
          cases hd2 : dropProjectedV2 (removeAt k body.locals) (removeAt k f1.locals) mem (remapPlace k place) with
          | error _ => rw [hd1, hd2] at hd_all; exact False.elim hd_all
          | ok w2 =>
            rw [hd1, hd2] at hd_all
            cases w1 with | mk l1 m1 =>
            cases w2 with | mk l2 m2 =>
            let ⟨hl, hsl, hm⟩ := hd_all
            subst hl; subst hm
            dsimp [jumpToBlock]
            exact ⟨⟨_, _, rfl, rfl, mkJump tgt l1 (removeAt k l1) rfl hsl, rfl, rfl⟩, rfl, rfl⟩
  | sysrootCall op args dst optTgt unwind =>
    rw [hterm] at hnm
    dsimp [terminatorMentionsLocalV2] at hnm
    cases ha_nm : operandListMentionsLocalV2 k args with
    | true => rw [ha_nm] at hnm; cases hnm
    | false =>
      rw [ha_nm] at hnm
      cases optTgt with
      | none => rfl
      | some tgt =>
        dsimp [remapTerminator]
        have hcta := callTargetAdmitted_caller_compact (callerBody := body)
          (bb := bb) (calleeBody := sysrootNumBody op) (args := args) (dst := dst)
          (target := some tgt) (unwind := unwind) ha_nm hnm
        rw [hterm] at hcta
        dsimp [compactBodyUnitLocal, remapTerminator] at hcta
        have hif : ∀ (b1 b2 : Bool) (e1 e2 : StepResult State TerminalOut),
            b1 = b2 →
            (match e1, e2 with
             | .step s1, .step s2 =>
               (∃ f1' f2', s1.frames = [f1'] ∧ s2.frames = [f2'] ∧
                 FrameSim body bIdx k f1' f2' ∧
                 f1'.retDst? = f1.retDst? ∧ f2'.retDst? = f2.retDst?) ∧
               s1.callerMem = s2.callerMem ∧ s1.mem = s2.mem
             | .done o1, .done o2 => o1 = o2
             | .fault k1, .fault k2 => k1 = k2
             | _, _ => False) →
            (match (if !b1 then StepResult.fault .unsupported else e1),
                   (if !b2 then StepResult.fault .unsupported else e2) with
             | .step s1, .step s2 =>
               (∃ f1' f2', s1.frames = [f1'] ∧ s2.frames = [f2'] ∧
                 FrameSim body bIdx k f1' f2' ∧
                 f1'.retDst? = f1.retDst? ∧ f2'.retDst? = f2.retDst?) ∧
               s1.callerMem = s2.callerMem ∧ s1.mem = s2.mem
             | .done o1, .done o2 => o1 = o2
             | .fault k1, .fault k2 => k1 = k2
             | _, _ => False) := by
          intro b1 b2 e1 e2 hbe he
          subst hbe
          cases b1 with
          | false => rfl
          | true => exact he
        apply hif _ _ _ _ hcta.symm
        rw [← hloc]
        have ha := evalArgOperandsV2_remap args f1.locals mem hslot ha_nm
        cases h1 : evalArgOperandsV2 body.locals f1.locals mem args with
        | error _ =>
          cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
          | error _ => rw [h1, h2] at ha; exact ha
          | ok _ => rw [h1, h2] at ha; exact False.elim ha
        | ok r1 =>
          cases h2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
          | error _ => rw [h1, h2] at ha; exact False.elim ha
          | ok r2 =>
            rw [h1, h2] at ha
            cases r1 with | mk targs1 r1 => cases r1 with | mk l1 m1 =>
            cases r2 with | mk targs2 r2 => cases r2 with | mk l2 m2 =>
            let ⟨htargs, hl1, hsl1, hm1⟩ := ha
            subst htargs; subst hl1; subst hm1
            dsimp
            cases targs1 with
            | cons p1 rest1 =>
              cases rest1 with
              | cons p2 rest2 =>
                cases rest2 with
                | nil =>
                  dsimp
                  cases evalBinOp (sysrootNumBinOp op.kind) p1.2 p2.2 with
                  | error _ => rfl
                  | ok resVal =>
                    dsimp
                    have hw := writePlaceV2_remap (mem := m1) (dstTy := .int op.width op.signed) (val := resVal) hsl1 hnm
                    cases hw1 : writePlaceV2 body.locals l1 m1 dst (.int op.width op.signed) resVal with
                    | error _ =>
                      cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k l1) m1 (remapPlace k dst) (.int op.width op.signed) resVal with
                      | error _ => rw [hw1, hw2] at hw; exact hw
                      | ok _ => rw [hw1, hw2] at hw; exact False.elim hw
                    | ok w1 =>
                      cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k l1) m1 (remapPlace k dst) (.int op.width op.signed) resVal with
                      | error _ => rw [hw1, hw2] at hw; exact False.elim hw
                      | ok w2 =>
                        rw [hw1, hw2] at hw
                        cases w1 with | mk l2a m2a =>
                        cases w2 with | mk l2b m2b =>
                        let ⟨hl2, hsl2, hm2⟩ := hw
                        subst hl2; subst hm2
                        dsimp [jumpToBlock]
                        exact ⟨⟨_, _, rfl, rfl, mkJump tgt l2a (removeAt k l2a) rfl hsl2, rfl, rfl⟩, rfl, rfl⟩
                | cons _ _ => rfl
              | nil => rfl
            | nil => rfl

/-! ## Section 5: Calls, Returns, 3-Step Stuttering, and `evalStepV2` Simulation -/

private theorem ite_true_eq {α : Type} {c : Prop} [inst : Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact False.elim (hn h)

private theorem ite_false_eq {α : Type} {c : Prop} [inst : Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  cases inst with
  | isTrue ht => exact False.elim (h ht)
  | isFalse _ => rfl

theorem callInPlaceArgsV2_remap {locals : List LocalSlot} {k : LocalId}
    {args : List Operand} (hnm : operandListMentionsLocalV2 k args = false) :
    callInPlaceArgsV2 (removeAt k locals) (args.map (remapOperand k)) =
      callInPlaceArgsV2 locals args := by
  dsimp [callInPlaceArgsV2]
  have hmem : ∀ op, op ∈ args → operandMentionsLocalV2 k op = false := by
    induction args with
    | nil => intro _ h; cases h
    | cons a rest ih =>
      intro op hmo
      dsimp [operandListMentionsLocalV2] at hnm
      cases ha : operandMentionsLocalV2 k a with
      | true => rw [ha] at hnm; cases hnm
      | false =>
        rw [ha] at hnm
        cases hmo with
        | head => exact ha
        | tail _ htail => exact ih hnm op htail
  have hhm :
      (args.map (remapOperand k)).any (fun a => match a with | .move _ => true | _ => false) =
      args.any (fun a => match a with | .move _ => true | _ => false) := by
    apply list_any_map_eq
    intro a _
    cases a <;> rfl
  change (args.map (remapOperand k)).any (fun a =>
      match a with
      | .move place => localIsIndirectV2 (removeAt k locals) place.localId
      | .copy place => ((args.map (remapOperand k)).any (fun a => match a with | .move _ => true | _ => false)) &&
          localIsIndirectV2 (removeAt k locals) place.localId
      | .constant _ => false) =
    args.any (fun a =>
      match a with
      | .move place => localIsIndirectV2 locals place.localId
      | .copy place => (args.any (fun a => match a with | .move _ => true | _ => false)) &&
          localIsIndirectV2 locals place.localId
      | .constant _ => false)
  rw [hhm]
  apply list_any_map_eq
  intro op hmo
  have ho := hmem op hmo
  cases op with
  | constant _ => rfl
  | move p =>
    dsimp [remapOperand, remapPlace]
    exact localIsIndirectV2_remap (place_localId_ne ho)
  | copy p =>
    dsimp [remapOperand, remapPlace]
    exact congrArg (_ && ·) (localIsIndirectV2_remap (place_localId_ne ho))

theorem calleeFrame_sim {body calleeBody : Body} {bIdx callee : DefId} {k : LocalId}
    {argVals : List Val} {dst1 dst2 : Place} {target : Option BasicBlockId}
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (heq_or_ne : (callee = bIdx ∧ calleeBody = body) ∨ callee ≠ bIdx) :
    let calleeBody2 := if callee = bIdx then compactBodyUnitLocal body k else calleeBody
    FrameSim body bIdx k
      { defId := callee, blockIdx := 0, stmtIdx := 0,
        locals := initLocalsLoop calleeBody argVals 0 calleeBody.locals,
        retDst? := some dst1, retTarget? := target }
      { defId := callee, blockIdx := 0, stmtIdx := 0,
        locals := initLocalsLoop calleeBody2 argVals 0 calleeBody2.locals,
        retDst? := some dst2, retTarget? := target } := by
  let ⟨harg_lt, hty, _⟩ := isolation_parts hiso
  cases heq_or_ne with
  | inl hc =>
    let ⟨hce, hcb⟩ := hc
    subst hce; subst calleeBody
    dsimp
    rw [ite_true_eq rfl]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    dsimp [Option.isNone]
    rw [Nat.beq_refl]
    have hloc_rem :
        removeAt k (initLocalsLoop body argVals 0 body.locals) =
          initLocalsLoop (compactBodyUnitLocal body k) argVals 0
            (compactBodyUnitLocal body k).locals := by
      have h := (initLocalsLoop_removeAt body k argVals hiso hnt 0 body.locals
        (fun i _ hne => hasStorageAnnotation_compact_ne hiso hnt hne)).1 (Nat.zero_le k)
      rw [Nat.sub_zero] at h
      exact h
    have hslot_k : UnitSlotInv body k (initLocalsLoop body argVals 0 body.locals) := by
      have h := initLocalsLoop_getElem?_k body k argVals harg_lt 0 body.locals
        (Nat.zero_le k) (by rw [Nat.sub_zero]; exact hty)
      rw [Nat.sub_zero] at h
      exact h
    refine ⟨hloc_rem, hslot_k, ?_⟩
    cases MirSemantics.getElem? body.basicBlocks 0 with
    | none => rfl
    | some bb0 => exact StmtCursorSim.zero bb0.statements
  | inr hne =>
    dsimp
    rw [ite_false_eq hne]
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    dsimp [Option.isNone]
    rw [(nat_beq_false_iff callee bIdx).mpr hne]
    exact ⟨rfl, rfl⟩

theorem enterCalleeV2_sim {p : Program} {bIdx callee : DefId} {body calleeBody : Body}
    {k : LocalId} {f1 f2 : FrameState} {callers1 callers2 : List FrameState}
    {callerMem : CallerMemory} {typedArgs : List (MirTy × Val)}
    {locals1 locals2 : List LocalSlot} {mem1 : MemoryState}
    {dst1 dst2 : Place} {target : Option BasicBlockId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hcb : MirSemantics.getElem? p.bodies callee = some calleeBody)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hstk : StackSimV2 body bIdx k ({ f1 with locals := locals1 } :: callers1)
                                   ({ f2 with locals := locals2 } :: callers2))
    (hret : RetDstSimV2 body bIdx k { f1 with locals := locals1 } { f2 with locals := locals2 }
              { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                retDst? := some dst1, retTarget? := target }
              { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                retDst? := some dst2, retTarget? := target }) :
    let calleeBody2 := if callee = bIdx then compactBodyUnitLocal body k else calleeBody
    StepResSimV2 body bIdx k
      (enterCalleeV2 f1 callers1 callerMem callee calleeBody typedArgs locals1 mem1 dst1 target)
      (enterCalleeV2 f2 callers2 callerMem callee calleeBody2 typedArgs locals2 mem1 dst2 target) := by
  dsimp [StepResSimV2, enterCalleeV2]
  cases nat_eq_or_ne callee bIdx with
  | inl heq =>
    subst heq
    have hbbeq : calleeBody = body := by rw [hb] at hcb; injection hcb with e; exact e.symm
    subst calleeBody
    rw [ite_true_eq rfl]
    let ⟨_, _, _, _, _, _, _, hparams⟩ := callee_sig_preserved hiso
    rw [hparams]
    cases (!typedArgsMatchV2 typedArgs ((body.locals.drop 1).take body.argumentCount) ||
        !checkArgsMatchV2 (argValues typedArgs) ((body.locals.drop 1).take body.argumentCount)) with
    | true => rfl
    | false =>
      dsimp
      cases (!refsValidInMemList mem1 ((body.locals.drop 1).take body.argumentCount) (argValues typedArgs) ||
          !spansPairwiseDisjoint (refAccessSpansList ((body.locals.drop 1).take body.argumentCount) (argValues typedArgs))) with
      | true => rfl
      | false =>
        dsimp
        refine ⟨?_, rfl, rfl⟩
        have hcf := calleeFrame_sim (body := body) (calleeBody := body) (bIdx := callee)
          (callee := callee) (argVals := argValues typedArgs) (dst1 := dst1) (dst2 := dst2)
          (target := target) hiso hnt (Or.inl ⟨rfl, rfl⟩)
        dsimp at hcf
        rw [ite_true_eq rfl] at hcf
        exact StackSimV2.cons hcf hret hstk
  | inr hne =>
    rw [ite_false_eq hne]
    cases (!typedArgsMatchV2 typedArgs ((calleeBody.locals.drop 1).take calleeBody.argumentCount) ||
        !checkArgsMatchV2 (argValues typedArgs) ((calleeBody.locals.drop 1).take calleeBody.argumentCount)) with
    | true => rfl
    | false =>
      dsimp
      cases (!refsValidInMemList mem1 ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (argValues typedArgs) ||
          !spansPairwiseDisjoint (refAccessSpansList ((calleeBody.locals.drop 1).take calleeBody.argumentCount) (argValues typedArgs))) with
      | true => rfl
      | false =>
        dsimp
        refine ⟨?_, rfl, rfl⟩
        have hcf := calleeFrame_sim (body := body) (calleeBody := calleeBody) (bIdx := bIdx)
          (callee := callee) (argVals := argValues typedArgs) (dst1 := dst1) (dst2 := dst2)
          (target := target) hiso hnt (Or.inr hne)
        dsimp at hcf
        rw [ite_false_eq hne] at hcf
        exact StackSimV2.cons hcf hret hstk

theorem evalCallV2_sim_compacted {p : Program} {bIdx callee : DefId} {body : Body}
    {k : LocalId} {f1 f2 : FrameState} {callers1 callers2 : List FrameState}
    {mem : MemoryState} {callerMem : CallerMemory} {bb : BasicBlock}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId} {unwind : UnwindAction}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hdef1 : f1.defId = bIdx) (hdef2 : f2.defId = bIdx)
    (hsys1 : f1.sysrootOp? = none) (hsys2 : f2.sysrootOp? = none)
    (hblk : f1.blockIdx = f2.blockIdx)
    (hrt : f1.retTarget? = f2.retTarget?)
    (hloc : removeAt k f1.locals = f2.locals)
    (hslot : UnitSlotInv body k f1.locals)
    (hbb : MirSemantics.getElem? body.basicBlocks f1.blockIdx = some bb)
    (hcur : StmtCursorSim k bb.statements f1.stmtIdx f2.stmtIdx)
    (hst1 : f1.stmtIdx = bb.statements.length)
    (hst2 : f2.stmtIdx = (elideUnitMarkerTriples k bb.statements).length)
    (hstk : StackSimV2 body bIdx k (f1 :: callers1) (f2 :: callers2))
    (ha_nm : operandListMentionsLocalV2 k args = false)
    (hd_nm : placeMentionsLocalV2 k dst = false) :
    StepResSimV2 body bIdx k
      (evalCallV2 p body f1 callers1 mem callerMem callee args dst target unwind)
      (evalCallV2 (compactProgUnitLocal p bIdx k) (compactBodyUnitLocal body k) f2 callers2
        mem callerMem callee (args.map (remapOperand k)) (remapPlace k dst) target unwind) := by
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  have hdne : dst.localId ≠ k := place_localId_ne hd_nm
  have hp'_bodies : (compactProgUnitLocal p bIdx k).bodies =
      replaceAt bIdx (compactBodyUnitLocal body k) p.bodies := by
    dsimp [compactProgUnitLocal]; rw [hb]
  dsimp [StepResSimV2, evalCallV2]
  cases target with
  | none => rfl
  | some tgt =>
    cases unwind with
    | cleanup _ => rfl
    | continue_ | unreachable | terminate =>
      rw [moveDefinitelyDisjoint_remap ha_nm hd_nm, ← hloc,
          callInPlaceArgsV2_remap ha_nm, remapPlace_localId,
          localIsIndirectV2_remap hdne]
      cases (!moveDefinitelyDisjoint args dst) with
      | true => rfl
      | false =>
        dsimp
        cases callInPlaceArgsV2 f1.locals args with
        | true => rfl
        | false =>
          dsimp
          cases localIsIndirectV2 f1.locals dst.localId with
          | true => rfl
          | false =>
            dsimp [compactBodyUnitLocal]
            rw [getElem?_removeAt_remap body.locals k dst.localId hdne, hp'_bodies]
            cases MirSemantics.getElem? body.locals dst.localId with
            | none => rfl
            | some dstTy =>
              have hcallee_body :
                  match MirSemantics.getElem? p.bodies callee,
                        MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                  | some cb1, some cb2 =>
                    (callee = bIdx ∧ cb1 = body ∧ cb2 = compactBodyUnitLocal body k) ∨
                    (callee ≠ bIdx ∧ cb2 = cb1)
                  | none, none => True
                  | _, _ => False := by
                cases nat_eq_or_ne callee bIdx with
                | inl heq =>
                  rw [heq, hb, getElem?_replaceAt_eq p.bodies bIdx _ hb_lt]
                  exact Or.inl ⟨rfl, rfl, rfl⟩
                | inr hne =>
                  rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
                  cases MirSemantics.getElem? p.bodies callee with
                  | none => exact True.intro
                  | some cb => exact Or.inr ⟨hne, rfl⟩
              cases hcb1 : MirSemantics.getElem? p.bodies callee with
              | none =>
                cases hcb2 : MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                | none => rfl
                | some _ => rw [hcb1, hcb2] at hcallee_body; exact False.elim hcallee_body
              | some cb1 =>
                cases hcb2 : MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                | none => rw [hcb1, hcb2] at hcallee_body; exact False.elim hcallee_body
                | some cb2 =>
                  rw [hcb1, hcb2] at hcallee_body
                  dsimp
                  have hadm_eq : bodyCallAdmittedV2 cb2 = bodyCallAdmittedV2 cb1 := by
                    cases hcallee_body with
                    | inl hc => let ⟨_, h1, h2⟩ := hc; subst h1; subst h2; exact bodyCallAdmittedV2_compact hiso hnt
                    | inr hc => rw [hc.2]
                  have hret0_eq : MirSemantics.getElem? cb2.locals 0 = MirSemantics.getElem? cb1.locals 0 := by
                    cases hcallee_body with
                    | inl hc =>
                      let ⟨_, h1, h2⟩ := hc; subst h1; subst h2
                      let ⟨_, _, _, _, _, _, hr0, _⟩ := callee_sig_preserved hiso
                      exact hr0
                    | inr hc => rw [hc.2]
                  have hparams_eq :
                      (cb2.locals.drop 1).take cb2.argumentCount =
                      (cb1.locals.drop 1).take cb1.argumentCount := by
                    cases hcallee_body with
                    | inl hc =>
                      let ⟨_, h1, h2⟩ := hc; subst h1; subst h2
                      let ⟨_, _, _, _, _, _, _, hp⟩ := callee_sig_preserved hiso
                      exact hp
                    | inr hc => rw [hc.2]
                  rw [hadm_eq, hret0_eq, hparams_eq]
                  cases (!bodyCallAdmittedV2 cb1) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases MirSemantics.getElem? cb1.locals 0 with
                    | none => rfl
                    | some retTy =>
                      dsimp
                      cases (!MirTy.beq retTy dstTy) with
                      | true => rfl
                      | false =>
                        dsimp
                        have ha := evalArgOperandsV2_remap args f1.locals mem hslot ha_nm
                        cases ha1 : evalArgOperandsV2 body.locals f1.locals mem args with
                        | error _ =>
                          cases ha2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                          | error _ => rw [ha1, ha2] at ha; exact ha
                          | ok _ => rw [ha1, ha2] at ha; exact False.elim ha
                        | ok r1 =>
                          cases ha2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                          | error _ => rw [ha1, ha2] at ha; exact False.elim ha
                          | ok r2 =>
                            rw [ha1, ha2] at ha
                            cases r1 with | mk targs1 r1 => cases r1 with | mk l1 m1 =>
                            cases r2 with | mk targs2 r2 => cases r2 with | mk l2 m2 =>
                            let ⟨htargs, hl1, hsl1, hm1⟩ := ha
                            subst htargs; subst hl1; subst hm1
                            dsimp
                            rw [getElem?_removeAt_remap l1 k dst.localId hdne]
                            cases MirSemantics.getElem? l1 dst.localId with
                            | none => rfl
                            | some dslot =>
                              cases dslot with
                              | dead => rfl
                              | immediate _ | indirect _ | partialTuple _ =>
                                cases (!typedArgsMatchV2 targs1 ((cb1.locals.drop 1).take cb1.argumentCount) ||
                                    !checkArgsMatchV2 (argValues targs1) ((cb1.locals.drop 1).take cb1.argumentCount)) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  cases (!refsValidInMemList m1 ((cb1.locals.drop 1).take cb1.argumentCount) (argValues targs1) ||
                                      !spansPairwiseDisjoint (valueAccessSpansList m1 ((cb1.locals.drop 1).take cb1.argumentCount) (argValues targs1))) with
                                  | true => rfl
                                  | false =>
                                    dsimp
                                    refine ⟨?_, rfl, rfl⟩
                                    have hcaller_fs : FrameSim body bIdx k { f1 with locals := l1 } { f2 with locals := removeAt k l1 } := by
                                      refine ⟨by rw [hdef1, hdef2], hblk, by rw [hsys1, hsys2], hrt, ?_⟩
                                      dsimp [Option.isNone]; rw [hsys1, hdef1, Nat.beq_refl]
                                      refine ⟨rfl, hsl1, ?_⟩
                                      rw [hbb]
                                      exact hcur
                                    have hcaller_stk : StackSimV2 body bIdx k ({ f1 with locals := l1 } :: callers1)
                                        ({ f2 with locals := removeAt k l1 } :: callers2) :=
                                      stackSimV2_replace_head hstk hcaller_fs rfl rfl
                                    have hret_sim : RetDstSimV2 body bIdx k
                                        { f1 with locals := l1 } { f2 with locals := removeAt k l1 }
                                        { defId := callee, blockIdx := 0, stmtIdx := 0,
                                          locals := initLocalsLoop cb1 (argValues targs1) 0 cb1.locals,
                                          retDst? := some dst, retTarget? := some tgt }
                                        { defId := callee, blockIdx := 0, stmtIdx := 0,
                                          locals := initLocalsLoop cb2 (argValues targs1) 0 cb2.locals,
                                          retDst? := some (remapPlace k dst), retTarget? := some tgt } := by
                                      dsimp [RetDstSimV2, Option.isNone]
                                      rw [hsys1, hdef1, Nat.beq_refl]
                                      refine ⟨⟨rfl, hd_nm⟩, ?_⟩
                                      rw [hbb]
                                      exact ⟨hst1, hst2⟩
                                    have hcf : FrameSim body bIdx k
                                        { defId := callee, blockIdx := 0, stmtIdx := 0,
                                          locals := initLocalsLoop cb1 (argValues targs1) 0 cb1.locals,
                                          retDst? := some dst, retTarget? := some tgt }
                                        { defId := callee, blockIdx := 0, stmtIdx := 0,
                                          locals := initLocalsLoop cb2 (argValues targs1) 0 cb2.locals,
                                          retDst? := some (remapPlace k dst), retTarget? := some tgt } := by
                                      cases hcallee_body with
                                      | inl hc =>
                                        let ⟨hce, h1, h2⟩ := hc
                                        subst hce; subst cb1; subst cb2
                                        have h0 := calleeFrame_sim (body := body) (calleeBody := body)
                                          (bIdx := callee) (callee := callee) (argVals := argValues targs1)
                                          (dst1 := dst) (dst2 := remapPlace k dst) (target := some tgt)
                                          hiso hnt (Or.inl ⟨rfl, rfl⟩)
                                        dsimp at h0; rw [ite_true_eq rfl] at h0; exact h0
                                      | inr hc =>
                                        let ⟨hne, h2⟩ := hc
                                        subst cb2
                                        have h0 := calleeFrame_sim (body := body) (calleeBody := cb1)
                                          (bIdx := bIdx) (callee := callee) (argVals := argValues targs1)
                                          (dst1 := dst) (dst2 := remapPlace k dst) (target := some tgt)
                                          hiso hnt (Or.inr hne)
                                        dsimp at h0; rw [ite_false_eq hne] at h0; exact h0
                                    exact StackSimV2.cons hcf hret_sim hcaller_stk

theorem evalCallV2_sim_other {p : Program} {bIdx callee : DefId} {body fbody : Body}
    {k : LocalId} {f1 f2 : FrameState} {callers1 callers2 : List FrameState}
    {mem : MemoryState} {callerMem : CallerMemory}
    {args : List Operand} {dst : Place} {target : Option BasicBlockId} {unwind : UnwindAction}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hnot_b : (f1.sysrootOp?.isNone && Nat.beq f1.defId bIdx) = false)
    (hf : FrameSim body bIdx k f1 f2)
    (hstk : StackSimV2 body bIdx k (f1 :: callers1) (f2 :: callers2)) :
    StepResSimV2 body bIdx k
      (evalCallV2 p fbody f1 callers1 mem callerMem callee args dst target unwind)
      (evalCallV2 (compactProgUnitLocal p bIdx k) fbody f2 callers2
        mem callerMem callee args dst target unwind) := by
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  let ⟨hdef, hblk, hsys, hrt, hbody⟩ := hf
  rw [hnot_b] at hbody
  let ⟨hloc_eq, hst_eq⟩ := hbody
  have hp'_bodies : (compactProgUnitLocal p bIdx k).bodies =
      replaceAt bIdx (compactBodyUnitLocal body k) p.bodies := by
    dsimp [compactProgUnitLocal]; rw [hb]
  dsimp [StepResSimV2, evalCallV2]
  cases target with
  | none => rfl
  | some tgt =>
    cases unwind with
    | cleanup _ => rfl
    | continue_ | unreachable | terminate =>
      rw [← hloc_eq]
      cases (!moveDefinitelyDisjoint args dst) with
      | true => rfl
      | false =>
        dsimp
        cases callInPlaceArgsV2 f1.locals args with
        | true => rfl
        | false =>
          dsimp
          cases localIsIndirectV2 f1.locals dst.localId with
          | true => rfl
          | false =>
            dsimp
            rw [hp'_bodies]
            cases MirSemantics.getElem? fbody.locals dst.localId with
            | none => rfl
            | some dstTy =>
              have hcallee_body :
                  match MirSemantics.getElem? p.bodies callee,
                        MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                  | some cb1, some cb2 =>
                    (callee = bIdx ∧ cb1 = body ∧ cb2 = compactBodyUnitLocal body k) ∨
                    (callee ≠ bIdx ∧ cb2 = cb1)
                  | none, none => True
                  | _, _ => False := by
                cases nat_eq_or_ne callee bIdx with
                | inl heq =>
                  rw [heq, hb, getElem?_replaceAt_eq p.bodies bIdx _ hb_lt]
                  exact Or.inl ⟨rfl, rfl, rfl⟩
                | inr hne =>
                  rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
                  cases MirSemantics.getElem? p.bodies callee with
                  | none => exact True.intro
                  | some cb => exact Or.inr ⟨hne, rfl⟩
              cases hcb1 : MirSemantics.getElem? p.bodies callee with
              | none =>
                cases hcb2 : MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                | none => rfl
                | some _ => rw [hcb1, hcb2] at hcallee_body; exact False.elim hcallee_body
              | some cb1 =>
                cases hcb2 : MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                | none => rw [hcb1, hcb2] at hcallee_body; exact False.elim hcallee_body
                | some cb2 =>
                  rw [hcb1, hcb2] at hcallee_body
                  dsimp
                  have hadm_eq : bodyCallAdmittedV2 cb2 = bodyCallAdmittedV2 cb1 := by
                    cases hcallee_body with
                    | inl hc => let ⟨_, h1, h2⟩ := hc; subst h1; subst h2; exact bodyCallAdmittedV2_compact hiso hnt
                    | inr hc => rw [hc.2]
                  have hret0_eq : MirSemantics.getElem? cb2.locals 0 = MirSemantics.getElem? cb1.locals 0 := by
                    cases hcallee_body with
                    | inl hc =>
                      let ⟨_, h1, h2⟩ := hc; subst h1; subst h2
                      let ⟨_, _, _, _, _, _, hr0, _⟩ := callee_sig_preserved hiso
                      exact hr0
                    | inr hc => rw [hc.2]
                  have hparams_eq :
                      (cb2.locals.drop 1).take cb2.argumentCount =
                      (cb1.locals.drop 1).take cb1.argumentCount := by
                    cases hcallee_body with
                    | inl hc =>
                      let ⟨_, h1, h2⟩ := hc; subst h1; subst h2
                      let ⟨_, _, _, _, _, _, _, hp⟩ := callee_sig_preserved hiso
                      exact hp
                    | inr hc => rw [hc.2]
                  rw [hadm_eq, hret0_eq, hparams_eq]
                  cases (!bodyCallAdmittedV2 cb1) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases MirSemantics.getElem? cb1.locals 0 with
                    | none => rfl
                    | some retTy =>
                      dsimp
                      cases (!MirTy.beq retTy dstTy) with
                      | true => rfl
                      | false =>
                        dsimp
                        cases evalArgOperandsV2 fbody.locals f1.locals mem args with
                        | error _ => rfl
                        | ok res =>
                          cases res with | mk targs res => cases res with | mk l1 m1 =>
                          dsimp
                          cases MirSemantics.getElem? l1 dst.localId with
                          | none => rfl
                          | some dslot =>
                            cases dslot with
                            | dead => rfl
                            | immediate _ | indirect _ | partialTuple _ =>
                              cases (!typedArgsMatchV2 targs ((cb1.locals.drop 1).take cb1.argumentCount) ||
                                  !checkArgsMatchV2 (argValues targs) ((cb1.locals.drop 1).take cb1.argumentCount)) with
                              | true => rfl
                              | false =>
                                dsimp
                                cases (!refsValidInMemList m1 ((cb1.locals.drop 1).take cb1.argumentCount) (argValues targs) ||
                                    !spansPairwiseDisjoint (valueAccessSpansList m1 ((cb1.locals.drop 1).take cb1.argumentCount) (argValues targs))) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  refine ⟨?_, rfl, rfl⟩
                                  have hcaller_fs : FrameSim body bIdx k { f1 with locals := l1 } { f2 with locals := l1 } := by
                                    refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                                    rw [hnot_b]
                                    exact ⟨rfl, hst_eq⟩
                                  have hcaller_stk : StackSimV2 body bIdx k ({ f1 with locals := l1 } :: callers1)
                                      ({ f2 with locals := l1 } :: callers2) :=
                                    stackSimV2_replace_head hstk hcaller_fs rfl rfl
                                  have hret_sim : RetDstSimV2 body bIdx k
                                      { f1 with locals := l1 } { f2 with locals := l1 }
                                      { defId := callee, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop cb1 (argValues targs) 0 cb1.locals,
                                        retDst? := some dst, retTarget? := some tgt }
                                      { defId := callee, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop cb2 (argValues targs) 0 cb2.locals,
                                        retDst? := some dst, retTarget? := some tgt } := by
                                    dsimp [RetDstSimV2]
                                    rw [hnot_b]; rfl
                                  have hcf : FrameSim body bIdx k
                                      { defId := callee, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop cb1 (argValues targs) 0 cb1.locals,
                                        retDst? := some dst, retTarget? := some tgt }
                                      { defId := callee, blockIdx := 0, stmtIdx := 0,
                                        locals := initLocalsLoop cb2 (argValues targs) 0 cb2.locals,
                                        retDst? := some dst, retTarget? := some tgt } := by
                                    cases hcallee_body with
                                    | inl hc =>
                                      let ⟨hce, h1, h2⟩ := hc
                                      subst hce; subst cb1; subst cb2
                                      have h0 := calleeFrame_sim (body := body) (calleeBody := body)
                                        (bIdx := callee) (callee := callee) (argVals := argValues targs)
                                        (dst1 := dst) (dst2 := dst) (target := some tgt)
                                        hiso hnt (Or.inl ⟨rfl, rfl⟩)
                                      dsimp at h0; rw [ite_true_eq rfl] at h0; exact h0
                                    | inr hc =>
                                      let ⟨hne, h2⟩ := hc
                                      subst cb2
                                      have h0 := calleeFrame_sim (body := body) (calleeBody := cb1)
                                        (bIdx := bIdx) (callee := callee) (argVals := argValues targs)
                                        (dst1 := dst) (dst2 := dst) (target := some tgt)
                                        hiso hnt (Or.inr hne)
                                      dsimp at h0; rw [ite_false_eq hne] at h0; exact h0
                                  exact StackSimV2.cons hcf hret_sim hcaller_stk

theorem evalCallViaV2_sim_compacted {p : Program} {bIdx callee : DefId} {body : Body}
    {k : LocalId} {f1 f2 : FrameState} {callers1 callers2 : List FrameState}
    {mem : MemoryState} {callerMem : CallerMemory} {bb : BasicBlock}
    {via : CallVia} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {unwind : UnwindAction}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hdef1 : f1.defId = bIdx) (hdef2 : f2.defId = bIdx)
    (hsys1 : f1.sysrootOp? = none) (hsys2 : f2.sysrootOp? = none)
    (hblk : f1.blockIdx = f2.blockIdx)
    (hrt : f1.retTarget? = f2.retTarget?)
    (hloc : removeAt k f1.locals = f2.locals)
    (hslot : UnitSlotInv body k f1.locals)
    (hbb : MirSemantics.getElem? body.basicBlocks f1.blockIdx = some bb)
    (hcur : StmtCursorSim k bb.statements f1.stmtIdx f2.stmtIdx)
    (hst1 : f1.stmtIdx = bb.statements.length)
    (hst2 : f2.stmtIdx = (elideUnitMarkerTriples k bb.statements).length)
    (hstk : StackSimV2 body bIdx k (f1 :: callers1) (f2 :: callers2))
    (ha_nm : operandListMentionsLocalV2 k args = false)
    (hd_nm : placeMentionsLocalV2 k dst = false) :
    StepResSimV2 body bIdx k
      (evalCallViaV2 p body f1 callers1 mem callerMem via callee args dst target unwind)
      (evalCallViaV2 (compactProgUnitLocal p bIdx k) (compactBodyUnitLocal body k) f2 callers2
        mem callerMem via callee (args.map (remapOperand k)) (remapPlace k dst) target unwind) := by
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  have hdne : dst.localId ≠ k := place_localId_ne hd_nm
  have hp'_bodies : (compactProgUnitLocal p bIdx k).bodies =
      replaceAt bIdx (compactBodyUnitLocal body k) p.bodies := by
    dsimp [compactProgUnitLocal]; rw [hb]
  dsimp [StepResSimV2, evalCallViaV2]
  cases target with
  | none => rfl
  | some tgt =>
    cases unwind with
    | cleanup _ => rfl
    | continue_ | unreachable | terminate =>
      rw [moveDefinitelyDisjoint_remap ha_nm hd_nm, ← hloc,
          callInPlaceArgsV2_remap ha_nm, remapPlace_localId,
          localIsIndirectV2_remap hdne]
      cases (!(moveDefinitelyDisjoint args dst)) with
      | true => rfl
      | false =>
        dsimp
        cases callInPlaceArgsV2 f1.locals args with
        | true => rfl
        | false =>
          dsimp
          cases localIsIndirectV2 f1.locals dst.localId with
          | true => rfl
          | false =>
            dsimp [compactBodyUnitLocal]
            rw [getElem?_removeAt_remap body.locals k dst.localId hdne, hp'_bodies]
            cases MirSemantics.getElem? body.locals dst.localId with
            | none => rfl
            | some dstTy =>
              have hcallee_body :
                  match MirSemantics.getElem? p.bodies callee,
                        MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                  | some cb1, some cb2 =>
                    (callee = bIdx ∧ cb1 = body ∧ cb2 = compactBodyUnitLocal body k) ∨
                    (callee ≠ bIdx ∧ cb2 = cb1)
                  | none, none => True
                  | _, _ => False := by
                cases nat_eq_or_ne callee bIdx with
                | inl heq =>
                  rw [heq, hb, getElem?_replaceAt_eq p.bodies bIdx _ hb_lt]
                  exact Or.inl ⟨rfl, rfl, rfl⟩
                | inr hne =>
                  rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
                  cases MirSemantics.getElem? p.bodies callee with
                  | none => exact True.intro
                  | some cb => exact Or.inr ⟨hne, rfl⟩
              cases hcb1 : MirSemantics.getElem? p.bodies callee with
              | none =>
                cases hcb2 : MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                | none => rfl
                | some _ => rw [hcb1, hcb2] at hcallee_body; exact False.elim hcallee_body
              | some cb1 =>
                cases hcb2 : MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                | none => rw [hcb1, hcb2] at hcallee_body; exact False.elim hcallee_body
                | some cb2 =>
                  rw [hcb1, hcb2] at hcallee_body
                  dsimp
                  have hcb2_eq : cb2 = if callee = bIdx then compactBodyUnitLocal body k else cb1 := by
                    cases hcallee_body with
                    | inl hc => let ⟨hce, h1, h2⟩ := hc; subst hce; subst h1; subst h2; rw [ite_true_eq rfl]
                    | inr hc => let ⟨hne, h2⟩ := hc; subst h2; rw [ite_false_eq hne]
                  have hadm_eq : bodyCallAdmittedV2 cb2 = bodyCallAdmittedV2 cb1 := by
                    cases hcallee_body with
                    | inl hc => let ⟨_, h1, h2⟩ := hc; subst h1; subst h2; exact bodyCallAdmittedV2_compact hiso hnt
                    | inr hc => rw [hc.2]
                  have hret0_eq : MirSemantics.getElem? cb2.locals 0 = MirSemantics.getElem? cb1.locals 0 := by
                    cases hcallee_body with
                    | inl hc =>
                      let ⟨_, h1, h2⟩ := hc; subst h1; subst h2
                      let ⟨_, _, _, _, _, _, hr0, _⟩ := callee_sig_preserved hiso
                      exact hr0
                    | inr hc => rw [hc.2]
                  rw [hadm_eq, hret0_eq]
                  cases (!bodyCallAdmittedV2 cb1) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases MirSemantics.getElem? cb1.locals 0 with
                    | none => rfl
                    | some retTy =>
                      dsimp
                      cases via with
                      | refPartialEq _ =>
                        rw [list_length_map]
                        cases (!MirTy.beq retTy .bool || !MirTy.beq dstTy .bool || !Nat.beq args.length 2) with
                        | true => rfl
                        | false =>
                          dsimp
                          have ha := evalArgOperandsV2_remap args f1.locals mem hslot ha_nm
                          cases ha1 : evalArgOperandsV2 body.locals f1.locals mem args with
                          | error _ =>
                            cases ha2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                            | error _ => rw [ha1, ha2] at ha; exact ha
                            | ok _ => rw [ha1, ha2] at ha; exact False.elim ha
                          | ok r1 =>
                            cases ha2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                            | error _ => rw [ha1, ha2] at ha; exact False.elim ha
                            | ok r2 =>
                              rw [ha1, ha2] at ha
                              cases r1 with | mk oa1 r1 => cases r1 with | mk l1 m1 =>
                              cases r2 with | mk oa2 r2 => cases r2 with | mk l2 m2 =>
                              let ⟨hoa, hl1, hsl1, hm1⟩ := ha
                              subst hoa; subst hl1; subst hm1
                              dsimp
                              rw [getElem?_removeAt_remap l1 k dst.localId hdne]
                              cases MirSemantics.getElem? l1 dst.localId with
                              | none => rfl
                              | some dslot =>
                                cases dslot with
                                | dead => rfl
                                | immediate _ | indirect _ | partialTuple _ =>
                                  cases (!refsValidInMemList m1 (argTypes oa1) (argValues oa1) ||
                                      !spansPairwiseDisjoint (refAccessSpansList (argTypes oa1) (argValues oa1))) with
                                  | true => rfl
                                  | false =>
                                    dsimp
                                    cases derefSharedRefArgsV2 m1 oa1 with
                                    | error _ => rfl
                                    | ok typedArgs =>
                                      dsimp
                                      rw [hcb2_eq]
                                      have hcaller_fs : FrameSim body bIdx k { f1 with locals := l1 } { f2 with locals := removeAt k l1 } := by
                                        refine ⟨by rw [hdef1, hdef2], hblk, by rw [hsys1, hsys2], hrt, ?_⟩
                                        dsimp [Option.isNone]; rw [hsys1, hdef1, Nat.beq_refl]
                                        refine ⟨rfl, hsl1, ?_⟩
                                        rw [hbb]
                                        exact hcur
                                      have hcaller_stk := stackSimV2_replace_head hstk hcaller_fs rfl rfl
                                      have hret_sim : RetDstSimV2 body bIdx k
                                          { f1 with locals := l1 } { f2 with locals := removeAt k l1 }
                                          { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                            retDst? := some dst, retTarget? := some tgt }
                                          { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                            retDst? := some (remapPlace k dst), retTarget? := some tgt } := by
                                        dsimp [RetDstSimV2, Option.isNone]
                                        rw [hsys1, hdef1, Nat.beq_refl]
                                        refine ⟨⟨rfl, hd_nm⟩, ?_⟩
                                        rw [hbb]; exact ⟨hst1, hst2⟩
                                      exact enterCalleeV2_sim hb hcb1 hiso hnt hcaller_stk hret_sim
                      | boxClone pointee =>
                        dsimp
                        cases (!MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
                            isUnsizedTy pointee || !isOwnedDataTyV2 pointee) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases layoutOfTyV2 pointee with
                          | none => rfl
                          | some lay =>
                            have ha := evalArgOperandsV2_remap args f1.locals mem hslot ha_nm
                            cases ha1 : evalArgOperandsV2 body.locals f1.locals mem args with
                            | error _ =>
                              cases ha2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                              | error _ => rw [ha1, ha2] at ha; exact ha
                              | ok _ => rw [ha1, ha2] at ha; exact False.elim ha
                            | ok r1 =>
                              cases ha2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                              | error _ => rw [ha1, ha2] at ha; exact False.elim ha
                              | ok r2 =>
                                rw [ha1, ha2] at ha
                                cases r1 with | mk oa1 r1 => cases r1 with | mk l1 m1 =>
                                cases r2 with | mk oa2 r2 => cases r2 with | mk l2 m2 =>
                                let ⟨hoa, hl1, hsl1, hm1⟩ := ha
                                subst hoa; subst hl1; subst hm1
                                dsimp
                                rw [getElem?_removeAt_remap l1 k dst.localId hdne]
                                cases MirSemantics.getElem? l1 dst.localId with
                                | none => rfl
                                | some dslot =>
                                  cases dslot with
                                  | dead => rfl
                                  | immediate _ | indirect _ | partialTuple _ =>
                                    cases (!refsValidInMemList m1 (argTypes oa1) (argValues oa1) ||
                                        !spansPairwiseDisjoint (refAccessSpansList (argTypes oa1) (argValues oa1))) with
                                    | true => rfl
                                    | false =>
                                      dsimp
                                      cases oa1 with
                                      | nil => rfl
                                      | cons entry rest =>
                                        cases entry with
                                        | mk eTy eVal =>
                                          cases eTy with
                                          | ref sm bty =>
                                            cases sm with
                                            | «mut» => rfl
                                            | shared =>
                                              cases bty with
                                              | box pt =>
                                                cases eVal with
                                                | ptr selfPtr =>
                                                  cases rest with
                                                  | cons _ _ => rfl
                                                  | nil =>
                                                    dsimp
                                                    cases (!MirTy.beq pt pointee) with
                                                    | true => rfl
                                                    | false =>
                                                      dsimp
                                                      cases readBoxFromRef m1 false pointee selfPtr with
                                                      | error _ => rfl
                                                      | ok b =>
                                                        dsimp
                                                        cases b.len with
                                                        | some _ => rfl
                                                        | none =>
                                                          have hbox_write : ∀ (mem2 : MemoryState) (newPtr : PtrVal),
                                                              StepResSimV2 body bIdx k
                                                                (match writePlaceV2 body.locals l1 mem2 dst (.box pointee) (.boxPtr newPtr none) with
                                                                 | .error fk => .fault fk
                                                                 | .ok (locals2, mem3) =>
                                                                   enterCalleeV2 f1 callers1 callerMem callee cb1
                                                                     [(.ref .shared pointee, .ptr b.ptr)] locals2 mem3 dst (some tgt))
                                                                (match writePlaceV2 (removeAt k body.locals) (removeAt k l1) mem2 (remapPlace k dst) (.box pointee) (.boxPtr newPtr none) with
                                                                 | .error fk => .fault fk
                                                                 | .ok (locals2, mem3) =>
                                                                   enterCalleeV2 f2 callers2 callerMem callee cb2
                                                                     [(.ref .shared pointee, .ptr b.ptr)] locals2 mem3 (remapPlace k dst) (some tgt)) := by
                                                            intro mem2 newPtr
                                                            dsimp [StepResSimV2]
                                                            have hw := writePlaceV2_remap (mem := mem2) (dstTy := .box pointee)
                                                              (val := .boxPtr newPtr none) hsl1 hd_nm
                                                            cases hw1 : writePlaceV2 body.locals l1 mem2 dst (.box pointee) (.boxPtr newPtr none) with
                                                            | error _ =>
                                                              cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k l1) mem2 (remapPlace k dst) (.box pointee) (.boxPtr newPtr none) with
                                                              | error _ => rw [hw1, hw2] at hw; exact hw
                                                              | ok _ => rw [hw1, hw2] at hw; exact False.elim hw
                                                            | ok w1 =>
                                                              cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k l1) mem2 (remapPlace k dst) (.box pointee) (.boxPtr newPtr none) with
                                                              | error _ => rw [hw1, hw2] at hw; exact False.elim hw
                                                              | ok w2 =>
                                                                rw [hw1, hw2] at hw
                                                                cases w1 with | mk l2a m3a =>
                                                                cases w2 with | mk l2b m3b =>
                                                                let ⟨hl2, hsl2, hm3⟩ := hw
                                                                subst hl2; subst hm3
                                                                dsimp
                                                                rw [hcb2_eq]
                                                                have hcaller_fs : FrameSim body bIdx k { f1 with locals := l2a } { f2 with locals := removeAt k l2a } := by
                                                                  refine ⟨by rw [hdef1, hdef2], hblk, by rw [hsys1, hsys2], hrt, ?_⟩
                                                                  dsimp [Option.isNone]; rw [hsys1, hdef1, Nat.beq_refl]
                                                                  refine ⟨rfl, hsl2, ?_⟩
                                                                  rw [hbb]
                                                                  exact hcur
                                                                have hcaller_stk := stackSimV2_replace_head hstk hcaller_fs rfl rfl
                                                                have hret_sim : RetDstSimV2 body bIdx k
                                                                    { f1 with locals := l2a } { f2 with locals := removeAt k l2a }
                                                                    { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                                                      retDst? := some dst, retTarget? := some tgt }
                                                                    { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                                                      retDst? := some (remapPlace k dst), retTarget? := some tgt } := by
                                                                  dsimp [RetDstSimV2, Option.isNone]
                                                                  rw [hsys1, hdef1, Nat.beq_refl]
                                                                  refine ⟨⟨rfl, hd_nm⟩, ?_⟩
                                                                  rw [hbb]; exact ⟨hst1, hst2⟩
                                                                exact enterCalleeV2_sim hb hcb1 hiso hnt hcaller_stk hret_sim
                                                          cases Nat.beq lay.size 0 with
                                                          | true => dsimp; exact hbox_write m1 (danglingAligned lay.alignLog2)
                                                          | false =>
                                                            dsimp
                                                            cases allocHeapBuffer m1 lay.size lay.alignLog2 with
                                                            | mk mem2 newPtr => exact hbox_write mem2 newPtr
                                                | _ => rfl
                                              | _ => rfl
                                          | _ => rfl
                      | partialOrd _ _ =>
                        rw [list_length_map]
                        cases (!isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool || !Nat.beq args.length 2) with
                        | true => rfl
                        | false =>
                          dsimp
                          have ha := evalArgOperandsV2_remap args f1.locals mem hslot ha_nm
                          cases ha1 : evalArgOperandsV2 body.locals f1.locals mem args with
                          | error _ =>
                            cases ha2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                            | error _ => rw [ha1, ha2] at ha; exact ha
                            | ok _ => rw [ha1, ha2] at ha; exact False.elim ha
                          | ok r1 =>
                            cases ha2 : evalArgOperandsV2 (removeAt k body.locals) (removeAt k f1.locals) mem (args.map (remapOperand k)) with
                            | error _ => rw [ha1, ha2] at ha; exact False.elim ha
                            | ok r2 =>
                              rw [ha1, ha2] at ha
                              cases r1 with | mk oa1 r1 => cases r1 with | mk l1 m1 =>
                              cases r2 with | mk oa2 r2 => cases r2 with | mk l2 m2 =>
                              let ⟨hoa, hl1, hsl1, hm1⟩ := ha
                              subst hoa; subst hl1; subst hm1
                              dsimp
                              rw [getElem?_removeAt_remap l1 k dst.localId hdne]
                              cases MirSemantics.getElem? l1 dst.localId with
                              | none => rfl
                              | some dslot =>
                                cases dslot with
                                | dead => rfl
                                | immediate _ | indirect _ | partialTuple _ =>
                                  dsimp
                                  cases oa1 with
                                  | nil => rfl
                                  | cons p1 rest1 =>
                                    cases p1 with
                                    | mk ty1 v1 =>
                                      cases ty1 with
                                      | ref sm1 pt1 =>
                                        cases sm1 with
                                        | «mut» => rfl
                                        | shared =>
                                          cases rest1 with
                                          | nil => rfl
                                          | cons p2 rest2 =>
                                            cases p2 with
                                            | mk ty2 v2 =>
                                              cases ty2 with
                                              | ref sm2 pt2 =>
                                                cases sm2 with
                                                | «mut» => rfl
                                                | shared =>
                                                  cases rest2 with
                                                  | cons _ _ => rfl
                                                  | nil =>
                                                    dsimp
                                                    cases (!MirTy.beq pt1 pt2) with
                                                    | true => rfl
                                                    | false =>
                                                      dsimp
                                                      rw [hcb2_eq]
                                                      have hcaller_fs : FrameSim body bIdx k { f1 with locals := l1 } { f2 with locals := removeAt k l1 } := by
                                                        refine ⟨by rw [hdef1, hdef2], hblk, by rw [hsys1, hsys2], hrt, ?_⟩
                                                        dsimp [Option.isNone]; rw [hsys1, hdef1, Nat.beq_refl]
                                                        refine ⟨rfl, hsl1, ?_⟩
                                                        rw [hbb]
                                                        exact hcur
                                                      have hcaller_stk := stackSimV2_replace_head hstk hcaller_fs rfl rfl
                                                      have hret_sim : RetDstSimV2 body bIdx k
                                                          { f1 with locals := l1 } { f2 with locals := removeAt k l1 }
                                                          { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                                            retDst? := some dst, retTarget? := some tgt }
                                                          { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                                            retDst? := some (remapPlace k dst), retTarget? := some tgt } := by
                                                        dsimp [RetDstSimV2, Option.isNone]
                                                        rw [hsys1, hdef1, Nat.beq_refl]
                                                        refine ⟨⟨rfl, hd_nm⟩, ?_⟩
                                                        rw [hbb]; exact ⟨hst1, hst2⟩
                                                      exact enterCalleeV2_sim hb hcb1 hiso hnt hcaller_stk hret_sim
                                              | _ => rfl
                                      | _ => rfl

theorem evalCallViaV2_sim_other {p : Program} {bIdx callee : DefId} {body fbody : Body}
    {k : LocalId} {f1 f2 : FrameState} {callers1 callers2 : List FrameState}
    {mem : MemoryState} {callerMem : CallerMemory}
    {via : CallVia} {args : List Operand} {dst : Place}
    {target : Option BasicBlockId} {unwind : UnwindAction}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hnot_b : (f1.sysrootOp?.isNone && Nat.beq f1.defId bIdx) = false)
    (hf : FrameSim body bIdx k f1 f2)
    (hstk : StackSimV2 body bIdx k (f1 :: callers1) (f2 :: callers2)) :
    StepResSimV2 body bIdx k
      (evalCallViaV2 p fbody f1 callers1 mem callerMem via callee args dst target unwind)
      (evalCallViaV2 (compactProgUnitLocal p bIdx k) fbody f2 callers2
        mem callerMem via callee args dst target unwind) := by
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  let ⟨hdef, hblk, hsys, hrt, hbody⟩ := hf
  rw [hnot_b] at hbody
  let ⟨hloc_eq, hst_eq⟩ := hbody
  have hp'_bodies : (compactProgUnitLocal p bIdx k).bodies =
      replaceAt bIdx (compactBodyUnitLocal body k) p.bodies := by
    dsimp [compactProgUnitLocal]; rw [hb]
  dsimp [StepResSimV2, evalCallViaV2]
  cases target with
  | none => rfl
  | some tgt =>
    cases unwind with
    | cleanup _ => rfl
    | continue_ | unreachable | terminate =>
      rw [← hloc_eq]
      cases (!(moveDefinitelyDisjoint args dst)) with
      | true => rfl
      | false =>
        dsimp
        cases callInPlaceArgsV2 f1.locals args with
        | true => rfl
        | false =>
          dsimp
          cases localIsIndirectV2 f1.locals dst.localId with
          | true => rfl
          | false =>
            dsimp
            rw [hp'_bodies]
            cases MirSemantics.getElem? fbody.locals dst.localId with
            | none => rfl
            | some dstTy =>
              have hcallee_body :
                  match MirSemantics.getElem? p.bodies callee,
                        MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                  | some cb1, some cb2 =>
                    (callee = bIdx ∧ cb1 = body ∧ cb2 = compactBodyUnitLocal body k) ∨
                    (callee ≠ bIdx ∧ cb2 = cb1)
                  | none, none => True
                  | _, _ => False := by
                cases nat_eq_or_ne callee bIdx with
                | inl heq =>
                  rw [heq, hb, getElem?_replaceAt_eq p.bodies bIdx _ hb_lt]
                  exact Or.inl ⟨rfl, rfl, rfl⟩
                | inr hne =>
                  rw [getElem?_replaceAt_ne p.bodies bIdx callee _ hne]
                  cases MirSemantics.getElem? p.bodies callee with
                  | none => exact True.intro
                  | some cb => exact Or.inr ⟨hne, rfl⟩
              cases hcb1 : MirSemantics.getElem? p.bodies callee with
              | none =>
                cases hcb2 : MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                | none => rfl
                | some _ => rw [hcb1, hcb2] at hcallee_body; exact False.elim hcallee_body
              | some cb1 =>
                cases hcb2 : MirSemantics.getElem? (replaceAt bIdx (compactBodyUnitLocal body k) p.bodies) callee with
                | none => rw [hcb1, hcb2] at hcallee_body; exact False.elim hcallee_body
                | some cb2 =>
                  rw [hcb1, hcb2] at hcallee_body
                  dsimp
                  have hcb2_eq : cb2 = if callee = bIdx then compactBodyUnitLocal body k else cb1 := by
                    cases hcallee_body with
                    | inl hc => let ⟨hce, h1, h2⟩ := hc; subst hce; subst h1; subst h2; rw [ite_true_eq rfl]
                    | inr hc => let ⟨hne, h2⟩ := hc; subst h2; rw [ite_false_eq hne]
                  have hadm_eq : bodyCallAdmittedV2 cb2 = bodyCallAdmittedV2 cb1 := by
                    cases hcallee_body with
                    | inl hc => let ⟨_, h1, h2⟩ := hc; subst h1; subst h2; exact bodyCallAdmittedV2_compact hiso hnt
                    | inr hc => rw [hc.2]
                  have hret0_eq : MirSemantics.getElem? cb2.locals 0 = MirSemantics.getElem? cb1.locals 0 := by
                    cases hcallee_body with
                    | inl hc =>
                      let ⟨_, h1, h2⟩ := hc; subst h1; subst h2
                      let ⟨_, _, _, _, _, _, hr0, _⟩ := callee_sig_preserved hiso
                      exact hr0
                    | inr hc => rw [hc.2]
                  rw [hadm_eq, hret0_eq]
                  cases (!bodyCallAdmittedV2 cb1) with
                  | true => rfl
                  | false =>
                    dsimp
                    cases MirSemantics.getElem? cb1.locals 0 with
                    | none => rfl
                    | some retTy =>
                      dsimp
                      cases via with
                      | refPartialEq _ =>
                        cases (!MirTy.beq retTy .bool || !MirTy.beq dstTy .bool || !Nat.beq args.length 2) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases evalArgOperandsV2 fbody.locals f1.locals mem args with
                          | error _ => rfl
                          | ok res =>
                            cases res with | mk oa res => cases res with | mk l1 m1 =>
                            dsimp
                            cases MirSemantics.getElem? l1 dst.localId with
                            | none => rfl
                            | some dslot =>
                              cases dslot with
                              | dead => rfl
                              | immediate _ | indirect _ | partialTuple _ =>
                                cases (!refsValidInMemList m1 (argTypes oa) (argValues oa) ||
                                    !spansPairwiseDisjoint (refAccessSpansList (argTypes oa) (argValues oa))) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  cases derefSharedRefArgsV2 m1 oa with
                                  | error _ => rfl
                                  | ok typedArgs =>
                                    dsimp
                                    rw [hcb2_eq]
                                    have hcaller_fs : FrameSim body bIdx k { f1 with locals := l1 } { f2 with locals := l1 } := by
                                      refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                                      rw [hnot_b]; exact ⟨rfl, hst_eq⟩
                                    have hcaller_stk := stackSimV2_replace_head hstk hcaller_fs rfl rfl
                                    have hret_sim : RetDstSimV2 body bIdx k
                                        { f1 with locals := l1 } { f2 with locals := l1 }
                                        { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                          retDst? := some dst, retTarget? := some tgt }
                                        { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                          retDst? := some dst, retTarget? := some tgt } := by
                                      dsimp [RetDstSimV2]; rw [hnot_b]; rfl
                                    exact enterCalleeV2_sim hb hcb1 hiso hnt hcaller_stk hret_sim
                      | boxClone pointee =>
                        dsimp
                        cases (!MirTy.beq retTy pointee || !MirTy.beq dstTy (.box pointee) ||
                            isUnsizedTy pointee || !isOwnedDataTyV2 pointee) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases layoutOfTyV2 pointee with
                          | none => rfl
                          | some lay =>
                            cases evalArgOperandsV2 fbody.locals f1.locals mem args with
                            | error _ => rfl
                            | ok res =>
                              cases res with | mk oa res => cases res with | mk l1 m1 =>
                              dsimp
                              cases MirSemantics.getElem? l1 dst.localId with
                              | none => rfl
                              | some dslot =>
                                cases dslot with
                                | dead => rfl
                                | immediate _ | indirect _ | partialTuple _ =>
                                  cases (!refsValidInMemList m1 (argTypes oa) (argValues oa) ||
                                      !spansPairwiseDisjoint (refAccessSpansList (argTypes oa) (argValues oa))) with
                                  | true => rfl
                                  | false =>
                                    dsimp
                                    cases oa with
                                    | nil => rfl
                                    | cons entry rest =>
                                      cases entry with
                                      | mk eTy eVal =>
                                        cases eTy with
                                        | ref sm bty =>
                                          cases sm with
                                          | «mut» => rfl
                                          | shared =>
                                            cases bty with
                                            | box pt =>
                                              cases eVal with
                                              | ptr selfPtr =>
                                                cases rest with
                                                | cons _ _ => rfl
                                                | nil =>
                                                  dsimp
                                                  cases (!MirTy.beq pt pointee) with
                                                  | true => rfl
                                                  | false =>
                                                    dsimp
                                                    cases readBoxFromRef m1 false pointee selfPtr with
                                                    | error _ => rfl
                                                    | ok b =>
                                                      dsimp
                                                      cases b.len with
                                                      | some _ => rfl
                                                      | none =>
                                                        have hbox_write : ∀ (mem2 : MemoryState) (newPtr : PtrVal),
                                                            StepResSimV2 body bIdx k
                                                              (match writePlaceV2 fbody.locals l1 mem2 dst (.box pointee) (.boxPtr newPtr none) with
                                                               | .error fk => .fault fk
                                                               | .ok (locals2, mem3) =>
                                                                 enterCalleeV2 f1 callers1 callerMem callee cb1
                                                                   [(.ref .shared pointee, .ptr b.ptr)] locals2 mem3 dst (some tgt))
                                                              (match writePlaceV2 fbody.locals l1 mem2 dst (.box pointee) (.boxPtr newPtr none) with
                                                               | .error fk => .fault fk
                                                               | .ok (locals2, mem3) =>
                                                                 enterCalleeV2 f2 callers2 callerMem callee cb2
                                                                   [(.ref .shared pointee, .ptr b.ptr)] locals2 mem3 dst (some tgt)) := by
                                                          intro mem2 newPtr
                                                          dsimp [StepResSimV2]
                                                          cases writePlaceV2 fbody.locals l1 mem2 dst (.box pointee) (.boxPtr newPtr none) with
                                                          | error _ => rfl
                                                          | ok wres =>
                                                            cases wres with | mk l2 m3 =>
                                                            dsimp
                                                            rw [hcb2_eq]
                                                            have hcaller_fs : FrameSim body bIdx k { f1 with locals := l2 } { f2 with locals := l2 } := by
                                                              refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                                                              rw [hnot_b]; exact ⟨rfl, hst_eq⟩
                                                            have hcaller_stk := stackSimV2_replace_head hstk hcaller_fs rfl rfl
                                                            have hret_sim : RetDstSimV2 body bIdx k
                                                                { f1 with locals := l2 } { f2 with locals := l2 }
                                                                { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                                                  retDst? := some dst, retTarget? := some tgt }
                                                                { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                                                  retDst? := some dst, retTarget? := some tgt } := by
                                                              dsimp [RetDstSimV2]; rw [hnot_b]; rfl
                                                            exact enterCalleeV2_sim hb hcb1 hiso hnt hcaller_stk hret_sim
                                                        cases Nat.beq lay.size 0 with
                                                        | true => dsimp; exact hbox_write m1 (danglingAligned lay.alignLog2)
                                                        | false =>
                                                          dsimp
                                                          cases allocHeapBuffer m1 lay.size lay.alignLog2 with
                                                          | mk mem2 newPtr => exact hbox_write mem2 newPtr
                                              | _ => rfl
                                            | _ => rfl
                                        | _ => rfl
                      | partialOrd _ _ =>
                        cases (!isOptionOrderingTyV2 retTy || !MirTy.beq dstTy .bool || !Nat.beq args.length 2) with
                        | true => rfl
                        | false =>
                          dsimp
                          cases evalArgOperandsV2 fbody.locals f1.locals mem args with
                          | error _ => rfl
                          | ok res =>
                            cases res with | mk oa res => cases res with | mk l1 m1 =>
                            dsimp
                            cases MirSemantics.getElem? l1 dst.localId with
                            | none => rfl
                            | some dslot =>
                              cases dslot with
                              | dead => rfl
                              | immediate _ | indirect _ | partialTuple _ =>
                                dsimp
                                cases oa with
                                | nil => rfl
                                | cons p1 rest1 =>
                                  cases p1 with
                                  | mk ty1 v1 =>
                                    cases ty1 with
                                    | ref sm1 pt1 =>
                                      cases sm1 with
                                      | «mut» => rfl
                                      | shared =>
                                        cases rest1 with
                                        | nil => rfl
                                        | cons p2 rest2 =>
                                          cases p2 with
                                          | mk ty2 v2 =>
                                            cases ty2 with
                                            | ref sm2 pt2 =>
                                              cases sm2 with
                                              | «mut» => rfl
                                              | shared =>
                                                cases rest2 with
                                                | cons _ _ => rfl
                                                | nil =>
                                                  dsimp
                                                  cases (!MirTy.beq pt1 pt2) with
                                                  | true => rfl
                                                  | false =>
                                                    dsimp
                                                    rw [hcb2_eq]
                                                    have hcaller_fs : FrameSim body bIdx k { f1 with locals := l1 } { f2 with locals := l1 } := by
                                                      refine ⟨hdef, hblk, hsys, hrt, ?_⟩
                                                      rw [hnot_b]; exact ⟨rfl, hst_eq⟩
                                                    have hcaller_stk := stackSimV2_replace_head hstk hcaller_fs rfl rfl
                                                    have hret_sim : RetDstSimV2 body bIdx k
                                                        { f1 with locals := l1 } { f2 with locals := l1 }
                                                        { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                                          retDst? := some dst, retTarget? := some tgt }
                                                        { defId := callee, blockIdx := 0, stmtIdx := 0, locals := [],
                                                          retDst? := some dst, retTarget? := some tgt } := by
                                                      dsimp [RetDstSimV2]; rw [hnot_b]; rfl
                                                    exact enterCalleeV2_sim hb hcb1 hiso hnt hcaller_stk hret_sim
                                            | _ => rfl
                                    | _ => rfl

theorem evalReturnToCallerV2_sim {p : Program} {bIdx : DefId} {body fbody1 fbody2 : Body}
    {k : LocalId} {bb1 bb2 : BasicBlock} {f1 f2 c1 c2 : FrameState}
    {rest1 rest2 : List FrameState} {mem : MemoryState} {callerMem : CallerMemory}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hclean : bb2.cleanup = bb1.cleanup)
    (hty0 : MirSemantics.getElem? fbody2.locals 0 = MirSemantics.getElem? fbody1.locals 0)
    (hloc0 : MirSemantics.getElem? f2.locals 0 = MirSemantics.getElem? f1.locals 0)
    (hdealloc : deallocateFrameLocalsV2 mem f2.locals = deallocateFrameLocalsV2 mem f1.locals)
    (hrt : f2.retTarget? = f1.retTarget?)
    (hret : RetDstSimV2 body bIdx k c1 c2 f1 f2)
    (hc : FrameSim body bIdx k c1 c2)
    (hctail : StackSimV2 body bIdx k (c1 :: rest1) (c2 :: rest2)) :
    StepResSimV2 body bIdx k
      (evalReturnToCallerV2 p fbody1 bb1 f1 c1 rest1 mem callerMem)
      (evalReturnToCallerV2 (compactProgUnitLocal p bIdx k) fbody2 bb2 f2 c2 rest2 mem callerMem) := by
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  dsimp [StepResSimV2, evalReturnToCallerV2]
  rw [hclean, hty0, hloc0, hdealloc, hrt]
  cases bb1.cleanup with
  | true => rfl
  | false =>
    dsimp
    cases MirSemantics.getElem? fbody1.locals 0 with
    | none => rfl
    | some retTy =>
      have hwith_ret : ∀ (retVal : Val),
          StepResSimV2 body bIdx k
            (match deallocateFrameLocalsV2 mem f1.locals with
             | .error fk => .fault fk
             | .ok mem1 =>
               if !refsValidInMem mem1 retTy retVal ||
                  !spansPairwiseDisjoint (valueAccessSpans mem1 retTy retVal) then
                 .fault .undefined
               else
                 match f1.retDst?, f1.retTarget? with
                 | some dst, some t =>
                   match activeFrameBody p c1 with
                   | none => .fault .unsupported
                   | some cbody =>
                     match MirSemantics.getElem? cbody.basicBlocks c1.blockIdx with
                     | none => .fault .unsupported
                     | some cbb =>
                       match cbb.terminator with
                       | .callVia (.boxClone pt) _ _ _ _ _ =>
                         storeBoxCloneResultV2 cbb c1 rest1 mem1 callerMem dst t pt retVal
                       | _ =>
                         let resRes : Except FaultKind Val :=
                           match cbb.terminator, retVal with
                           | .call _ _ _ _ _, _ => .ok retVal
                           | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                           | .callVia (.refPartialEq negate) _ _ _ _ _, .bool b =>
                             .ok (.bool (if negate then !b else b))
                           | .callVia (.partialOrd greater orEqual) _ _ _ _ _, v =>
                             partialOrdResultV2 greater orEqual v
                           | _, _ => .error .unsupported
                         match resRes, MirSemantics.getElem? cbody.locals dst.localId with
                         | .error fk, _ => .fault fk
                         | .ok _, none => .fault .unsupported
                         | .ok resVal, some dstTy =>
                           if !Nat.beq c1.stmtIdx cbb.statements.length || !dst.projection.isEmpty then
                             .fault .unsupported
                           else
                             match writePlaceV2 cbody.locals c1.locals mem1 dst dstTy resVal with
                             | .error fk => .fault fk
                             | .ok (locals2, mem2) =>
                               .step { frames := { c1 with blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest1, callerMem := callerMem, mem := mem2 }
                 | _, _ => .fault .unsupported)
            (match deallocateFrameLocalsV2 mem f1.locals with
             | .error fk => .fault fk
             | .ok mem1 =>
               if !refsValidInMem mem1 retTy retVal ||
                  !spansPairwiseDisjoint (valueAccessSpans mem1 retTy retVal) then
                 .fault .undefined
               else
                 match f2.retDst?, f1.retTarget? with
                 | some dst, some t =>
                   match activeFrameBody (compactProgUnitLocal p bIdx k) c2 with
                   | none => .fault .unsupported
                   | some cbody =>
                     match MirSemantics.getElem? cbody.basicBlocks c2.blockIdx with
                     | none => .fault .unsupported
                     | some cbb =>
                       match cbb.terminator with
                       | .callVia (.boxClone pt) _ _ _ _ _ =>
                         storeBoxCloneResultV2 cbb c2 rest2 mem1 callerMem dst t pt retVal
                       | _ =>
                         let resRes : Except FaultKind Val :=
                           match cbb.terminator, retVal with
                           | .call _ _ _ _ _, _ => .ok retVal
                           | .callNe _ _ _ _ _, .bool b => .ok (.bool !b)
                           | .callVia (.refPartialEq negate) _ _ _ _ _, .bool b =>
                             .ok (.bool (if negate then !b else b))
                           | .callVia (.partialOrd greater orEqual) _ _ _ _ _, v =>
                             partialOrdResultV2 greater orEqual v
                           | _, _ => .error .unsupported
                         match resRes, MirSemantics.getElem? cbody.locals dst.localId with
                         | .error fk, _ => .fault fk
                         | .ok _, none => .fault .unsupported
                         | .ok resVal, some dstTy =>
                           if !Nat.beq c2.stmtIdx cbb.statements.length || !dst.projection.isEmpty then
                             .fault .unsupported
                           else
                             match writePlaceV2 cbody.locals c2.locals mem1 dst dstTy resVal with
                             | .error fk => .fault fk
                             | .ok (locals2, mem2) =>
                               .step { frames := { c2 with blockIdx := t, stmtIdx := 0, locals := locals2 } :: rest2, callerMem := callerMem, mem := mem2 }
                 | _, _ => .fault .unsupported) := by
        intro retVal
        dsimp [StepResSimV2]
        cases deallocateFrameLocalsV2 mem f1.locals with
        | error _ => rfl
        | ok mem1 =>
          dsimp
          cases (!refsValidInMem mem1 retTy retVal ||
              !spansPairwiseDisjoint (valueAccessSpans mem1 retTy retVal)) with
          | true => rfl
          | false =>
            dsimp
            let ⟨hc_def, hc_blk, hc_sys, hc_rt, hc_body⟩ := hc
            dsimp [RetDstSimV2] at hret
            cases hcs : (c1.sysrootOp?.isNone && Nat.beq c1.defId bIdx) with
            | true =>
              rw [hcs] at hret hc_body
              let ⟨hret_dst, hret_st⟩ := hret
              let ⟨hc_loc, hc_slot, _⟩ := hc_body
              cases hcs_sys : c1.sysrootOp? with
              | some _ => rw [hcs_sys] at hcs; cases hcs
              | none =>
                rw [hcs_sys] at hcs
                dsimp [Option.isNone] at hcs
                have hc_eq : c1.defId = bIdx := (nat_beq_true_iff _ _).mp hcs
                have hc2_sys : c2.sysrootOp? = none := by rw [← hc_sys, hcs_sys]
                have hc2_eq : c2.defId = bIdx := by rw [← hc_def, hc_eq]
                have hact1 : activeFrameBody p c1 = some body := by
                  dsimp [activeFrameBody]; rw [hcs_sys, hc_eq, hb]
                have hact2 : activeFrameBody (compactProgUnitLocal p bIdx k) c2 =
                    some (compactBodyUnitLocal body k) := by
                  dsimp [activeFrameBody, compactProgUnitLocal]
                  rw [hc2_sys, hc2_eq, hb]
                  rw [getElem?_replaceAt_eq p.bodies bIdx _ hb_lt]
                cases hf1r : f1.retDst? with
                | none =>
                  cases hf2r : f2.retDst? with
                  | none => rfl
                  | some _ => rw [hf1r, hf2r] at hret_dst; exact False.elim hret_dst
                | some d1 =>
                  cases hf2r : f2.retDst? with
                  | none => rw [hf1r, hf2r] at hret_dst; exact False.elim hret_dst
                  | some d2 =>
                    rw [hf1r, hf2r] at hret_dst
                    let ⟨hd_eq, hd_nm⟩ := hret_dst
                    subst hd_eq
                    have hdne : d1.localId ≠ k := place_localId_ne hd_nm
                    cases f1.retTarget? with
                    | none => rfl
                    | some t =>
                      rw [hact1, hact2, ← hc_blk]
                      dsimp [compactBodyUnitLocal]
                      rw [getElem?_map]
                      cases hcbb : MirSemantics.getElem? body.basicBlocks c1.blockIdx with
                      | none => rfl
                      | some cbb =>
                        dsimp [Option.map]
                        rw [hcbb] at hret_st
                        let ⟨hst1, hst2⟩ := hret_st
                        have hlen2 : ((elideUnitMarkerTriples k cbb.statements).map (remapStmt k)).length =
                            (elideUnitMarkerTriples k cbb.statements).length := list_length_map _ _
                        have hbeq1 : Nat.beq c1.stmtIdx cbb.statements.length = true := by
                          rw [hst1, Nat.beq_refl]
                        have hbeq2 : Nat.beq c2.stmtIdx ((elideUnitMarkerTriples k cbb.statements).map (remapStmt k)).length = true := by
                          rw [hlen2, hst2, Nat.beq_refl]
                        cases hcterm : cbb.terminator with
                        | callVia via _ _ _ _ _ =>
                          cases via with
                          | boxClone pt =>
                            dsimp [remapTerminator, storeBoxCloneResultV2]
                            have hget_c2 : MirSemantics.getElem? c2.locals (remapLocalId k d1.localId) =
                                MirSemantics.getElem? c1.locals d1.localId := by
                              rw [← hc_loc, getElem?_removeAt_remap c1.locals k d1.localId hdne]
                            rw [hbeq1, hbeq2, remapPlace_projection_isEmpty, remapPlace_localId, hget_c2]
                            have hfalse_or : ∀ b : Bool, (!true || b) = b := fun b => by cases b <;> rfl
                            rw [hfalse_or]
                            cases (!d1.projection.isEmpty || !checkValV2 retVal pt) with
                            | true => rfl
                            | false =>
                              dsimp
                              have hbox_ov : ∀ (ov : Option Val),
                                  StepResSimV2 body bIdx k
                                    (match Except.ok ov, layoutOfTyV2 pt with
                                     | .error fk, _ => .fault fk
                                     | .ok (some (.boxPtr bp none)), some lay =>
                                       match
                                         if Nat.beq lay.size 0 then Except.ok mem1
                                         else match bp.allocId, encodeValV2 profileV2TargetEndian pt retVal with
                                           | none, _ => .error .undefined
                                           | _, .error fk => .error fk
                                           | some aid, .ok bytes => writeBytes mem1 ⟨aid, bp.offsetBytes.toNat⟩ lay.alignLog2 bytes
                                       with
                                       | .error fk => .fault fk
                                       | .ok mem2 =>
                                         .step { frames := { c1 with blockIdx := t, stmtIdx := 0 } :: rest1, callerMem := callerMem, mem := mem2 }
                                     | .ok _, _ => .fault .unsupported)
                                    (match Except.ok ov, layoutOfTyV2 pt with
                                     | .error fk, _ => .fault fk
                                     | .ok (some (.boxPtr bp none)), some lay =>
                                       match
                                         if Nat.beq lay.size 0 then Except.ok mem1
                                         else match bp.allocId, encodeValV2 profileV2TargetEndian pt retVal with
                                           | none, _ => .error .undefined
                                           | _, .error fk => .error fk
                                           | some aid, .ok bytes => writeBytes mem1 ⟨aid, bp.offsetBytes.toNat⟩ lay.alignLog2 bytes
                                       with
                                       | .error fk => .fault fk
                                       | .ok mem2 =>
                                         .step { frames := { c2 with blockIdx := t, stmtIdx := 0 } :: rest2, callerMem := callerMem, mem := mem2 }
                                     | .ok _, _ => .fault .unsupported) := by
                                intro ov
                                cases ov with
                                | none => rfl
                                | some bv =>
                                  cases bv with
                                  | boxPtr bp optLen =>
                                    cases optLen with
                                    | some _ => rfl
                                    | none =>
                                      cases layoutOfTyV2 pt with
                                      | none => rfl
                                      | some lay =>
                                        dsimp
                                        have hbox_ok : ∀ (mem2 : MemoryState),
                                            StepResSimV2 body bIdx k
                                              (.step { frames := { c1 with blockIdx := t, stmtIdx := 0 } :: rest1, callerMem := callerMem, mem := mem2 })
                                              (.step { frames := { c2 with blockIdx := t, stmtIdx := 0 } :: rest2, callerMem := callerMem, mem := mem2 }) := by
                                          intro mem2
                                          refine ⟨?_, rfl, rfl⟩
                                          have hc_next : FrameSim body bIdx k
                                              { c1 with blockIdx := t, stmtIdx := 0 }
                                              { c2 with blockIdx := t, stmtIdx := 0 } := by
                                            refine ⟨hc_def, rfl, hc_sys, hc_rt, ?_⟩
                                            dsimp [Option.isNone]; rw [hcs_sys, hc_eq, Nat.beq_refl]
                                            refine ⟨hc_loc, hc_slot, ?_⟩
                                            cases MirSemantics.getElem? body.basicBlocks t with
                                            | none => rfl
                                            | some tbb => exact StmtCursorSim.zero tbb.statements
                                          exact stackSimV2_replace_head hctail hc_next rfl rfl
                                        cases Nat.beq lay.size 0 with
                                        | true => dsimp; exact hbox_ok mem1
                                        | false =>
                                          dsimp
                                          cases bp.allocId with
                                          | none => rfl
                                          | some aid =>
                                            cases encodeValV2 profileV2TargetEndian pt retVal with
                                            | error _ => rfl
                                            | ok bytes =>
                                              dsimp
                                              cases writeBytes mem1 ⟨aid, bp.offsetBytes.toNat⟩ lay.alignLog2 bytes with
                                              | error _ => rfl
                                              | ok mem2 => dsimp; exact hbox_ok mem2
                                  | _ => rfl
                              cases MirSemantics.getElem? c1.locals d1.localId with
                              | none => rfl
                              | some slot =>
                                cases slot with
                                | dead | partialTuple _ => rfl
                                | immediate ov => dsimp; exact hbox_ov ov
                                | indirect mplace =>
                                  dsimp
                                  cases loadIndirectV2 mem1 (.box pt) mplace with
                                  | error _ => rfl
                                  | ok ov => exact hbox_ov ov
                          | refPartialEq negate =>
                            dsimp [remapTerminator]
                            cases retVal with
                            | bool bv =>
                              rw [remapPlace_localId, getElem?_removeAt_remap body.locals k d1.localId hdne]
                              cases MirSemantics.getElem? body.locals d1.localId with
                              | none => rfl
                              | some dstTy =>
                                rw [hbeq1, hbeq2, remapPlace_projection_isEmpty]
                                dsimp
                                cases (!d1.projection.isEmpty) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  rw [← hc_loc]
                                  have hw := writePlaceV2_remap (mem := mem1) (dstTy := dstTy)
                                    (val := .bool (if negate then !bv else bv)) hc_slot hd_nm
                                  cases hw1 : writePlaceV2 body.locals c1.locals mem1 d1 dstTy (.bool (if negate then !bv else bv)) with
                                  | error _ =>
                                    cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k c1.locals) mem1 (remapPlace k d1) dstTy (.bool (if negate then !bv else bv)) with
                                    | error _ => rw [hw1, hw2] at hw; exact hw
                                    | ok _ => rw [hw1, hw2] at hw; exact False.elim hw
                                  | ok w1 =>
                                    cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k c1.locals) mem1 (remapPlace k d1) dstTy (.bool (if negate then !bv else bv)) with
                                    | error _ => rw [hw1, hw2] at hw; exact False.elim hw
                                    | ok w2 =>
                                      rw [hw1, hw2] at hw
                                      cases w1 with | mk l2a m2a =>
                                      cases w2 with | mk l2b m2b =>
                                      let ⟨hl2, hsl2, hm2⟩ := hw
                                      subst hl2; subst hm2
                                      refine ⟨?_, rfl, rfl⟩
                                      refine stackSimV2_replace_head hctail ?_ rfl rfl
                                      refine ⟨hc_def, rfl, hc2_sys.symm, hc_rt, ?_⟩
                                      dsimp; rw [hc_eq, Nat.beq_refl]
                                      refine ⟨rfl, hsl2, ?_⟩
                                      cases MirSemantics.getElem? body.basicBlocks t with
                                      | none => rfl
                                      | some tbb => exact StmtCursorSim.zero tbb.statements
                            | _ => rfl
                          | partialOrd greater orEqual =>
                            dsimp [remapTerminator]
                            cases partialOrdResultV2 greater orEqual retVal with
                            | error _ => rfl
                            | ok resVal =>
                              rw [remapPlace_localId, getElem?_removeAt_remap body.locals k d1.localId hdne]
                              cases MirSemantics.getElem? body.locals d1.localId with
                              | none => rfl
                              | some dstTy =>
                                rw [hbeq1, hbeq2, remapPlace_projection_isEmpty]
                                dsimp
                                cases (!d1.projection.isEmpty) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  rw [← hc_loc]
                                  have hw := writePlaceV2_remap (mem := mem1) (dstTy := dstTy)
                                    (val := resVal) hc_slot hd_nm
                                  cases hw1 : writePlaceV2 body.locals c1.locals mem1 d1 dstTy resVal with
                                  | error _ =>
                                    cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k c1.locals) mem1 (remapPlace k d1) dstTy resVal with
                                    | error _ => rw [hw1, hw2] at hw; exact hw
                                    | ok _ => rw [hw1, hw2] at hw; exact False.elim hw
                                  | ok w1 =>
                                    cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k c1.locals) mem1 (remapPlace k d1) dstTy resVal with
                                    | error _ => rw [hw1, hw2] at hw; exact False.elim hw
                                    | ok w2 =>
                                      rw [hw1, hw2] at hw
                                      cases w1 with | mk l2a m2a =>
                                      cases w2 with | mk l2b m2b =>
                                      let ⟨hl2, hsl2, hm2⟩ := hw
                                      subst hl2; subst hm2
                                      refine ⟨?_, rfl, rfl⟩
                                      refine stackSimV2_replace_head hctail ?_ rfl rfl
                                      refine ⟨hc_def, rfl, hc2_sys.symm, hc_rt, ?_⟩
                                      dsimp; rw [hc_eq, Nat.beq_refl]
                                      refine ⟨rfl, hsl2, ?_⟩
                                      cases MirSemantics.getElem? body.basicBlocks t with
                                      | none => rfl
                                      | some tbb => exact StmtCursorSim.zero tbb.statements
                        | call _ _ _ _ _ =>
                          dsimp [remapTerminator]
                          rw [remapPlace_localId, getElem?_removeAt_remap body.locals k d1.localId hdne]
                          cases MirSemantics.getElem? body.locals d1.localId with
                          | none => rfl
                          | some dstTy =>
                            rw [hbeq1, hbeq2, remapPlace_projection_isEmpty]
                            dsimp
                            cases (!d1.projection.isEmpty) with
                            | true => rfl
                            | false =>
                              dsimp
                              rw [← hc_loc]
                              have hw := writePlaceV2_remap (mem := mem1) (dstTy := dstTy) (val := retVal) hc_slot hd_nm
                              cases hw1 : writePlaceV2 body.locals c1.locals mem1 d1 dstTy retVal with
                              | error _ =>
                                cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k c1.locals) mem1 (remapPlace k d1) dstTy retVal with
                                | error _ => rw [hw1, hw2] at hw; exact hw
                                | ok _ => rw [hw1, hw2] at hw; exact False.elim hw
                              | ok w1 =>
                                cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k c1.locals) mem1 (remapPlace k d1) dstTy retVal with
                                | error _ => rw [hw1, hw2] at hw; exact False.elim hw
                                | ok w2 =>
                                  rw [hw1, hw2] at hw
                                  cases w1 with | mk l2a m2a =>
                                  cases w2 with | mk l2b m2b =>
                                  let ⟨hl2, hsl2, hm2⟩ := hw
                                  subst hl2; subst hm2
                                  refine ⟨?_, rfl, rfl⟩
                                  refine stackSimV2_replace_head hctail ?_ rfl rfl
                                  refine ⟨hc_def, rfl, hc2_sys.symm, hc_rt, ?_⟩
                                  dsimp; rw [hc_eq, Nat.beq_refl]
                                  refine ⟨rfl, hsl2, ?_⟩
                                  cases MirSemantics.getElem? body.basicBlocks t with
                                  | none => rfl
                                  | some tbb => exact StmtCursorSim.zero tbb.statements
                        | callNe _ _ _ _ _ =>
                          dsimp [remapTerminator]
                          cases retVal with
                          | bool bv =>
                            rw [remapPlace_localId, getElem?_removeAt_remap body.locals k d1.localId hdne]
                            cases MirSemantics.getElem? body.locals d1.localId with
                            | none => rfl
                            | some dstTy =>
                              rw [hbeq1, hbeq2, remapPlace_projection_isEmpty]
                              dsimp
                              cases (!d1.projection.isEmpty) with
                              | true => rfl
                              | false =>
                                dsimp
                                rw [← hc_loc]
                                have hw := writePlaceV2_remap (mem := mem1) (dstTy := dstTy) (val := .bool !bv) hc_slot hd_nm
                                cases hw1 : writePlaceV2 body.locals c1.locals mem1 d1 dstTy (.bool !bv) with
                                | error _ =>
                                  cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k c1.locals) mem1 (remapPlace k d1) dstTy (.bool !bv) with
                                  | error _ => rw [hw1, hw2] at hw; exact hw
                                  | ok _ => rw [hw1, hw2] at hw; exact False.elim hw
                                | ok w1 =>
                                  cases hw2 : writePlaceV2 (removeAt k body.locals) (removeAt k c1.locals) mem1 (remapPlace k d1) dstTy (.bool !bv) with
                                  | error _ => rw [hw1, hw2] at hw; exact False.elim hw
                                  | ok w2 =>
                                    rw [hw1, hw2] at hw
                                    cases w1 with | mk l2a m2a =>
                                    cases w2 with | mk l2b m2b =>
                                    let ⟨hl2, hsl2, hm2⟩ := hw
                                    subst hl2; subst hm2
                                    refine ⟨?_, rfl, rfl⟩
                                    refine stackSimV2_replace_head hctail ?_ rfl rfl
                                    refine ⟨hc_def, rfl, hc2_sys.symm, hc_rt, ?_⟩
                                    dsimp; rw [hc_eq, Nat.beq_refl]
                                    refine ⟨rfl, hsl2, ?_⟩
                                    cases MirSemantics.getElem? body.basicBlocks t with
                                    | none => rfl
                                    | some tbb => exact StmtCursorSim.zero tbb.statements
                          | _ => rfl
                        | goto _ | switchInt _ _ | return_ | unreachable | unwindResume
                        | assert _ _ _ _ _ | coreCall _ _ _ _ _ | sysrootCall _ _ _ _ _
                        | drop _ _ _ | unsupported => rfl
            | false =>
              rw [hcs] at hret hc_body
              let ⟨hc_loc, hc_st⟩ := hc_body
              rw [← hret]
              have hact_eq : activeFrameBody (compactProgUnitLocal p bIdx k) c2 =
                  activeFrameBody p c1 := by
                dsimp [activeFrameBody, compactProgUnitLocal]
                rw [← hc_sys, ← hc_def, hb]
                cases hsys : c1.sysrootOp? with
                | some _ => rfl
                | none =>
                  rw [hsys] at hcs
                  dsimp [Option.isNone] at hcs
                  have hne : c1.defId ≠ bIdx := (nat_beq_false_iff _ _).mp hcs
                  exact getElem?_replaceAt_ne p.bodies bIdx c1.defId _ hne
              cases f1.retDst? with
              | none => rfl
              | some dst =>
                cases f1.retTarget? with
                | none => rfl
                | some t =>
                  rw [hact_eq, ← hc_blk]
                  cases activeFrameBody p c1 with
                  | none => rfl
                  | some cbody =>
                    dsimp
                    cases MirSemantics.getElem? cbody.basicBlocks c1.blockIdx with
                    | none => rfl
                    | some cbb =>
                      dsimp
                      rw [← hc_st, ← hc_loc]
                      cases cbb.terminator with
                      | callVia via _ _ _ _ _ =>
                        cases via with
                        | boxClone pt =>
                          dsimp [storeBoxCloneResultV2]
                          have hget_c2 : MirSemantics.getElem? c2.locals dst.localId =
                              MirSemantics.getElem? c1.locals dst.localId := by rw [← hc_loc]
                          rw [← hc_st, hget_c2]
                          cases (!Nat.beq c1.stmtIdx cbb.statements.length ||
                              !dst.projection.isEmpty || !checkValV2 retVal pt) with
                          | true => rfl
                          | false =>
                            dsimp
                            have hbox_ov : ∀ (ov : Option Val),
                                StepResSimV2 body bIdx k
                                  (match Except.ok ov, layoutOfTyV2 pt with
                                   | .error fk, _ => .fault fk
                                   | .ok (some (.boxPtr bp none)), some lay =>
                                     match
                                       if Nat.beq lay.size 0 then Except.ok mem1
                                       else match bp.allocId, encodeValV2 profileV2TargetEndian pt retVal with
                                         | none, _ => .error .undefined
                                         | _, .error fk => .error fk
                                         | some aid, .ok bytes => writeBytes mem1 ⟨aid, bp.offsetBytes.toNat⟩ lay.alignLog2 bytes
                                     with
                                     | .error fk => .fault fk
                                     | .ok mem2 =>
                                       .step { frames := { c1 with blockIdx := t, stmtIdx := 0 } :: rest1, callerMem := callerMem, mem := mem2 }
                                   | .ok _, _ => .fault .unsupported)
                                  (match Except.ok ov, layoutOfTyV2 pt with
                                   | .error fk, _ => .fault fk
                                   | .ok (some (.boxPtr bp none)), some lay =>
                                     match
                                       if Nat.beq lay.size 0 then Except.ok mem1
                                       else match bp.allocId, encodeValV2 profileV2TargetEndian pt retVal with
                                         | none, _ => .error .undefined
                                         | _, .error fk => .error fk
                                         | some aid, .ok bytes => writeBytes mem1 ⟨aid, bp.offsetBytes.toNat⟩ lay.alignLog2 bytes
                                     with
                                     | .error fk => .fault fk
                                     | .ok mem2 =>
                                       .step { frames := { c2 with blockIdx := t, stmtIdx := 0 } :: rest2, callerMem := callerMem, mem := mem2 }
                                   | .ok _, _ => .fault .unsupported) := by
                              intro ov
                              cases ov with
                              | none => rfl
                              | some bv =>
                                cases bv with
                                | boxPtr bp optLen =>
                                  cases optLen with
                                  | some _ => rfl
                                  | none =>
                                    cases layoutOfTyV2 pt with
                                    | none => rfl
                                    | some lay =>
                                      dsimp
                                      have hbox_ok : ∀ (mem2 : MemoryState),
                                          StepResSimV2 body bIdx k
                                            (.step { frames := { c1 with blockIdx := t, stmtIdx := 0 } :: rest1, callerMem := callerMem, mem := mem2 })
                                            (.step { frames := { c2 with blockIdx := t, stmtIdx := 0 } :: rest2, callerMem := callerMem, mem := mem2 }) := by
                                        intro mem2
                                        refine ⟨?_, rfl, rfl⟩
                                        have hc_next : FrameSim body bIdx k
                                            { c1 with blockIdx := t, stmtIdx := 0 }
                                            { c2 with blockIdx := t, stmtIdx := 0 } := by
                                          refine ⟨hc_def, rfl, hc_sys, hc_rt, ?_⟩
                                          rw [hcs]; exact ⟨hc_loc, rfl⟩
                                        exact stackSimV2_replace_head hctail hc_next rfl rfl
                                      cases Nat.beq lay.size 0 with
                                      | true => dsimp; exact hbox_ok mem1
                                      | false =>
                                        dsimp
                                        cases bp.allocId with
                                        | none => rfl
                                        | some aid =>
                                          cases encodeValV2 profileV2TargetEndian pt retVal with
                                          | error _ => rfl
                                          | ok bytes =>
                                            dsimp
                                            cases writeBytes mem1 ⟨aid, bp.offsetBytes.toNat⟩ lay.alignLog2 bytes with
                                            | error _ => rfl
                                            | ok mem2 => dsimp; exact hbox_ok mem2
                                | _ => rfl
                            cases MirSemantics.getElem? c1.locals dst.localId with
                            | none => rfl
                            | some slot =>
                              cases slot with
                              | dead | partialTuple _ => rfl
                              | immediate ov => dsimp; exact hbox_ov ov
                              | indirect mplace =>
                                dsimp
                                cases loadIndirectV2 mem1 (.box pt) mplace with
                                | error _ => rfl
                                | ok ov => exact hbox_ov ov
                        | refPartialEq negate =>
                          cases retVal with
                          | bool bv =>
                            cases MirSemantics.getElem? cbody.locals dst.localId with
                            | none => rfl
                            | some dstTy =>
                              cases (!Nat.beq c1.stmtIdx cbb.statements.length || !dst.projection.isEmpty) with
                              | true => rfl
                              | false =>
                                dsimp
                                cases writePlaceV2 cbody.locals c1.locals mem1 dst dstTy (.bool (if negate then !bv else bv)) with
                                | error _ => rfl
                                | ok wres =>
                                  cases wres with | mk l2 m2 =>
                                  refine ⟨?_, rfl, rfl⟩
                                  have hc_next : FrameSim body bIdx k
                                      { c1 with blockIdx := t, stmtIdx := 0, locals := l2 }
                                      { c2 with blockIdx := t, stmtIdx := 0, locals := l2 } := by
                                    refine ⟨hc_def, rfl, hc_sys, hc_rt, ?_⟩
                                    rw [hcs]; exact ⟨rfl, rfl⟩
                                  exact stackSimV2_replace_head hctail hc_next rfl rfl
                          | _ => rfl
                        | partialOrd greater orEqual =>
                          dsimp
                          cases partialOrdResultV2 greater orEqual retVal with
                          | error _ => rfl
                          | ok resVal =>
                            cases MirSemantics.getElem? cbody.locals dst.localId with
                            | none => rfl
                            | some dstTy =>
                              cases (!Nat.beq c1.stmtIdx cbb.statements.length || !dst.projection.isEmpty) with
                              | true => rfl
                              | false =>
                                dsimp
                                cases writePlaceV2 cbody.locals c1.locals mem1 dst dstTy resVal with
                                | error _ => rfl
                                | ok wres =>
                                  cases wres with | mk l2 m2 =>
                                  refine ⟨?_, rfl, rfl⟩
                                  have hc_next : FrameSim body bIdx k
                                      { c1 with blockIdx := t, stmtIdx := 0, locals := l2 }
                                      { c2 with blockIdx := t, stmtIdx := 0, locals := l2 } := by
                                    refine ⟨hc_def, rfl, hc_sys, hc_rt, ?_⟩
                                    rw [hcs]; exact ⟨rfl, rfl⟩
                                  exact stackSimV2_replace_head hctail hc_next rfl rfl
                      | call _ _ _ _ _ =>
                        cases MirSemantics.getElem? cbody.locals dst.localId with
                        | none => rfl
                        | some dstTy =>
                          cases (!Nat.beq c1.stmtIdx cbb.statements.length || !dst.projection.isEmpty) with
                          | true => rfl
                          | false =>
                            dsimp
                            cases writePlaceV2 cbody.locals c1.locals mem1 dst dstTy retVal with
                            | error _ => rfl
                            | ok wres =>
                              cases wres with | mk l2 m2 =>
                              refine ⟨?_, rfl, rfl⟩
                              have hc_next : FrameSim body bIdx k
                                  { c1 with blockIdx := t, stmtIdx := 0, locals := l2 }
                                  { c2 with blockIdx := t, stmtIdx := 0, locals := l2 } := by
                                refine ⟨hc_def, rfl, hc_sys, hc_rt, ?_⟩
                                rw [hcs]; exact ⟨rfl, rfl⟩
                              exact stackSimV2_replace_head hctail hc_next rfl rfl
                      | callNe _ _ _ _ _ =>
                        cases retVal with
                        | bool bv =>
                          cases MirSemantics.getElem? cbody.locals dst.localId with
                          | none => rfl
                          | some dstTy =>
                            cases (!Nat.beq c1.stmtIdx cbb.statements.length || !dst.projection.isEmpty) with
                            | true => rfl
                            | false =>
                              dsimp
                              cases writePlaceV2 cbody.locals c1.locals mem1 dst dstTy (.bool !bv) with
                              | error _ => rfl
                              | ok wres =>
                                cases wres with | mk l2 m2 =>
                                refine ⟨?_, rfl, rfl⟩
                                have hc_next : FrameSim body bIdx k
                                    { c1 with blockIdx := t, stmtIdx := 0, locals := l2 }
                                    { c2 with blockIdx := t, stmtIdx := 0, locals := l2 } := by
                                  refine ⟨hc_def, rfl, hc_sys, hc_rt, ?_⟩
                                  rw [hcs]; exact ⟨rfl, rfl⟩
                                exact stackSimV2_replace_head hctail hc_next rfl rfl
                        | _ => rfl
                      | goto _ | switchInt _ _ | return_ | unreachable | unwindResume
                      | assert _ _ _ _ _ | coreCall _ _ _ _ _ | sysrootCall _ _ _ _ _
                      | drop _ _ _ | unsupported =>
                        cases MirSemantics.getElem? cbody.locals dst.localId <;> rfl
      cases MirSemantics.getElem? f1.locals 0 with
      | none => rfl
      | some slot =>
        cases slot with
        | dead | partialTuple _ => rfl
        | immediate ov =>
          cases ov with
          | none => rfl
          | some retVal => exact hwith_ret retVal
        | indirect mplace =>
          dsimp
          cases loadIndirectV2 mem retTy mplace with
          | error _ => rfl
          | ok ov =>
            cases ov with
            | none => rfl
            | some retVal => exact hwith_ret retVal

theorem evalStepV2_triple_three_steps {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {bb : BasicBlock} {f1 : FrameState} {callers1 : List FrameState}
    {mem : MemoryState} {callerMem : CallerMemory}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (harg : body.argumentCount < k)
    (hty : MirSemantics.getElem? body.locals k = some .unit)
    (hdef : f1.defId = bIdx)
    (hsys : f1.sysrootOp? = none)
    (hbb : MirSemantics.getElem? body.basicBlocks f1.blockIdx = some bb)
    (hslot : UnitSlotInv body k f1.locals)
    (hs0 : MirSemantics.getElem? bb.statements f1.stmtIdx = some (.storageLive k))
    (hs1 : MirSemantics.getElem? bb.statements (f1.stmtIdx + 1) =
      some (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))))
    (hs2 : MirSemantics.getElem? bb.statements (f1.stmtIdx + 2) = some (.storageDead k)) :
    ∃ s1a s1b : State,
      evalStepV2 p { frames := f1 :: callers1, callerMem := callerMem, mem := mem } = .step s1a ∧
      evalStepV2 p s1a = .step s1b ∧
      evalStepV2 p s1b = .step
        { frames := { f1 with stmtIdx := f1.stmtIdx + 3 } :: callers1
          callerMem := callerMem, mem := mem } := by
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le body.argumentCount) harg
  have hhas_st : hasStorageAnnotation body k = true := by
    dsimp [hasStorageAnnotation]
    apply (list_any_iff body.basicBlocks _).mpr
    refine ⟨f1.blockIdx, bb, hbb, ?_⟩
    apply (list_any_iff bb.statements _).mpr
    exact ⟨f1.stmtIdx, .storageLive k, hs0, Nat.beq_refl k⟩
  have hdead : MirSemantics.getElem? f1.locals k = some .dead := by
    dsimp [UnitSlotInv] at hslot
    rw [hhas_st] at hslot
    exact hslot
  let ⟨locals₁, h_set1⟩ := setElem?_some_of_getElem? (.immediate (some .unit)) hdead
  have h_get1 : MirSemantics.getElem? locals₁ k = some (.immediate (some .unit)) :=
    getElem?_setElem?_eq h_set1
  have h_set_id : MirSemantics.setElem? locals₁ k (.immediate (some .unit)) = some locals₁ :=
    setElem?_same_of_getElem? h_get1
  have h_restore : MirSemantics.setElem? locals₁ k .dead = some f1.locals :=
    setElem?_setElem?_restore hdead h_set1
  have hk_ne0 : Nat.beq k 0 = false :=
    (nat_beq_false_iff k 0).mpr (Nat.ne_of_gt hk0)
  let fr1 : FrameState := { f1 with stmtIdx := f1.stmtIdx + 1, locals := locals₁ }
  let fr2 : FrameState := { fr1 with stmtIdx := fr1.stmtIdx + 1 }
  have hst0 : evalStatementV2 body f1 mem callerMem (.storageLive k) =
      .step { frames := [fr1], callerMem := callerMem, mem := mem } := by
    dsimp [evalStatementV2, fr1]
    rw [hty, hdead]
    dsimp [liveUninitSlot, deallocateLocal]
    rw [h_set1]
  have hst1 : evalStatementV2 body fr1 mem callerMem
      (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))) =
      .step { frames := [fr2], callerMem := callerMem, mem := mem } := by
    dsimp [evalStatementV2, placeStaticTyV2, resolvePlaceDestV2,
      evalRvalueV2, evalOperandToSlotV2, evalConstLit, MirTy.beq,
      writePlaceDestV2, writePlaceV2, checkValV2, checkAssignCopyHazardV2, fr1, fr2]
    rw [hty]
    dsimp [evalRvalueV2, evalOperandToSlotV2, evalConstLit, MirTy.beq,
      checkAssignCopyHazardV2, writePlaceDestV2, writePlaceV2, checkValV2]
    rw [h_get1]
    dsimp
    rw [h_set_id]
  have hst2 : evalStatementV2 body fr2 mem callerMem (.storageDead k) =
      .step { frames := [{ f1 with stmtIdx := f1.stmtIdx + 3 }],
              callerMem := callerMem, mem := mem } := by
    dsimp [evalStatementV2, fr2, fr1]
    rw [hk_ne0, h_get1]
    dsimp [deallocateLocal]
    rw [h_restore]
  have hattach : ∀ (fr : FrameState) (m : MemoryState) (cm : CallerMemory),
      attachCallers callers1 (.step { frames := [fr], callerMem := cm, mem := m }) =
        .step { frames := fr :: callers1, callerMem := cm, mem := m } := by
    intro fr m cm
    cases callers1 <;> rfl
  have hfr1_sys : fr1.sysrootOp? = none := hsys
  have hfr1_def : fr1.defId = bIdx := hdef
  have hfr1_blk : fr1.blockIdx = f1.blockIdx := rfl
  have hfr1_st : fr1.stmtIdx = f1.stmtIdx + 1 := rfl
  have hfr2_sys : fr2.sysrootOp? = none := hsys
  have hfr2_def : fr2.defId = bIdx := hdef
  have hfr2_blk : fr2.blockIdx = f1.blockIdx := rfl
  have hfr2_st : fr2.stmtIdx = f1.stmtIdx + 2 := rfl
  refine ⟨{ frames := fr1 :: callers1, callerMem := callerMem, mem := mem },
          { frames := fr2 :: callers1, callerMem := callerMem, mem := mem }, ?_, ?_, ?_⟩
  · dsimp [evalStepV2, activeFrameBody]
    rw [hsys, hdef, hb]; dsimp; rw [hbb]; dsimp; rw [hs0]; dsimp; rw [hst0, hattach]
  · dsimp [evalStepV2, activeFrameBody]
    rw [hfr1_sys, hfr1_def, hb]; dsimp; rw [hfr1_blk, hbb]; dsimp; rw [hfr1_st, hs1]; dsimp; rw [hst1, hattach]
  · exact Eq.trans
      (b := attachCallers callers1 (evalStatementV2 body fr2 mem callerMem (.storageDead k)))
      (by dsimp [evalStepV2, activeFrameBody]; rw [hfr2_sys, hfr2_def, hb]; dsimp; rw [hfr2_blk, hbb]; dsimp; rw [hfr2_st, hs2])
      (by rw [hst2, hattach])

inductive StepOrStutterV2 (p p' : Program) (body : Body) (bIdx : DefId) (k : LocalId)
    (s1 s2 : State) : Prop where
  | lockstep :
      StepResSimV2 body bIdx k (evalStepV2 p s1) (evalStepV2 p' s2) →
      StepOrStutterV2 p p' body bIdx k s1 s2
  | stutter (s1a s1b s1' : State) (f1 : FrameState) (rest1 : List FrameState) (bb : BasicBlock) :
      s1.frames = f1 :: rest1 →
      MirSemantics.getElem? body.basicBlocks f1.blockIdx = some bb →
      f1.stmtIdx + 3 ≤ bb.statements.length →
      evalStepV2 p s1 = .step s1a →
      evalStepV2 p s1a = .step s1b →
      evalStepV2 p s1b = .step s1' →
      s1'.frames = { f1 with stmtIdx := f1.stmtIdx + 3 } :: rest1 →
      StateSimV2 body bIdx k s1' s2 →
      StepOrStutterV2 p p' body bIdx k s1 s2

theorem evalStepV2_step_or_stutter {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {s1 s2 : State}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hsim : StateSimV2 body bIdx k s1 s2) :
    StepOrStutterV2 p (compactProgUnitLocal p bIdx k) body bIdx k s1 s2 := by
  let ⟨harg_lt, hty, hblocks⟩ := isolation_parts hiso
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le body.argumentCount) harg_lt
  have hb_lt : bIdx < p.bodies.length := getElem?_lt_of_some hb
  let ⟨hstk, hcm, hmem⟩ := hsim
  cases s1 with
  | mk frames1 cm1 mem1 =>
    cases s2 with
    | mk frames2 cm2 mem2 =>
      dsimp at hstk hcm hmem
      subst hcm; subst hmem
      cases frames1 with
      | nil =>
        cases hstk
        exact StepOrStutterV2.lockstep rfl
      | cons f1 callers1 =>
        cases frames2 with
        | nil => cases hstk
        | cons f2 callers2 =>
          have hf : FrameSim body bIdx k f1 f2 := stackSimV2_head_frame hstk
          let ⟨hf_def, hf_blk, hf_sys, hf_rt, hf_body⟩ := hf
          cases hfs : (f1.sysrootOp?.isNone && Nat.beq f1.defId bIdx) with
            | true =>
              rw [hfs] at hf_body
              let ⟨hf_loc, hf_slot, hf_cur⟩ := hf_body
              cases hfs_sys : f1.sysrootOp? with
              | some _ => rw [hfs_sys] at hfs; cases hfs
              | none =>
                rw [hfs_sys] at hfs; dsimp [Option.isNone] at hfs
                have hf_eq : f1.defId = bIdx := (nat_beq_true_iff _ _).mp hfs
                have hf2_sys : f2.sysrootOp? = none := by rw [← hf_sys, hfs_sys]
                have hf2_eq : f2.defId = bIdx := by rw [← hf_def, hf_eq]
                have hact1 : activeFrameBody p f1 = some body := by
                  dsimp [activeFrameBody]; rw [hfs_sys, hf_eq, hb]
                have hact2 : activeFrameBody (compactProgUnitLocal p bIdx k) f2 =
                    some (compactBodyUnitLocal body k) := by
                  dsimp [activeFrameBody, compactProgUnitLocal]
                  rw [hf2_sys, hf2_eq, hb]
                  dsimp
                  rw [getElem?_replaceAt_eq p.bodies bIdx _ hb_lt]
                cases hbb : MirSemantics.getElem? body.basicBlocks f1.blockIdx with
                | none =>
                  apply StepOrStutterV2.lockstep
                  dsimp [evalStepV2]
                  rw [hact1, hact2, ← hf_blk]
                  dsimp [compactBodyUnitLocal]
                  rw [getElem?_map, hbb]
                  rfl
                | some bb =>
                  rw [hbb] at hf_cur
                  have hbb_mem : bb ∈ body.basicBlocks := by
                    have hgo : ∀ (xs : List BasicBlock) (i : Nat),
                        MirSemantics.getElem? xs i = some bb → bb ∈ xs := by
                      intro xs
                      induction xs with
                      | nil => intro i h; cases i <;> cases h
                      | cons x rest ih =>
                        intro i h
                        cases i with
                        | zero =>
                          dsimp [MirSemantics.getElem?] at h
                          injection h with heq; subst heq; exact List.Mem.head rest
                        | succ i' =>
                          exact List.Mem.tail x (ih i' h)
                    exact hgo body.basicBlocks f1.blockIdx hbb
                  let ⟨hall_s, htm⟩ := hblocks bb hbb_mem
                  have hnt_bb : stmtsHaveNoTupleMarkerTriple k bb.statements = true := by
                    dsimp [bodyHasNoTupleMarkerTriple] at hnt
                    exact (list_all_iff body.basicBlocks _).mp hnt bb hbb_mem
                  have hcls := cursor_classify hf_cur hnt_bb hall_s
                  cases hcls with
                  | atTriple hs0 hs1 hs2 hcur' hle =>
                    let ⟨s1a, s1b, hstA, hstB, hstC⟩ :=
                      evalStepV2_triple_three_steps (callers1 := callers1) (mem := mem1)
                        (callerMem := cm1) hb harg_lt hty hf_eq hfs_sys hbb hf_slot hs0 hs1 hs2
                    have hf1'_sim : FrameSim body bIdx k { f1 with stmtIdx := f1.stmtIdx + 3 } f2 := by
                      refine ⟨hf_def, hf_blk, hf_sys, hf_rt, ?_⟩
                      dsimp [Option.isNone]; rw [hfs_sys, hf_eq, Nat.beq_refl]
                      refine ⟨hf_loc, hf_slot, ?_⟩
                      rw [hbb]; exact hcur'
                    have hstk' := stackSimV2_replace_head hstk hf1'_sim rfl rfl
                    exact StepOrStutterV2.stutter s1a s1b
                      { frames := { f1 with stmtIdx := f1.stmtIdx + 3 } :: callers1,
                        callerMem := cm1, mem := mem1 }
                      f1 callers1 bb rfl hbb hle hstA hstB hstC rfl ⟨hstk', rfl, rfl⟩
                  | atStmt s hs1 hs2 hnm hcur' =>
                    apply StepOrStutterV2.lockstep
                    dsimp [evalStepV2]
                    rw [hact1, hact2, ← hf_blk]
                    dsimp [compactBodyUnitLocal]
                    rw [getElem?_map, hbb]
                    dsimp [Option.map]
                    rw [hs1, hs2]
                    dsimp
                    exact attachCallers_sim_v2 hstk
                      (evalStatementV2_remap hk0 hf_eq hf2_eq hfs_sys hf2_sys hf_blk hf_rt
                        hf_loc hf_slot hbb hcur' hnm)
                  | atEnd hg1 hst1 hg2 hst2_map =>
                    apply StepOrStutterV2.lockstep
                    have hlen2 : ((elideUnitMarkerTriples k bb.statements).map (remapStmt k)).length =
                        (elideUnitMarkerTriples k bb.statements).length := list_length_map _ _
                    have hst2 : f2.stmtIdx = (elideUnitMarkerTriples k bb.statements).length := by
                      rw [hst2_map, hlen2]
                    dsimp [evalStepV2]
                    rw [hact1, hact2, ← hf_blk]
                    dsimp [compactBodyUnitLocal]
                    rw [getElem?_map, hbb]
                    dsimp [Option.map]
                    rw [hg1, hg2, hlen2, hst1, hst2, Nat.beq_refl, Nat.beq_refl]
                    dsimp
                    have hp'_ps : (compactProgUnitLocal p bIdx k).panicStrategy = p.panicStrategy ∧
                        (compactProgUnitLocal p bIdx k).hasLocalPanicHandler = p.hasLocalPanicHandler ∧
                        (compactProgUnitLocal p bIdx k).overflowChecks = p.overflowChecks := by
                      dsimp [compactProgUnitLocal]; rw [hb]; exact ⟨rfl, rfl, rfl⟩
                    cases hterm : bb.terminator with
                    | call callee args dst target unwind =>
                      rw [hterm] at htm
                      dsimp [terminatorMentionsLocalV2] at htm
                      cases ha_nm : operandListMentionsLocalV2 k args with
                      | true => rw [ha_nm] at htm; cases htm
                      | false =>
                        rw [ha_nm] at htm
                        dsimp [remapTerminator]
                        exact evalCallV2_sim_compacted hb hiso hnt hf_eq hf2_eq hfs_sys hf2_sys
                          hf_blk hf_rt hf_loc hf_slot hbb hf_cur hst1 hst2 hstk ha_nm htm
                    | callNe eqCallee args dst target unwind =>
                      rw [hterm] at htm
                      dsimp [terminatorMentionsLocalV2] at htm
                      cases ha_nm : operandListMentionsLocalV2 k args with
                      | true => rw [ha_nm] at htm; cases htm
                      | false =>
                        rw [ha_nm] at htm
                        dsimp [remapTerminator]
                        exact evalCallV2_sim_compacted hb hiso hnt hf_eq hf2_eq hfs_sys hf2_sys
                          hf_blk hf_rt hf_loc hf_slot hbb hf_cur hst1 hst2 hstk ha_nm htm
                    | callVia via callee args dst target unwind =>
                      rw [hterm] at htm
                      dsimp [terminatorMentionsLocalV2] at htm
                      cases ha_nm : operandListMentionsLocalV2 k args with
                      | true => rw [ha_nm] at htm; cases htm
                      | false =>
                        rw [ha_nm] at htm
                        dsimp [remapTerminator]
                        exact evalCallViaV2_sim_compacted hb hiso hnt hf_eq hf2_eq hfs_sys hf2_sys
                          hf_blk hf_rt hf_loc hf_slot hbb hf_cur hst1 hst2 hstk ha_nm htm
                    | return_ =>
                      dsimp [remapTerminator]
                      have hstk_c := hstk
                      cases hstk_c with
                      | single _ _ =>
                        rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                        have htv := evalTerminatorV2_remap (bb := bb) (f1 := f1) (f2 := f2)
                          (mem := mem1) (callerMem := cm1) (ps := p.panicStrategy)
                          (hasLocalPanicHandler := p.hasLocalPanicHandler)
                          (overflowChecks := p.overflowChecks)
                          hiso hf_eq hf2_eq hfs_sys hf2_sys hf_rt hf_loc hf_slot htm
                        rw [hterm] at htv
                        dsimp [remapTerminator] at htv
                        exact attachCallers_sim_v2 hstk htv
                      | cons _ hret hctail =>
                        have hty0 : MirSemantics.getElem? (compactBodyUnitLocal body k).locals 0 =
                            MirSemantics.getElem? body.locals 0 := by
                          dsimp [compactBodyUnitLocal]; exact getElem?_removeAt_lt body.locals k 0 hk0
                        have hloc0 : MirSemantics.getElem? f2.locals 0 = MirSemantics.getElem? f1.locals 0 := by
                          rw [← hf_loc]; exact getElem?_removeAt_lt f1.locals k 0 hk0
                        have hdealloc : deallocateFrameLocalsV2 mem1 f2.locals =
                            deallocateFrameLocalsV2 mem1 f1.locals := by
                          rw [← hf_loc]; exact deallocateFrameLocalsV2_removeAt f1.locals k mem1 hf_slot
                        exact evalReturnToCallerV2_sim hb rfl hty0 hloc0 hdealloc hf_rt.symm
                          hret (stackSimV2_head_frame hctail) hctail
                    | goto _ | switchInt _ _ | unreachable | unwindResume
                    | assert _ _ _ _ _ | coreCall _ _ _ _ _ | sysrootCall _ _ _ _ _
                    | drop _ _ _ | unsupported =>
                      dsimp [remapTerminator]
                      rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                      have htv := evalTerminatorV2_remap (bb := bb) (f1 := f1) (f2 := f2)
                        (mem := mem1) (callerMem := cm1) (ps := p.panicStrategy)
                        (hasLocalPanicHandler := p.hasLocalPanicHandler)
                        (overflowChecks := p.overflowChecks)
                        hiso hf_eq hf2_eq hfs_sys hf2_sys hf_rt hf_loc hf_slot htm
                      rw [hterm] at htv
                      dsimp [remapTerminator] at htv
                      exact attachCallers_sim_v2 hstk htv
            | false =>
              apply StepOrStutterV2.lockstep
              rw [hfs] at hf_body
              let ⟨hf_loc, hf_st⟩ := hf_body
              have hact_eq : activeFrameBody (compactProgUnitLocal p bIdx k) f2 =
                  activeFrameBody p f1 := by
                dsimp [activeFrameBody, compactProgUnitLocal]
                rw [← hf_sys, ← hf_def, hb]
                cases hsys : f1.sysrootOp? with
                | some _ => rfl
                | none =>
                  rw [hsys] at hfs; dsimp [Option.isNone] at hfs
                  have hne : f1.defId ≠ bIdx := (nat_beq_false_iff _ _).mp hfs
                  exact getElem?_replaceAt_ne p.bodies bIdx f1.defId _ hne
              have hp'_ps : (compactProgUnitLocal p bIdx k).panicStrategy = p.panicStrategy ∧
                  (compactProgUnitLocal p bIdx k).hasLocalPanicHandler = p.hasLocalPanicHandler ∧
                  (compactProgUnitLocal p bIdx k).overflowChecks = p.overflowChecks := by
                dsimp [compactProgUnitLocal]; rw [hb]; exact ⟨rfl, rfl, rfl⟩
              dsimp [evalStepV2]
              rw [hact_eq, ← hf_blk, ← hf_st]
              cases hfb : activeFrameBody p f1 with
              | none => rfl
              | some fbody =>
                dsimp
                cases hbb : MirSemantics.getElem? fbody.basicBlocks f1.blockIdx with
                | none => rfl
                | some bb =>
                  dsimp
                  cases hst : MirSemantics.getElem? bb.statements f1.stmtIdx with
                  | some stmt =>
                    dsimp
                    have hstmt_same :
                        match evalStatementV2 fbody f1 mem1 cm1 stmt,
                              evalStatementV2 fbody f2 mem1 cm1 stmt with
                        | .step s1', .step s2' =>
                          (∃ f1' f2', s1'.frames = [f1'] ∧ s2'.frames = [f2'] ∧
                            FrameSim body bIdx k f1' f2' ∧
                            f1'.retDst? = f1.retDst? ∧ f2'.retDst? = f2.retDst?) ∧
                          s1'.callerMem = s2'.callerMem ∧ s1'.mem = s2'.mem
                        | .done o1, .done o2 => o1 = o2
                        | .fault k1, .fault k2 => k1 = k2
                        | _, _ => False := by
                      cases stmt with
                      | nop =>
                        dsimp [evalStatementV2]
                        refine ⟨⟨_, _, rfl, rfl, ?_, rfl, rfl⟩, rfl, rfl⟩
                        refine ⟨hf_def, hf_blk, hf_sys, hf_rt, ?_⟩
                        rw [hfs]; exact ⟨hf_loc, congrArg (· + 1) hf_st⟩
                      | unsupported => rfl
                      | storageLive lid =>
                        dsimp [evalStatementV2]
                        rw [← hf_loc]
                        cases MirSemantics.getElem? fbody.locals lid with
                        | none => rfl
                        | some localTy =>
                          cases MirSemantics.getElem? f1.locals lid with
                          | none => rfl
                          | some old =>
                            dsimp
                            cases MirSemantics.setElem? f1.locals lid (liveUninitSlot localTy) with
                            | none => rfl
                            | some l1 =>
                              dsimp
                              cases deallocateLocal mem1 old with
                              | error _ => rfl
                              | ok m1 =>
                                refine ⟨⟨_, _, rfl, rfl, ?_, rfl, rfl⟩, rfl, rfl⟩
                                refine ⟨hf_def, hf_blk, hf_sys, hf_rt, ?_⟩
                                rw [hfs]; exact ⟨rfl, congrArg (· + 1) hf_st⟩
                      | storageDead lid =>
                        dsimp [evalStatementV2]
                        cases Nat.beq lid 0 with
                        | true => rfl
                        | false =>
                          dsimp
                          rw [← hf_loc]
                          cases MirSemantics.getElem? f1.locals lid with
                          | none => rfl
                          | some old =>
                            dsimp
                            cases MirSemantics.setElem? f1.locals lid .dead with
                            | none => rfl
                            | some l1 =>
                              dsimp
                              cases deallocateLocal mem1 old with
                              | error _ => rfl
                              | ok m1 =>
                                refine ⟨⟨_, _, rfl, rfl, ?_, rfl, rfl⟩, rfl, rfl⟩
                                refine ⟨hf_def, hf_blk, hf_sys, hf_rt, ?_⟩
                                rw [hfs]; exact ⟨rfl, congrArg (· + 1) hf_st⟩
                      | assign dst rv =>
                        dsimp [evalStatementV2]
                        rw [← hf_loc]
                        cases placeStaticTyV2 fbody.locals dst with
                        | none => rfl
                        | some dstTy =>
                          dsimp
                          cases resolvePlaceDestV2 fbody.locals f1.locals mem1 dst dstTy with
                          | error _ => rfl
                          | ok dest =>
                            dsimp
                            cases evalRvalueV2 fbody.locals f1.locals mem1 dstTy rv with
                            | error _ => rfl
                            | ok rres =>
                              cases rres with | mk v rres => cases rres with | mk l1 m1 =>
                              dsimp
                              cases writePlaceDestV2 l1 m1 dest dstTy v with
                              | error _ => rfl
                              | ok wres =>
                                cases wres with | mk l2 m2 =>
                                dsimp
                                cases checkAssignCopyHazardV2 fbody.locals f1.locals mem1 dest dstTy rv with
                                | error _ => rfl
                                | ok _ =>
                                  refine ⟨⟨_, _, rfl, rfl, ?_, rfl, rfl⟩, rfl, rfl⟩
                                  refine ⟨hf_def, hf_blk, hf_sys, hf_rt, ?_⟩
                                  rw [hfs]; exact ⟨rfl, congrArg (· + 1) hf_st⟩
                      | placeMention place =>
                        dsimp [evalStatementV2]
                        rw [← hf_loc]
                        cases readPlaceV2 fbody.locals f1.locals mem1 false place with
                        | error _ => rfl
                        | ok rres =>
                          cases rres with | mk ty _ =>
                          dsimp
                          cases placeMentionZstDerefV2 place ty with
                          | true => rfl
                          | false =>
                            dsimp
                            refine ⟨⟨_, _, rfl, rfl, ?_, rfl, rfl⟩, rfl, rfl⟩
                            refine ⟨hf_def, hf_blk, hf_sys, hf_rt, ?_⟩
                            rw [hfs]; exact ⟨rfl, congrArg (· + 1) hf_st⟩
                    exact attachCallers_sim_v2 hstk hstmt_same
                  | none =>
                    dsimp
                    cases Nat.beq f1.stmtIdx bb.statements.length with
                    | false => rfl
                    | true =>
                      dsimp
                      have mkJumpOther : ∀ (tgt : BasicBlockId) (l1 : List LocalSlot),
                          FrameSim body bIdx k
                            { f1 with blockIdx := tgt, stmtIdx := 0, locals := l1 }
                            { f2 with blockIdx := tgt, stmtIdx := 0, locals := l1 } := by
                        intro tgt l1
                        refine ⟨hf_def, rfl, hf_sys, hf_rt, ?_⟩
                        rw [hfs]; exact ⟨rfl, rfl⟩
                      cases hterm : bb.terminator with
                      | call callee args dst target unwind =>
                        exact evalCallV2_sim_other hb hiso hnt hfs hf hstk
                      | callNe eqCallee args dst target unwind =>
                        exact evalCallV2_sim_other hb hiso hnt hfs hf hstk
                      | callVia via callee args dst target unwind =>
                        exact evalCallViaV2_sim_other hb hiso hnt hfs hf hstk
                      | return_ =>
                        cases hstk with
                        | single _ _ =>
                          rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                          have hret_same :
                              evalTerminatorV2 fbody bb f2 mem1 cm1 p.panicStrategy
                                p.hasLocalPanicHandler p.overflowChecks =
                              evalTerminatorV2 fbody bb f1 mem1 cm1 p.panicStrategy
                                p.hasLocalPanicHandler p.overflowChecks := by
                            dsimp [evalTerminatorV2]
                            rw [hterm, ← hf_loc]
                          rw [hret_same]
                          cases htv : evalTerminatorV2 fbody bb f1 mem1 cm1 p.panicStrategy
                              p.hasLocalPanicHandler p.overflowChecks with
                          | done _ => rfl
                          | fault _ => rfl
                          | step s =>
                            dsimp [evalTerminatorV2] at htv
                            rw [hterm] at htv
                            dsimp at htv
                            cases hcl : bb.cleanup with
                            | true => rw [hcl] at htv; dsimp at htv; cases htv
                            | false =>
                              rw [hcl] at htv; dsimp at htv
                              cases hg0 : MirSemantics.getElem? fbody.locals 0 with
                              | none => rw [hg0] at htv; cases htv
                              | some retTy =>
                                rw [hg0] at htv; dsimp at htv
                                have hret_no_step : ∀ (retVal : Val),
                                    (if hasEscapingRodataPtr cm1 mem1 retTy retVal then StepResult.fault .unsupported
                                     else if !refsStayInCallerMem cm1 retTy retVal ||
                                             !refsValidInMem mem1 retTy retVal ||
                                             !spansPairwiseDisjoint (valueAccessSpans mem1 retTy retVal) then .fault .undefined
                                     else .done (TerminalOut.returned ⟨retVal, extractReturnMemoryV2 cm1 mem1 f1.locals⟩)) = .step s → False := by
                                  intro retVal h
                                  cases hesc : hasEscapingRodataPtr cm1 mem1 retTy retVal with
                                  | true => rw [hesc] at h; dsimp at h; cases h
                                  | false =>
                                    rw [hesc] at h; dsimp at h
                                    cases h2 : (!refsStayInCallerMem cm1 retTy retVal ||
                                        !refsValidInMem mem1 retTy retVal ||
                                        !spansPairwiseDisjoint (valueAccessSpans mem1 retTy retVal)) with
                                    | true => rw [h2] at h; dsimp at h; cases h
                                    | false => rw [h2] at h; dsimp at h; cases h
                                cases hfl0 : MirSemantics.getElem? f1.locals 0 with
                                | none => rw [hfl0] at htv; cases htv
                                | some slot =>
                                  rw [hfl0] at htv
                                  cases slot with
                                  | dead | partialTuple _ => cases htv
                                  | immediate ov =>
                                    cases ov with
                                    | none => cases htv
                                    | some retVal => dsimp at htv; exact False.elim (hret_no_step retVal htv)
                                  | indirect mplace =>
                                    dsimp at htv
                                    cases hld : loadIndirectV2 mem1 retTy mplace with
                                    | error _ => rw [hld] at htv; cases htv
                                    | ok ov =>
                                      rw [hld] at htv
                                      cases ov with
                                      | none => cases htv
                                      | some retVal => dsimp at htv; exact False.elim (hret_no_step retVal htv)
                        | cons _ hret hctail =>
                          exact evalReturnToCallerV2_sim hb rfl rfl (by rw [← hf_loc])
                            (by rw [← hf_loc]) hf_rt.symm hret (stackSimV2_head_frame hctail) hctail
                      | goto tgt =>
                        rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                        apply attachCallers_sim_v2 hstk
                        dsimp [evalTerminatorV2]
                        rw [hterm]
                        dsimp [jumpToBlock]
                        rw [← hf_loc]
                        exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt f1.locals, rfl, rfl⟩, rfl, rfl⟩
                      | unreachable | unwindResume | unsupported =>
                        rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                        apply attachCallers_sim_v2 hstk
                        dsimp [evalTerminatorV2]
                        rw [hterm]
                      | switchInt discr targets =>
                        rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                        apply attachCallers_sim_v2 hstk
                        dsimp [evalTerminatorV2]
                        rw [hterm, ← hf_loc]
                        dsimp
                        cases evalPrimitiveOperandV2 fbody.locals f1.locals mem1 discr with
                        | error _ => rfl
                        | ok r =>
                          cases r with | mk dv r => cases r with | mk l1 m1 =>
                          dsimp
                          cases dv with
                          | scalar sv =>
                            dsimp
                            cases evalSwitchBranches sv.width sv.bits targets.otherwise targets.branches with
                            | error _ => rfl
                            | ok tgt =>
                              dsimp [jumpToBlock]
                              exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l1, rfl, rfl⟩, rfl, rfl⟩
                          | bool b =>
                            dsimp
                            cases evalBoolSwitchBranches b targets.otherwise targets.branches with
                            | error _ => rfl
                            | ok tgt =>
                              dsimp [jumpToBlock]
                              exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l1, rfl, rfl⟩, rfl, rfl⟩
                          | char c =>
                            dsimp
                            cases evalCharSwitchBranches c targets.otherwise targets.branches with
                            | error _ => rfl
                            | ok tgt =>
                              dsimp [jumpToBlock]
                              exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l1, rfl, rfl⟩, rfl, rfl⟩
                          | _ =>
                            dsimp
                            cases targets.branches with
                            | nil =>
                              dsimp [jumpToBlock]
                              exact ⟨⟨_, _, rfl, rfl, mkJumpOther targets.otherwise l1, rfl, rfl⟩, rfl, rfl⟩
                            | cons _ _ => rfl
                      | assert cond expected msg tgt unwind =>
                        rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                        apply attachCallers_sim_v2 hstk
                        dsimp [evalTerminatorV2]
                        rw [hterm, ← hf_loc]
                        dsimp
                        cases evalPrimitiveOperandV2 fbody.locals f1.locals mem1 cond with
                        | error _ => rfl
                        | ok r =>
                          cases r with | mk cv r => cases r with | mk l1 m1 =>
                          dsimp
                          cases cv with
                          | bool b =>
                            dsimp
                            cases (b == expected) with
                            | true =>
                              dsimp [jumpToBlock]
                              exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l1, rfl, rfl⟩, rfl, rfl⟩
                            | false =>
                              dsimp
                              have hns := evalAssertFailure_not_step msg p.panicStrategy unwind
                                (extractCallerMemory cm1 m1) p.hasLocalPanicHandler p.overflowChecks
                              cases hfail : evalAssertFailure msg p.panicStrategy unwind
                                  (extractCallerMemory cm1 m1) p.hasLocalPanicHandler p.overflowChecks with
                              | step s => exact False.elim (hns s hfail)
                              | done _ => rfl
                              | fault _ => rfl
                          | _ => rfl
                      | coreCall op args dst optTgt unwind =>
                        rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                        apply attachCallers_sim_v2 hstk
                        dsimp [evalTerminatorV2]
                        rw [hterm, ← hf_loc]
                        cases optTgt with
                        | some tgt =>
                          dsimp
                          cases (!dst.projection.isEmpty || !coreCallOperandsAdmittedV2 f1.locals op args dst) with
                          | true => rfl
                          | false =>
                            dsimp
                            cases MirSemantics.getElem? fbody.locals dst.localId with
                            | none => rfl
                            | some dstTy =>
                              cases evalArgOperandsV2 fbody.locals f1.locals mem1 args with
                              | error _ => rfl
                              | ok r =>
                                cases r with | mk ta r => cases r with | mk l1 m1 =>
                                dsimp
                                cases MirSemantics.getElem? l1 dst.localId with
                                | none => rfl
                                | some slot =>
                                  cases slot with
                                  | dead => rfl
                                  | immediate _ | indirect _ | partialTuple _ =>
                                    dsimp
                                    cases execCoreCallOpWithMemOutcome m1 op ta dstTy with
                                    | fault _ => rfl
                                    | panicked =>
                                      dsimp [evalCorePanicAbort]
                                      cases p.panicStrategy <;> cases p.hasLocalPanicHandler <;> cases unwind <;> rfl
                                    | ok rv m2 =>
                                      dsimp
                                      cases writePlaceV2 fbody.locals l1 m2 dst dstTy rv with
                                      | error _ => rfl
                                      | ok w =>
                                        cases w with | mk l2 m3 =>
                                        dsimp [jumpToBlock]
                                        exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l2, rfl, rfl⟩, rfl, rfl⟩
                        | none =>
                          cases op with
                          | panicAbort =>
                            dsimp
                            cases (!dst.projection.isEmpty) with
                            | true => rfl
                            | false =>
                              dsimp
                              cases MirSemantics.getElem? fbody.locals dst.localId with
                              | none => rfl
                              | some dty =>
                                cases dty with
                                | never =>
                                  cases MirSemantics.getElem? f1.locals dst.localId with
                                  | none => rfl
                                  | some slot =>
                                    cases slot with
                                    | dead | partialTuple _ => rfl
                                    | immediate _ | indirect _ =>
                                      cases evalArgOperandsV2 fbody.locals f1.locals mem1 args with
                                      | error _ => rfl
                                      | ok r =>
                                        cases r with | mk ta r => cases r with | mk l1 m1 =>
                                        dsimp
                                        cases validatePanicAbortArgs m1 ta with
                                        | error _ => rfl
                                        | ok _ =>
                                          dsimp [evalCorePanicAbort]
                                          cases p.panicStrategy <;> cases p.hasLocalPanicHandler <;> cases unwind <;> rfl
                                | _ => rfl
                          | _ => rfl
                      | drop place tgt unwind =>
                        rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                        apply attachCallers_sim_v2 hstk
                        dsimp [evalTerminatorV2]
                        rw [hterm, ← hf_loc]
                        dsimp
                        cases place.projection with
                        | nil =>
                          cases MirSemantics.getElem? fbody.locals place.localId with
                          | none => rfl
                          | some ty =>
                            cases MirSemantics.getElem? f1.locals place.localId with
                            | none => rfl
                            | some slot =>
                              cases slot with
                              | dead | partialTuple _ => rfl
                              | immediate ov =>
                                dsimp
                                cases (!isSupportedV2LocalTy ty) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  cases (!tyNeedsDropV2 ty) with
                                  | true =>
                                    dsimp
                                    cases MirSemantics.setElem? f1.locals place.localId (liveUninitSlot ty) with
                                    | none => rfl
                                    | some l1 =>
                                      dsimp [jumpToBlock]
                                      exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l1, rfl, rfl⟩, rfl, rfl⟩
                                  | false =>
                                    dsimp
                                    cases ov with
                                    | none => rfl
                                    | some v =>
                                      dsimp
                                      cases dropGlueV2 mem1 ty v with
                                      | error _ => rfl
                                      | ok m1 =>
                                        dsimp
                                        cases MirSemantics.setElem? f1.locals place.localId (liveUninitSlot ty) with
                                        | none => rfl
                                        | some l1 =>
                                          dsimp [jumpToBlock]
                                          exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l1, rfl, rfl⟩, rfl, rfl⟩
                              | indirect mp =>
                                dsimp
                                cases (!isSupportedV2LocalTy ty) with
                                | true => rfl
                                | false =>
                                  dsimp
                                  cases (!tyNeedsDropV2 ty) with
                                  | true =>
                                    dsimp
                                    cases deinitIndirectV2 mem1 ty mp with
                                    | error _ => rfl
                                    | ok m2 =>
                                      dsimp [jumpToBlock]; rw [← hf_loc]
                                      exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt f1.locals, rfl, rfl⟩, rfl, rfl⟩
                                  | false =>
                                    dsimp
                                    cases loadIndirectV2 mem1 ty mp with
                                    | error _ => rfl
                                    | ok ov =>
                                      cases ov with
                                      | none => rfl
                                      | some v =>
                                        dsimp
                                        cases dropGlueV2 mem1 ty v with
                                        | error _ => rfl
                                        | ok m1 =>
                                          dsimp
                                          cases deinitIndirectV2 m1 ty mp with
                                          | error _ => rfl
                                          | ok m2 =>
                                            dsimp [jumpToBlock]; rw [← hf_loc]
                                            exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt f1.locals, rfl, rfl⟩, rfl, rfl⟩
                        | cons e rest =>
                          cases e with
                          | deref =>
                            cases rest with
                            | nil =>
                              cases (!isDropHandleRefV2 fbody.locals place.localId) with
                              | true =>
                                dsimp
                                cases dropProjectedV2 fbody.locals f1.locals mem1 place with
                                | error _ => rfl
                                | ok w =>
                                  cases w with | mk l1 m1 =>
                                  dsimp [jumpToBlock]
                                  exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l1, rfl, rfl⟩, rfl, rfl⟩
                              | false =>
                                dsimp
                                cases MirSemantics.getElem? fbody.locals place.localId with
                                | none => rfl
                                | some ty =>
                                  cases ty with
                                  | ref m pt =>
                                    cases m with
                                    | shared => rfl
                                    | «mut» =>
                                      cases MirSemantics.getElem? f1.locals place.localId with
                                      | none => rfl
                                      | some slot =>
                                        cases slot with
                                        | dead | partialTuple _ => rfl
                                        | immediate ov =>
                                          dsimp
                                          cases ov with
                                          | none => rfl
                                          | some v =>
                                            cases v with
                                            | ptr sp =>
                                              cases pt with
                                              | vec elem =>
                                                dsimp
                                                cases readVecFromRef mem1 true elem sp with
                                                | error _ => rfl
                                                | ok vv =>
                                                  dsimp
                                                  cases sp.allocId with
                                                  | none => rfl
                                                  | some aid =>
                                                    dsimp
                                                    cases dropGlueV2 mem1 (.vec elem) vv.toVal with
                                                    | error _ => rfl
                                                    | ok m1 =>
                                                      dsimp
                                                      cases deinitIndirectV2 m1 (.vec elem) ⟨aid, sp.offsetBytes.toNat⟩ with
                                                      | error _ => rfl
                                                      | ok m2 =>
                                                        dsimp [jumpToBlock]; rw [← hf_loc]
                                                        exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt f1.locals, rfl, rfl⟩, rfl, rfl⟩
                                              | box pointee =>
                                                dsimp
                                                cases readBoxFromRef mem1 true pointee sp with
                                                | error _ => rfl
                                                | ok b =>
                                                  dsimp
                                                  cases sp.allocId with
                                                  | none => rfl
                                                  | some aid =>
                                                    dsimp
                                                    cases dropGlueV2 mem1 (.box pointee) (.boxPtr b.ptr b.len) with
                                                    | error _ => rfl
                                                    | ok m1 =>
                                                      dsimp
                                                      cases deinitIndirectV2 m1 (.box pointee) ⟨aid, sp.offsetBytes.toNat⟩ with
                                                      | error _ => rfl
                                                      | ok m2 =>
                                                        dsimp [jumpToBlock]; rw [← hf_loc]
                                                        exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt f1.locals, rfl, rfl⟩, rfl, rfl⟩
                                              | _ => rfl
                                            | _ => rfl
                                        | indirect mp =>
                                          dsimp
                                          cases loadIndirectV2 mem1 (.ref .mut pt) mp with
                                          | error _ => rfl
                                          | ok ov =>
                                            cases ov with
                                            | none => rfl
                                            | some v =>
                                              cases v with
                                              | ptr sp =>
                                                cases pt with
                                                | vec elem =>
                                                  dsimp
                                                  cases readVecFromRef mem1 true elem sp with
                                                  | error _ => rfl
                                                  | ok vv =>
                                                    dsimp
                                                    cases sp.allocId with
                                                    | none => rfl
                                                    | some aid =>
                                                      dsimp
                                                      cases dropGlueV2 mem1 (.vec elem) vv.toVal with
                                                      | error _ => rfl
                                                      | ok m1 =>
                                                        dsimp
                                                        cases deinitIndirectV2 m1 (.vec elem) ⟨aid, sp.offsetBytes.toNat⟩ with
                                                        | error _ => rfl
                                                        | ok m2 =>
                                                          dsimp [jumpToBlock]; rw [← hf_loc]
                                                          exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt f1.locals, rfl, rfl⟩, rfl, rfl⟩
                                                | box pointee =>
                                                  dsimp
                                                  cases readBoxFromRef mem1 true pointee sp with
                                                  | error _ => rfl
                                                  | ok b =>
                                                    dsimp
                                                    cases sp.allocId with
                                                    | none => rfl
                                                    | some aid =>
                                                      dsimp
                                                      cases dropGlueV2 mem1 (.box pointee) (.boxPtr b.ptr b.len) with
                                                      | error _ => rfl
                                                      | ok m1 =>
                                                        dsimp
                                                        cases deinitIndirectV2 m1 (.box pointee) ⟨aid, sp.offsetBytes.toNat⟩ with
                                                        | error _ => rfl
                                                        | ok m2 =>
                                                          dsimp [jumpToBlock]; rw [← hf_loc]
                                                          exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt f1.locals, rfl, rfl⟩, rfl, rfl⟩
                                                | _ => rfl
                                              | _ => rfl
                                  | _ => rfl
                            | cons _ _ =>
                              cases dropProjectedV2 fbody.locals f1.locals mem1 place with
                              | error _ => rfl
                              | ok w =>
                                cases w with | mk l1 m1 =>
                                dsimp [jumpToBlock]
                                exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l1, rfl, rfl⟩, rfl, rfl⟩
                          | field _ _ | index _ | constantIndex _ _ _ | downcast _ | unsupported =>
                            cases dropProjectedV2 fbody.locals f1.locals mem1 place with
                            | error _ => rfl
                            | ok w =>
                              cases w with | mk l1 m1 =>
                              dsimp [jumpToBlock]
                              exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l1, rfl, rfl⟩, rfl, rfl⟩
                      | sysrootCall op args dst optTgt unwind =>
                        rw [hp'_ps.1, hp'_ps.2.1, hp'_ps.2.2]
                        apply attachCallers_sim_v2 hstk
                        dsimp [evalTerminatorV2]
                        rw [hterm, ← hf_loc]
                        cases optTgt with
                        | none => rfl
                        | some tgt =>
                          dsimp
                          cases (!callTargetAdmitted fbody bb (sysrootNumBody op) args dst (some tgt) unwind) with
                          | true => rfl
                          | false =>
                            dsimp
                            cases evalArgOperandsV2 fbody.locals f1.locals mem1 args with
                            | error _ => rfl
                            | ok r =>
                              cases r with | mk ta r => cases r with | mk l1 m1 =>
                              dsimp
                              cases ta with
                              | cons p1 rest1 =>
                                cases rest1 with
                                | cons p2 rest2 =>
                                  cases rest2 with
                                  | nil =>
                                    cases p1 with | mk _ v1 =>
                                    cases p2 with | mk _ v2 =>
                                    dsimp
                                    cases evalBinOp (sysrootNumBinOp op.kind) v1 v2 with
                                    | error _ => rfl
                                    | ok rv =>
                                      dsimp
                                      cases writePlaceV2 fbody.locals l1 m1 dst (.int op.width op.signed) rv with
                                      | error _ => rfl
                                      | ok w =>
                                        cases w with | mk l2 m2 =>
                                        dsimp [jumpToBlock]
                                        exact ⟨⟨_, _, rfl, rfl, mkJumpOther tgt l2, rfl, rfl⟩, rfl, rfl⟩
                                  | cons _ _ => rfl
                                | nil => rfl
                              | nil => rfl

/-! ## Section 6: Finite Stutter Skipping, Trace Equivalence, Clause 4v2, and V2 Canary -/

theorem stepV2_iff_evalStepV2 {p : Program} {s : State}
    {res : StepResult State TerminalOut} :
    StepV2 p s res ↔ evalStepV2 p s = res := by
  constructor
  · intro ⟨_, _, h⟩
    exact h
  · intro h
    exact ⟨0, rfl, h⟩

theorem reachesV2_trans {p : Program} {s1 s2 s3 : State}
    (h12 : ReachesV2 p s1 s2) (h23 : ReachesV2 p s2 s3) :
    ReachesV2 p s1 s3 := by
  induction h23 with
  | refl => exact h12
  | tail _ hstep ih => exact ReachesV2.tail ih hstep

inductive ReachesV2N (p : Program) : Nat → State → State → Prop where
  | zero (s : State) : ReachesV2N p 0 s s
  | succ {n : Nat} {s1 s2 s3 : State} :
      StepV2 p s1 (.step s2) →
      ReachesV2N p n s2 s3 →
      ReachesV2N p (n + 1) s1 s3

theorem reachesV2_of_reachesV2N {p : Program} {n : Nat} {s1 s2 : State}
    (h : ReachesV2N p n s1 s2) : ReachesV2 p s1 s2 := by
  induction h with
  | zero s => exact ReachesV2.refl s
  | succ hstep _ ih =>
    exact reachesV2_trans (ReachesV2.tail (ReachesV2.refl _) hstep) ih

theorem reachesV2N_tail {p : Program} {n : Nat} {s1 s2 s3 : State}
    (h : ReachesV2N p n s1 s2) (hstep : StepV2 p s2 (.step s3)) :
    ReachesV2N p (n + 1) s1 s3 := by
  induction h with
  | zero _ => exact ReachesV2N.succ hstep (ReachesV2N.zero _)
  | succ hs _ ih => exact ReachesV2N.succ hs (ih hstep)

theorem exists_reachesV2N_of_reachesV2 {p : Program} {s1 s2 : State}
    (h : ReachesV2 p s1 s2) : ∃ n, ReachesV2N p n s1 s2 := by
  induction h with
  | refl => exact ⟨0, ReachesV2N.zero _⟩
  | tail _ hstep ih =>
    let ⟨n, hn⟩ := ih
    exact ⟨n + 1, reachesV2N_tail hn hstep⟩

theorem detTraceV2_step_eq {p : Program} {s0 s' : State} {n : Nat}
    {trace : Nat → State}
    (ht0 : trace 0 = s0)
    (htstep : ∀ i, StepV2 p (trace i) (.step (trace (i + 1))))
    (h : ReachesV2N p n s0 s') :
    trace n = s' := by
  induction h generalizing trace with
  | zero _ => exact ht0
  | @succ _ _ s2 _ hstep _ ih =>
    have heq1 : trace 1 = s2 := by
      have h1 := stepV2_iff_evalStepV2.mp (htstep 0)
      have h2 := stepV2_iff_evalStepV2.mp hstep
      rw [ht0] at h1
      rw [h1] at h2
      injection h2
    exact ih (trace := fun i => trace (i + 1)) heq1 (fun i => htstep (i + 1))

theorem skip_triples_to_lockstep_v2 {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    ∀ (bound : Nat) (s1 s2 : State),
      (match s1.frames with
       | f1 :: _ =>
         match MirSemantics.getElem? body.basicBlocks f1.blockIdx with
         | some bb => bb.statements.length - f1.stmtIdx ≤ bound
         | none => True
       | [] => True) →
      StateSimV2 body bIdx k s1 s2 →
      ∃ n s1', ReachesV2N p n s1 s1' ∧ StateSimV2 body bIdx k s1' s2 ∧
        StepResSimV2 body bIdx k
          (evalStepV2 p s1') (evalStepV2 (compactProgUnitLocal p bIdx k) s2) := by
  intro bound
  induction bound with
  | zero =>
    intro s1 s2 hbound hsim
    cases evalStepV2_step_or_stutter hb hiso hnt hsim with
    | lockstep hls =>
      exact ⟨0, s1, ReachesV2N.zero s1, hsim, hls⟩
    | stutter s1a s1b s1' f1 rest1 bb hfr hbb hle _ _ _ _ _ =>
      rw [hfr] at hbound
      dsimp at hbound
      rw [hbb] at hbound
      have hpos : 0 < bb.statements.length - f1.stmtIdx := by
        have hlt : f1.stmtIdx < bb.statements.length :=
          Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) hle
        exact Nat.sub_pos_of_lt hlt
      exact False.elim (Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hpos hbound))
  | succ b ih =>
    intro s1 s2 hbound hsim
    cases evalStepV2_step_or_stutter hb hiso hnt hsim with
    | lockstep hls =>
      exact ⟨0, s1, ReachesV2N.zero s1, hsim, hls⟩
    | stutter s1a s1b s1' f1 rest1 bb hfr hbb hle hA hB hC hfr' hsim' =>
      rw [hfr] at hbound
      dsimp at hbound
      rw [hbb] at hbound
      have hlt_sub : bb.statements.length - (f1.stmtIdx + 3) < bb.statements.length - f1.stmtIdx :=
        sub_add3_lt_sub hle
      have hbound' : bb.statements.length - (f1.stmtIdx + 3) ≤ b :=
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt_sub hbound)
      have hgoal_bound :
          match s1'.frames with
          | f :: _ =>
            match MirSemantics.getElem? body.basicBlocks f.blockIdx with
            | some bb' => bb'.statements.length - f.stmtIdx ≤ b
            | none => True
          | [] => True := by
        rw [hfr']; dsimp; rw [hbb]; exact hbound'
      let ⟨n, s1'', hreach, hsim'', hls⟩ := ih s1' s2 hgoal_bound hsim'
      have h3 : ReachesV2N p (n + 3) s1 s1'' :=
        ReachesV2N.succ (stepV2_iff_evalStepV2.mpr hA)
          (ReachesV2N.succ (stepV2_iff_evalStepV2.mpr hB)
            (ReachesV2N.succ (stepV2_iff_evalStepV2.mpr hC) hreach))
      exact ⟨n + 3, s1'', h3, hsim'', hls⟩

theorem reachesV2_nonstep_fwd {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    ∀ (n : Nat) (s1 s2 s1f : State) (res : StepResult State TerminalOut),
      (∀ sx, res ≠ .step sx) →
      StateSimV2 body bIdx k s1 s2 →
      ReachesV2N p n s1 s1f →
      evalStepV2 p s1f = res →
      ∃ s2f, ReachesV2 (compactProgUnitLocal p bIdx k) s2 s2f ∧
        evalStepV2 (compactProgUnitLocal p bIdx k) s2f = res := by
  intro n
  have hstrong : ∀ (m : Nat), ∀ (n' : Nat), n' ≤ m →
      ∀ (s1 s2 s1f : State) (res : StepResult State TerminalOut),
        (∀ sx, res ≠ .step sx) →
        StateSimV2 body bIdx k s1 s2 →
        ReachesV2N p n' s1 s1f →
        evalStepV2 p s1f = res →
        ∃ s2f, ReachesV2 (compactProgUnitLocal p bIdx k) s2 s2f ∧
          evalStepV2 (compactProgUnitLocal p bIdx k) s2f = res := by
    intro m
    induction m with
    | zero =>
      intro n' hle s1 s2 s1f res hns hsim hreach hfin
      have hn0 : n' = 0 := Nat.eq_zero_of_le_zero hle
      subst hn0
      cases hreach with
      | zero _ =>
        cases evalStepV2_step_or_stutter hb hiso hnt hsim with
        | lockstep hls =>
          rw [hfin] at hls
          cases res with
          | step sx => exact False.elim (hns sx rfl)
          | done o =>
            cases h2 : evalStepV2 (compactProgUnitLocal p bIdx k) s2 with
            | step _ => rw [h2] at hls; exact False.elim hls
            | fault _ => rw [h2] at hls; exact False.elim hls
            | done o2 =>
              rw [h2] at hls; dsimp [StepResSimV2] at hls; subst hls
              exact ⟨s2, ReachesV2.refl s2, h2⟩
          | fault fk =>
            cases h2 : evalStepV2 (compactProgUnitLocal p bIdx k) s2 with
            | step _ => rw [h2] at hls; exact False.elim hls
            | done _ => rw [h2] at hls; exact False.elim hls
            | fault fk2 =>
              rw [h2] at hls; dsimp [StepResSimV2] at hls; subst hls
              exact ⟨s2, ReachesV2.refl s2, h2⟩
        | stutter s1a _ _ _ _ _ _ _ _ hA _ _ _ _ =>
          rw [hA] at hfin
          exact False.elim (hns s1a hfin.symm)
    | succ m ih =>
      intro n' hle s1 s2 s1f res hns hsim hreach hfin
      cases evalStepV2_step_or_stutter hb hiso hnt hsim with
      | lockstep hls =>
        cases hreach with
        | zero _ =>
          rw [hfin] at hls
          cases res with
          | step sx => exact False.elim (hns sx rfl)
          | done o =>
            cases h2 : evalStepV2 (compactProgUnitLocal p bIdx k) s2 with
            | step _ => rw [h2] at hls; exact False.elim hls
            | fault _ => rw [h2] at hls; exact False.elim hls
            | done o2 =>
              rw [h2] at hls; dsimp [StepResSimV2] at hls; subst hls
              exact ⟨s2, ReachesV2.refl s2, h2⟩
          | fault fk =>
            cases h2 : evalStepV2 (compactProgUnitLocal p bIdx k) s2 with
            | step _ => rw [h2] at hls; exact False.elim hls
            | done _ => rw [h2] at hls; exact False.elim hls
            | fault fk2 =>
              rw [h2] at hls; dsimp [StepResSimV2] at hls; subst hls
              exact ⟨s2, ReachesV2.refl s2, h2⟩
        | @succ n0 _ smid _ hstep hrest =>
          have hs1 : evalStepV2 p s1 = .step smid := stepV2_iff_evalStepV2.mp hstep
          rw [hs1] at hls
          cases h2 : evalStepV2 (compactProgUnitLocal p bIdx k) s2 with
          | done _ => rw [h2] at hls; exact False.elim hls
          | fault _ => rw [h2] at hls; exact False.elim hls
          | step s2' =>
            rw [h2] at hls
            let ⟨s2f, hr2, hf2⟩ := ih n0 (Nat.le_of_succ_le_succ hle) smid s2' s1f res hns hls hrest hfin
            exact ⟨s2f, reachesV2_trans (ReachesV2.tail (ReachesV2.refl s2) (stepV2_iff_evalStepV2.mpr h2)) hr2, hf2⟩
      | stutter s1a s1b s1' _ _ _ _ _ _ hA hB hC _ hsim' =>
        cases hreach with
        | zero _ =>
          rw [hA] at hfin
          exact False.elim (hns s1a hfin.symm)
        | @succ _ _ sm1 _ hstep1 hrest1 =>
          have heq1 : sm1 = s1a := by
            have h1 := stepV2_iff_evalStepV2.mp hstep1
            rw [hA] at h1; injection h1 with e; exact e.symm
          subst heq1
          cases hrest1 with
          | zero _ =>
            rw [hB] at hfin
            exact False.elim (hns s1b hfin.symm)
          | @succ _ _ sm2 _ hstep2 hrest2 =>
            have heq2 : sm2 = s1b := by
              have h2 := stepV2_iff_evalStepV2.mp hstep2
              rw [hB] at h2; injection h2 with e; exact e.symm
            subst heq2
            cases hrest2 with
            | zero _ =>
              rw [hC] at hfin
              exact False.elim (hns s1' hfin.symm)
            | @succ n3 _ s3 _ hstep3 hrest3 =>
              have heq3 : s3 = s1' := by
                have h3 := stepV2_iff_evalStepV2.mp hstep3
                rw [hC] at h3; injection h3 with e; exact e.symm
              subst s3
              have hle3 : n3 ≤ m := by
                have h1 : n3 + 1 ≤ n3 + 3 := Nat.add_le_add_left (Nat.le_succ_of_le (Nat.le_succ 1)) n3
                exact Nat.le_of_succ_le_succ (Nat.le_trans h1 hle)
              exact ih n3 hle3 s1' s2 s1f res hns hsim' hrest3 hfin
  exact hstrong n n (Nat.le_refl n)

theorem reachesV2_nonstep_bwd {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    ∀ (n : Nat) (s1 s2 s2f : State) (res : StepResult State TerminalOut),
      (∀ sx, res ≠ .step sx) →
      StateSimV2 body bIdx k s1 s2 →
      ReachesV2N (compactProgUnitLocal p bIdx k) n s2 s2f →
      evalStepV2 (compactProgUnitLocal p bIdx k) s2f = res →
      ∃ s1f, ReachesV2 p s1 s1f ∧ evalStepV2 p s1f = res := by
  intro n
  induction n with
  | zero =>
    intro s1 s2 s2f res hns hsim hreach hfin
    cases hreach with
    | zero _ =>
      let bnd : Nat :=
        match s1.frames with
        | f1 :: _ =>
          match MirSemantics.getElem? body.basicBlocks f1.blockIdx with
          | some bb => bb.statements.length - f1.stmtIdx
          | none => 0
        | [] => 0
      have hbnd :
          match s1.frames with
          | f1 :: _ =>
            match MirSemantics.getElem? body.basicBlocks f1.blockIdx with
            | some bb => bb.statements.length - f1.stmtIdx ≤ bnd
            | none => True
          | [] => True := by
        dsimp [bnd]
        cases s1.frames with
        | nil => exact True.intro
        | cons f1 _ =>
          dsimp
          cases MirSemantics.getElem? body.basicBlocks f1.blockIdx with
          | none => exact True.intro
          | some _ => dsimp; exact Nat.le_refl _
      let ⟨m, s1', hr1, _, hls⟩ := skip_triples_to_lockstep_v2 hb hiso hnt bnd s1 s2 hbnd hsim
      rw [hfin] at hls
      cases res with
      | step sx => exact False.elim (hns sx rfl)
      | done o =>
        cases h1 : evalStepV2 p s1' with
        | step _ => rw [h1] at hls; exact False.elim hls
        | fault _ => rw [h1] at hls; exact False.elim hls
        | done o1 =>
          rw [h1] at hls; dsimp [StepResSimV2] at hls; subst hls
          exact ⟨s1', reachesV2_of_reachesV2N hr1, h1⟩
      | fault fk =>
        cases h1 : evalStepV2 p s1' with
        | step _ => rw [h1] at hls; exact False.elim hls
        | done _ => rw [h1] at hls; exact False.elim hls
        | fault fk1 =>
          rw [h1] at hls; dsimp [StepResSimV2] at hls; subst hls
          exact ⟨s1', reachesV2_of_reachesV2N hr1, h1⟩
  | succ n ih =>
    intro s1 s2 s2f res hns hsim hreach hfin
    cases hreach with
    | @succ _ _ s2' _ hstep hrest =>
      let bnd : Nat :=
        match s1.frames with
        | f1 :: _ =>
          match MirSemantics.getElem? body.basicBlocks f1.blockIdx with
          | some bb => bb.statements.length - f1.stmtIdx
          | none => 0
        | [] => 0
      have hbnd :
          match s1.frames with
          | f1 :: _ =>
            match MirSemantics.getElem? body.basicBlocks f1.blockIdx with
            | some bb => bb.statements.length - f1.stmtIdx ≤ bnd
            | none => True
          | [] => True := by
        dsimp [bnd]
        cases s1.frames with
        | nil => exact True.intro
        | cons f1 _ =>
          dsimp
          cases MirSemantics.getElem? body.basicBlocks f1.blockIdx with
          | none => exact True.intro
          | some _ => dsimp; exact Nat.le_refl _
      let ⟨m, s1', hr1, _, hls⟩ := skip_triples_to_lockstep_v2 hb hiso hnt bnd s1 s2 hbnd hsim
      have hs2 : evalStepV2 (compactProgUnitLocal p bIdx k) s2 = .step s2' :=
        stepV2_iff_evalStepV2.mp hstep
      rw [hs2] at hls
      cases h1 : evalStepV2 p s1' with
      | done _ => rw [h1] at hls; exact False.elim hls
      | fault _ => rw [h1] at hls; exact False.elim hls
      | step s1'' =>
        rw [h1] at hls
        let ⟨s1f, hr_tail, hf1⟩ := ih s1'' s2' s2f res hns hls hrest hfin
        exact ⟨s1f,
          reachesV2_trans (ReachesV2.tail (reachesV2_of_reachesV2N hr1) (stepV2_iff_evalStepV2.mpr h1)) hr_tail,
          hf1⟩

theorem reachesResultV2_nonstep_iff {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {q : Query} {res : StepResult State TerminalOut}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (hns : ∀ sx, res ≠ .step sx) :
    ReachesResultV2 p q res ↔
      ReachesResultV2 (compactProgUnitLocal p bIdx k) q res := by
  let ⟨herr_fwd, herr_bwd, hok_fwd, hok_bwd⟩ := initStateV2_sim (q := q) hb hiso hnt
  dsimp [ReachesResultV2]
  cases hi1 : initStateV2 p q with
  | error fk =>
    rw [herr_fwd fk hi1]
  | ok s1 =>
    let ⟨s2, hi2, hsim⟩ := hok_fwd s1 hi1
    rw [hi2]
    constructor
    · intro ⟨s1f, hr1, hstep1⟩
      let ⟨n, hrn⟩ := exists_reachesV2N_of_reachesV2 hr1
      let ⟨s2f, hr2, hstep2⟩ := reachesV2_nonstep_fwd hb hiso hnt n s1 s2 s1f res hns hsim hrn
        (stepV2_iff_evalStepV2.mp hstep1)
      exact ⟨s2f, hr2, stepV2_iff_evalStepV2.mpr hstep2⟩
    · intro ⟨s2f, hr2, hstep2⟩
      let ⟨n, hrn⟩ := exists_reachesV2N_of_reachesV2 hr2
      let ⟨s1f, hr1, hstep1⟩ := reachesV2_nonstep_bwd hb hiso hnt n s1 s2 s2f res hns hsim hrn
        (stepV2_iff_evalStepV2.mp hstep2)
      exact ⟨s1f, hr1, stepV2_iff_evalStepV2.mpr hstep1⟩

theorem behaviorV2_iff {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (out : TerminalOut) :
    BehaviorV2 p q out ↔ BehaviorV2 (compactProgUnitLocal p bIdx k) q out :=
  reachesResultV2_nonstep_iff hb hiso hnt (fun _ h => by cases h)

theorem faultV2_iff {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true)
    (fk : FaultKind) :
    ReachesResultV2 p q (.fault fk) ↔
      ReachesResultV2 (compactProgUnitLocal p bIdx k) q (.fault fk) :=
  reachesResultV2_nonstep_iff hb hiso hnt (fun _ h => by cases h)

theorem wellFormedV2_iff {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    WellFormedV2 p q ↔ WellFormedV2 (compactProgUnitLocal p bIdx k) q := by
  let ⟨_, _, hok_fwd, hok_bwd⟩ := initStateV2_sim (q := q) hb hiso hnt
  dsimp [WellFormedV2]
  constructor
  · intro ⟨⟨s1, hi1, _⟩, hnf⟩
    let ⟨s2, hi2, _⟩ := hok_fwd s1 hi1
    refine ⟨⟨s2, hi2, fun _ _ => ⟨0, rfl⟩⟩, ?_⟩
    intro fk hf2
    exact hnf fk ((faultV2_iff hb hiso hnt fk).mpr hf2)
  · intro ⟨⟨s2, hi2, _⟩, hnf⟩
    let ⟨s1, hi1, _⟩ := hok_bwd s2 hi2
    refine ⟨⟨s1, hi1, fun _ _ => ⟨0, rfl⟩⟩, ?_⟩
    intro fk hf1
    exact hnf fk ((faultV2_iff hb hiso hnt fk).mp hf1)

noncomputable def detTraceV2 (p : Program) (s0 : State) : Nat → State
  | 0 => s0
  | n + 1 =>
    match evalStepV2 p (detTraceV2 p s0 n) with
    | .step s' => s'
    | _ => detTraceV2 p s0 n

theorem detTraceV2_succ_eq {p : Program} {s0 s' : State} {n : Nat}
    (h : evalStepV2 p (detTraceV2 p s0 n) = .step s') :
    detTraceV2 p s0 (n + 1) = s' := by
  dsimp [detTraceV2]; rw [h]

theorem reachesV2N_detTraceV2 {p : Program} {s0 : State} :
    ∀ {d : Nat} {s1 s2 : State} (N : Nat),
      detTraceV2 p s0 N = s1 →
      ReachesV2N p d s1 s2 →
      detTraceV2 p s0 (N + d) = s2 ∧
        ∀ j, j < d → StepV2 p (detTraceV2 p s0 (N + j)) (.step (detTraceV2 p s0 (N + j + 1)))
  | 0, _, _, N, hN, .zero _ =>
    ⟨by rw [Nat.add_zero]; exact hN, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | d + 1, s1, s3, N, hN, @ReachesV2N.succ _ _ _ sm _ hstep hrest => by
    have hev : evalStepV2 p (detTraceV2 p s0 N) = .step sm := by
      rw [hN]; exact stepV2_iff_evalStepV2.mp hstep
    have hN1 : detTraceV2 p s0 (N + 1) = sm := detTraceV2_succ_eq hev
    let ⟨hend, hsteps⟩ := reachesV2N_detTraceV2 (N + 1) hN1 hrest
    refine ⟨?_, ?_⟩
    · have heq : N + (d + 1) = N + 1 + d := by
        rw [Nat.add_assoc, Nat.add_comm 1 d, ← Nat.add_assoc]
      rw [heq]; exact hend
    · intro j hj
      cases j with
      | zero =>
        rw [Nat.add_zero, hN1]
        exact stepV2_iff_evalStepV2.mpr hev
      | succ j' =>
        have hlt : j' < d := Nat.lt_of_succ_lt_succ hj
        have hs := hsteps j' hlt
        have he1 : N + 1 + j' = N + (j' + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 j']
        rw [he1] at hs
        exact hs

theorem divergesV2_iff {p : Program} {bIdx : DefId} {body : Body}
    {k : LocalId} {q : Query}
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    DivergesV2 p q ↔ DivergesV2 (compactProgUnitLocal p bIdx k) q := by
  let ⟨_, _, hok_fwd, hok_bwd⟩ := initStateV2_sim (q := q) hb hiso hnt
  let fuelOf : State → Nat := fun s =>
    match s.frames with
    | f1 :: _ =>
      match MirSemantics.getElem? body.basicBlocks f1.blockIdx with
      | some bb => bb.statements.length - f1.stmtIdx
      | none => 0
    | [] => 0
  have hfuel : ∀ s : State,
      match s.frames with
      | f1 :: _ =>
        match MirSemantics.getElem? body.basicBlocks f1.blockIdx with
        | some bb => bb.statements.length - f1.stmtIdx ≤ fuelOf s
        | none => True
      | [] => True := by
    intro s
    dsimp [fuelOf]
    cases s.frames with
    | nil => exact True.intro
    | cons f1 _ =>
      dsimp
      cases MirSemantics.getElem? body.basicBlocks f1.blockIdx with
      | none => exact True.intro
      | some _ => dsimp; exact Nat.le_refl _
  dsimp [DivergesV2]
  constructor
  · intro ⟨s1₀, hi1, tr1, htr0, htr_step⟩
    let ⟨s2₀, hi2, hsim0⟩ := hok_fwd s1₀ hi1
    let p' := compactProgUnitLocal p bIdx k
    have hstep_sim : ∀ m : Nat,
        ∃ idx : Nat, StateSimV2 body bIdx k (tr1 idx) (detTraceV2 p' s2₀ m) := by
      intro m
      induction m with
      | zero => exact ⟨0, by rw [htr0]; exact hsim0⟩
      | succ m ih =>
        let ⟨idx, hsim⟩ := ih
        let ⟨d, s1', hrn, _, hls⟩ :=
          skip_triples_to_lockstep_v2 hb hiso hnt (fuelOf (tr1 idx)) (tr1 idx) (detTraceV2 p' s2₀ m)
            (hfuel (tr1 idx)) hsim
        have hs1'_eq : tr1 (idx + d) = s1' :=
          detTraceV2_step_eq (trace := fun j => tr1 (idx + j)) (by rw [Nat.add_zero])
            (fun j => by rw [← Nat.add_assoc]; exact htr_step (idx + j)) hrn
        have hev1 : evalStepV2 p s1' = .step (tr1 (idx + d + 1)) := by
          rw [← hs1'_eq]; exact stepV2_iff_evalStepV2.mp (htr_step (idx + d))
        rw [hev1] at hls
        cases h2 : evalStepV2 p' (detTraceV2 p' s2₀ m) with
        | done _ => rw [h2] at hls; exact False.elim hls
        | fault _ => rw [h2] at hls; exact False.elim hls
        | step s2' =>
          rw [h2] at hls
          rw [detTraceV2_succ_eq h2]
          exact ⟨idx + d + 1, hls⟩
    refine ⟨s2₀, hi2, detTraceV2 p' s2₀, rfl, ?_⟩
    intro m
    let ⟨idx, hsim⟩ := hstep_sim m
    let ⟨d, s1', hrn, _, hls⟩ :=
      skip_triples_to_lockstep_v2 hb hiso hnt (fuelOf (tr1 idx)) (tr1 idx) (detTraceV2 p' s2₀ m)
        (hfuel (tr1 idx)) hsim
    have hs1'_eq : tr1 (idx + d) = s1' :=
      detTraceV2_step_eq (trace := fun j => tr1 (idx + j)) (by rw [Nat.add_zero])
        (fun j => by rw [← Nat.add_assoc]; exact htr_step (idx + j)) hrn
    have hev1 : evalStepV2 p s1' = .step (tr1 (idx + d + 1)) := by
      rw [← hs1'_eq]; exact stepV2_iff_evalStepV2.mp (htr_step (idx + d))
    rw [hev1] at hls
    cases h2 : evalStepV2 p' (detTraceV2 p' s2₀ m) with
    | done _ => rw [h2] at hls; exact False.elim hls
    | fault _ => rw [h2] at hls; exact False.elim hls
    | step s2' =>
      rw [detTraceV2_succ_eq h2]
      exact stepV2_iff_evalStepV2.mpr h2
  · intro ⟨s2₀, hi2, tr2, htr0, htr_step⟩
    let ⟨s1₀, hi1, hsim0⟩ := hok_bwd s2₀ hi2
    have hprefix : ∀ m : Nat,
        ∃ N : Nat,
          m ≤ N ∧
          StateSimV2 body bIdx k (detTraceV2 p s1₀ N) (tr2 m) ∧
          ∀ j, j < N → StepV2 p (detTraceV2 p s1₀ j) (.step (detTraceV2 p s1₀ (j + 1))) := by
      intro m
      induction m with
      | zero =>
        exact ⟨0, Nat.le_refl 0, by rw [htr0]; exact hsim0,
          fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
      | succ m ih =>
        let ⟨N, hle, hsim, hprev⟩ := ih
        let ⟨d, s1', hrn, _, hls⟩ :=
          skip_triples_to_lockstep_v2 hb hiso hnt (fuelOf (detTraceV2 p s1₀ N))
            (detTraceV2 p s1₀ N) (tr2 m) (hfuel (detTraceV2 p s1₀ N)) hsim
        let ⟨hNd, hNj⟩ := reachesV2N_detTraceV2 N rfl hrn
        have hev2 : evalStepV2 (compactProgUnitLocal p bIdx k) (tr2 m) = .step (tr2 (m + 1)) :=
          stepV2_iff_evalStepV2.mp (htr_step m)
        rw [hev2] at hls
        cases h1 : evalStepV2 p s1' with
        | done _ => rw [h1] at hls; exact False.elim hls
        | fault _ => rw [h1] at hls; exact False.elim hls
        | step s1_next =>
          rw [h1] at hls
          have hstep_Nd : evalStepV2 p (detTraceV2 p s1₀ (N + d)) = .step s1_next := by
            rw [hNd]; exact h1
          have hnext : detTraceV2 p s1₀ (N + d + 1) = s1_next := detTraceV2_succ_eq hstep_Nd
          refine ⟨N + d + 1, Nat.succ_le_succ (Nat.le_trans hle (Nat.le_add_right N d)),
            by rw [hnext]; exact hls, ?_⟩
          intro j hj
          cases Nat.lt_or_ge j N with
          | inl hltN => exact hprev j hltN
          | inr hgeN =>
            cases Nat.lt_or_ge j (N + d) with
            | inl hltNd =>
              have hrew : N + (j - N) = j := Nat.add_sub_of_le hgeN
              have hdiff_lt : j - N < d := by
                have hlt' : N + (j - N) < N + d := by rw [hrew]; exact hltNd
                have hcancel : ∀ k a b : Nat, k + a < k + b → a < b := by
                  intro k
                  induction k with
                  | zero =>
                    intro a b h
                    rw [Nat.zero_add, Nat.zero_add] at h
                    exact h
                  | succ k ihk =>
                    intro a b h
                    rw [Nat.succ_add, Nat.succ_add] at h
                    exact ihk a b (Nat.lt_of_succ_lt_succ h)
                exact hcancel N (j - N) d hlt'
              have hst := hNj (j - N) hdiff_lt
              rw [hrew] at hst
              exact hst
            | inr hgeNd =>
              have heq : j = N + d := Nat.le_antisymm (Nat.le_of_lt_succ hj) hgeNd
              subst heq
              rw [hnext]
              exact stepV2_iff_evalStepV2.mpr hstep_Nd
    refine ⟨s1₀, hi1, detTraceV2 p s1₀, rfl, fun n => ?_⟩
    let ⟨N, hle, _, hprev⟩ := hprefix (n + 1)
    exact hprev n (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle)

theorem single_local_compaction_equiv_v2
    (p : Program) (bIdx : DefId) (body : Body) (k : LocalId) (q : Query)
    (hb : MirSemantics.getElem? p.bodies bIdx = some body)
    (hiso : isIsolatedUnitMarkerLocal body k = true)
    (hnt : bodyHasNoTupleMarkerTriple body k = true) :
    let p' := compactProgUnitLocal p bIdx k
    (WellFormedV2 p q ↔ WellFormedV2 p' q) ∧
    (∀ out : TerminalOut, BehaviorV2 p q out ↔ BehaviorV2 p' q out) ∧
    (DivergesV2 p q ↔ DivergesV2 p' q) ∧
    (∀ fk : FaultKind,
      ReachesResultV2 p q (.fault fk) ↔ ReachesResultV2 p' q (.fault fk)) :=
  ⟨wellFormedV2_iff hb hiso hnt,
   behaviorV2_iff hb hiso hnt,
   divergesV2_iff hb hiso hnt,
   faultV2_iff hb hiso hnt⟩

theorem iterated_locals_compaction_equiv_v2
    (p : Program) (bIdx : DefId) (ks : List LocalId) (q : Query)
    (hall : allIsolatedUnitMarkerLocals p bIdx ks) :
    let p' := compactProgUnitLocals p bIdx ks
    (WellFormedV2 p q ↔ WellFormedV2 p' q) ∧
    (∀ out : TerminalOut, BehaviorV2 p q out ↔ BehaviorV2 p' q out) ∧
    (DivergesV2 p q ↔ DivergesV2 p' q) ∧
    (∀ fk : FaultKind,
      ReachesResultV2 p q (.fault fk) ↔ ReachesResultV2 p' q (.fault fk)) := by
  induction ks generalizing p with
  | nil =>
    exact ⟨Iff.rfl, fun _ => Iff.rfl, Iff.rfl, fun _ => Iff.rfl⟩
  | cons k rest ih =>
    let ⟨⟨body, hb, hiso, hnt⟩, hrest⟩ := hall
    have h1 := single_local_compaction_equiv_v2 p bIdx body k q hb hiso hnt
    have h2 := ih (compactProgUnitLocal p bIdx k) hrest
    exact ⟨Iff.trans h1.1 h2.1,
      fun out => Iff.trans (h1.2.1 out) (h2.2.1 out),
      Iff.trans h1.2.2.1 h2.2.2.1,
      fun fk => Iff.trans (h1.2.2.2 fk) (h2.2.2.2 fk)⟩

theorem hintMarkerV2Canary_holds :
    normalizeTupleMarkersBody hintMarkerV2CanaryBody 3 =
      hintMarkerV2UnitConstCanaryBody ∧
    isIsolatedUnitMarkerLocal hintMarkerV2CanaryBody 3 = true ∧
    compactBodyUnitLocal hintMarkerV2CanaryBody 3 =
      hintMarkerV2CanaryBaselineBody ∧
    isIsolatedUnitMarkerLocal hintMarkerV2UnitConstCanaryBody 3 = true ∧
    bodyHasNoTupleMarkerTriple hintMarkerV2UnitConstCanaryBody 3 = true ∧
    compactBodyUnitLocal hintMarkerV2UnitConstCanaryBody 3 =
      hintMarkerV2CanaryBaselineBody ∧
    BodyStaticAdmittedV2 hintMarkerV2CanaryProg hintMarkerV2CanaryBody = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.MirCorrespondence.HintCompactionV2

namespace Anneal.MirCorrespondence

open Trusted Trusted.MirAst Trusted.MirSemantics Trusted.Correspondence
open Anneal.MirCorrespondence.HintCompaction
open Anneal.MirCorrespondence.HintCompactionV2

/-- Complete top-level witness for
`Trusted.Correspondence.HintMarkerCompactionClaim` covering Clauses 1–2 (exact
3-step `evalStatementV2` + `evalStepV2` normalization), Clauses 3–4 (Profile v1
single-local and iterated compaction), Clauses 3v2–4v2 (Profile v2 single-local
and iterated compaction), and Clause 5 (Profile v1 and Profile v2 non-vacuity
canaries). -/
theorem hint_marker_compaction_claim_holds_base :
    (∀ (body : Body) (frame : FrameState) (mem : MemoryState)
        (callerMem : CallerMemory) (k : LocalId),
      0 < k →
      MirSemantics.getElem? body.locals k = some .unit →
      MirSemantics.getElem? frame.locals k = some .dead →
      ∃ frame₁ frame₂ : FrameState,
        evalStatementV2 body frame mem callerMem (.storageLive k) =
          .step { frames := [frame₁], callerMem := callerMem, mem := mem } ∧
        evalStatementV2 body frame₁ mem callerMem
            (.assign ⟨k, []⟩ (.aggregateTuple [])) =
          .step { frames := [frame₂], callerMem := callerMem, mem := mem } ∧
        evalStatementV2 body frame₁ mem callerMem
            (.assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩))) =
          .step { frames := [frame₂], callerMem := callerMem, mem := mem } ∧
        evalStatementV2 body frame₂ mem callerMem (.storageDead k) =
          .step { frames := [{ frame with stmtIdx := frame.stmtIdx + 3 }],
                  callerMem := callerMem, mem := mem }) ∧
    (∀ (p : Program) (bIdx : DefId) (body : Body) (k : LocalId) (q : Query),
      MirSemantics.getElem? p.bodies bIdx = some body →
      MirSemantics.getElem? body.locals k = some .unit →
      let pNorm := normalizeTupleMarkersProg p bIdx k
      (WellFormedV2 p q ↔ WellFormedV2 pNorm q) ∧
      (∀ out : TerminalOut, BehaviorV2 p q out ↔ BehaviorV2 pNorm q out) ∧
      (DivergesV2 p q ↔ DivergesV2 pNorm q) ∧
      (∀ fk : FaultKind,
        ReachesResultV2 p q (.fault fk) ↔
          ReachesResultV2 pNorm q (.fault fk)) ∧
      bodyHasNoTupleMarkerTriple (normalizeTupleMarkersBody body k) k = true ∧
      isIsolatedUnitMarkerLocal (normalizeTupleMarkersBody body k) k =
        isIsolatedUnitMarkerLocal body k ∧
      compactBodyUnitLocal (normalizeTupleMarkersBody body k) k =
        compactBodyUnitLocal body k) ∧
    (∀ (p : Program) (bIdx : DefId) (body : Body) (k : LocalId) (q : Query),
      MirSemantics.getElem? p.bodies bIdx = some body →
      isIsolatedUnitMarkerLocal body k = true →
      bodyHasNoTupleMarkerTriple body k = true →
      let p' := compactProgUnitLocal p bIdx k
      (WellFormed p q ↔ WellFormed p' q) ∧
      (∀ out : TerminalOut, Behavior p q out ↔ Behavior p' q out) ∧
      (Diverges p q ↔ Diverges p' q) ∧
      (∀ fk : FaultKind,
        ReachesResult p q (.fault fk) ↔ ReachesResult p' q (.fault fk))) ∧
    (∀ (p : Program) (bIdx : DefId) (ks : List LocalId) (q : Query),
      allIsolatedUnitMarkerLocals p bIdx ks →
      let p' := compactProgUnitLocals p bIdx ks
      (WellFormed p q ↔ WellFormed p' q) ∧
      (∀ out : TerminalOut, Behavior p q out ↔ Behavior p' q out) ∧
      (Diverges p q ↔ Diverges p' q) ∧
      (∀ fk : FaultKind,
        ReachesResult p q (.fault fk) ↔ ReachesResult p' q (.fault fk))) ∧
    (∀ (p : Program) (bIdx : DefId) (body : Body) (k : LocalId) (q : Query),
      MirSemantics.getElem? p.bodies bIdx = some body →
      isIsolatedUnitMarkerLocal body k = true →
      bodyHasNoTupleMarkerTriple body k = true →
      let p' := compactProgUnitLocal p bIdx k
      (WellFormedV2 p q ↔ WellFormedV2 p' q) ∧
      (∀ out : TerminalOut, BehaviorV2 p q out ↔ BehaviorV2 p' q out) ∧
      (DivergesV2 p q ↔ DivergesV2 p' q) ∧
      (∀ fk : FaultKind,
        ReachesResultV2 p q (.fault fk) ↔ ReachesResultV2 p' q (.fault fk))) ∧
    (∀ (p : Program) (bIdx : DefId) (ks : List LocalId) (q : Query),
      allIsolatedUnitMarkerLocals p bIdx ks →
      let p' := compactProgUnitLocals p bIdx ks
      (WellFormedV2 p q ↔ WellFormedV2 p' q) ∧
      (∀ out : TerminalOut, BehaviorV2 p q out ↔ BehaviorV2 p' q out) ∧
      (DivergesV2 p q ↔ DivergesV2 p' q) ∧
      (∀ fk : FaultKind,
        ReachesResultV2 p q (.fault fk) ↔ ReachesResultV2 p' q (.fault fk))) ∧
    (normalizeTupleMarkersBody hintMarkerCanaryBody 2 =
        hintMarkerUnitConstCanaryBody ∧
      isIsolatedUnitMarkerLocal hintMarkerCanaryBody 2 = true ∧
      compactBodyUnitLocal hintMarkerCanaryBody 2 =
        hintMarkerCanaryBaselineBody ∧
      isIsolatedUnitMarkerLocal hintMarkerUnitConstCanaryBody 2 = true ∧
      bodyHasNoTupleMarkerTriple hintMarkerUnitConstCanaryBody 2 = true ∧
      compactBodyUnitLocal hintMarkerUnitConstCanaryBody 2 =
        hintMarkerCanaryBaselineBody ∧
      normalizeTupleMarkersBody hintMarkerV2CanaryBody 3 =
        hintMarkerV2UnitConstCanaryBody ∧
      isIsolatedUnitMarkerLocal hintMarkerV2CanaryBody 3 = true ∧
      compactBodyUnitLocal hintMarkerV2CanaryBody 3 =
        hintMarkerV2CanaryBaselineBody ∧
      isIsolatedUnitMarkerLocal hintMarkerV2UnitConstCanaryBody 3 = true ∧
      bodyHasNoTupleMarkerTriple hintMarkerV2UnitConstCanaryBody 3 = true ∧
      compactBodyUnitLocal hintMarkerV2UnitConstCanaryBody 3 =
        hintMarkerV2CanaryBaselineBody ∧
      BodyStaticAdmittedV2 hintMarkerV2CanaryProg hintMarkerV2CanaryBody = true) :=
  ⟨evalStatementV2_unit_marker_triple,
   normalizeTupleMarkersProg_equiv_v2,
   single_local_compaction_equiv,
   iterated_locals_compaction_equiv,
   single_local_compaction_equiv_v2,
   iterated_locals_compaction_equiv_v2,
   ⟨hintMarkerCanary_holds.1,
    hintMarkerCanary_holds.2.1,
    hintMarkerCanary_holds.2.2.1,
    hintMarkerCanary_holds.2.2.2.1,
    hintMarkerCanary_holds.2.2.2.2.1,
    hintMarkerCanary_holds.2.2.2.2.2,
    hintMarkerV2Canary_holds⟩⟩

end Anneal.MirCorrespondence
