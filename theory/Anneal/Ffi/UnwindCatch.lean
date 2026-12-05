-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.Data.List.Basic
public import Trusted.Framework
public import Trusted.Framework.Link
public import Anneal.Framework.AssuranceConservation

public section

/-!
# Generic Cross-Language Unwind-Catching Outcome Transformer
(`Anneal.Ffi.UnwindCatch`)

Zero-TCB Pass-1 proof library over `Trusted.Framework` and
`Trusted.Framework.Link` for foreign-boundary wrappers that intercept an
unwinding callee (such as a throwing managed upcall or a C++/Rust unwinding
export wrapped in `catch_unwind` or an exception boundary) and translate
`.unwound` outcomes into normal `.returned` error states for `noUnwind = true`
callers:

1. **Outcome transformer (`withUnwindCatch`):** Maps `.returned` and `.aborted`
   unchanged while translating `.unwound m` to
   `.returned (catchReturn m) (catchMem m)`. Proves `.unwound` elimination
   (`withUnwindCatch_never_unwound`), idempotence
   (`withUnwindCatch_idempotent`), and abort preservation
   (`withUnwindCatch_preserves_aborted`).
2. **Panic-strategy awareness (`ForeignPanicStrategy`, `catchEffective`):**
   Distinguishes unwinding runtimes (`.unwind`) from aborting runtimes
   (`.abort`, `.immediateAbort`) where a panic produces `.aborted` rather than
   `.unwound` and therefore bypasses unwind catching
   (`abort_strategy_bypasses_unwindCatch`).
3. **`SimConv` and callee-contract lifting (`simConvWithUnwindCatch`,
   `caughtCalleeContract`):** Lifts a potentially unwinding callee contract
   (`noUnwind = false`) and base calling convention through an unwind-catching
   boundary (`noUnwind = true`) whose `postReturn` accepts both normal returns
   and caught-unwind error states (paired with the linking bridge theorem
   `Anneal.Framework.UnwindCatchLink.stubDischarged_withUnwindCatch`).

Every definition is non-recursive with exhaustive constructor matching (`0`
`._unsafe_rec`, `0` `_sparseCasesOn`, `axioms ⊆ [propext]`).
-/

namespace Anneal.Ffi.UnwindCatch

open Trusted.Framework Anneal.Framework.AssuranceConservation

/-- Foreign-boundary panic/exception runtime strategy. Under `.unwind`, panics
or exceptions cross frames as `.unwound` outcomes interceptable by
`withUnwindCatch`; under `.abort` or `.immediateAbort`, panics terminate
directly as `.aborted` outcomes and bypass unwind-catching wrappers. -/
inductive ForeignPanicStrategy where
  | unwind
  | abort
  | immediateAbort

/-- Return `true` iff an unwind-catching wrapper can intercept panics under
`strat` (exhaustive 3-arm match). -/
@[expose] def catchEffective : ForeignPanicStrategy → Bool
  | .unwind         => true
  | .abort          => false
  | .immediateAbort => false

/-- Outcome produced by a panic/exception event under `strat` in memory `m`. -/
@[expose] def panicOutcome {Ret Mem : Type} (strat : ForeignPanicStrategy)
    (m : Mem) : TerminalOutcome Ret Mem :=
  match strat with
  | .unwind         => .unwound m
  | .abort          => .aborted m
  | .immediateAbort => .aborted m

/-- Translate `.unwound m` outcomes into
`.returned (catchReturn m) (catchMem m)` while passing `.returned` and
`.aborted` through unchanged. -/
@[expose] def withUnwindCatch {Ret Mem : Type}
    (catchReturn : Mem → Ret) (catchMem : Mem → Mem)
    (out : TerminalOutcome Ret Mem) : TerminalOutcome Ret Mem :=
  match out with
  | .returned r m => .returned r m
  | .unwound m    => .returned (catchReturn m) (catchMem m)
  | .aborted m    => .aborted m

/-- `withUnwindCatch` leaves normal returns unchanged. -/
theorem withUnwindCatch_preserves_returned {Ret Mem : Type}
    (catchReturn : Mem → Ret) (catchMem : Mem → Mem)
    (r : Ret) (m : Mem) :
    withUnwindCatch catchReturn catchMem (.returned r m) = .returned r m :=
  rfl

/-- `withUnwindCatch` leaves aborts unchanged. -/
theorem withUnwindCatch_preserves_aborted {Ret Mem : Type}
    (catchReturn : Mem → Ret) (catchMem : Mem → Mem)
    (m : Mem) :
    withUnwindCatch catchReturn catchMem (.aborted m) = .aborted m :=
  rfl

/-- `withUnwindCatch` eliminates all `.unwound` outcomes. -/
theorem withUnwindCatch_never_unwound {Ret Mem : Type}
    (catchReturn : Mem → Ret) (catchMem : Mem → Mem)
    (out : TerminalOutcome Ret Mem) (m : Mem) :
    withUnwindCatch catchReturn catchMem out ≠ .unwound m := by
  cases out with
  | returned _ _ => intro h; cases h
  | unwound _    => intro h; cases h
  | aborted _    => intro h; cases h

/-- Applying `withUnwindCatch` twice is identical to applying it once. -/
theorem withUnwindCatch_idempotent {Ret Mem : Type}
    (catchReturn : Mem → Ret) (catchMem : Mem → Mem)
    (out : TerminalOutcome Ret Mem) :
    withUnwindCatch catchReturn catchMem
      (withUnwindCatch catchReturn catchMem out) =
    withUnwindCatch catchReturn catchMem out := by
  cases out with
  | returned _ _ => rfl
  | unwound _    => rfl
  | aborted _    => rfl

/-- Under `.unwind`, `withUnwindCatch` intercepts a panic outcome into a normal
return. -/
theorem unwind_strategy_caught_by_unwindCatch {Ret Mem : Type}
    (catchReturn : Mem → Ret) (catchMem : Mem → Mem) (m : Mem) :
    withUnwindCatch catchReturn catchMem
      (panicOutcome (Ret := Ret) .unwind m) =
    .returned (catchReturn m) (catchMem m) :=
  rfl

/-- Under any non-unwinding panic strategy (`catchEffective strat = false`,
covering `.abort` and `.immediateAbort`), `withUnwindCatch` cannot intercept a
panic: it still exits as `.aborted m`. -/
theorem abort_strategy_bypasses_unwindCatch {Ret Mem : Type}
    (strat : ForeignPanicStrategy)
    (hNoCatch : catchEffective strat = false)
    (catchReturn : Mem → Ret) (catchMem : Mem → Mem) (m : Mem) :
    withUnwindCatch catchReturn catchMem
      (panicOutcome (Ret := Ret) strat m) = .aborted m := by
  cases strat with
  | unwind         => cases hNoCatch
  | abort          => rfl
  | immediateAbort => rfl

/-- Wrap a callee's `produces` relation with `withUnwindCatch`, yielding the
exact outcome relation observed by a caller behind an unwind-catching adapter.
-/
@[expose] def producesWithUnwindCatch {Prog Query Ret Mem : Type}
    (produces : Prog → Query → TerminalOutcome Ret Mem → Prop)
    (catchReturn : Mem → Ret) (catchMem : Mem → Mem)
    (prog : Prog) (q : Query) (out : TerminalOutcome Ret Mem) : Prop :=
  ∃ rawOut, produces prog q rawOut ∧
    out = withUnwindCatch catchReturn catchMem rawOut

/-- Soundness of outcome-level unwind catching: if every raw return satisfies
`postRet` and every raw unwind satisfies `postUnw`, then the wrapped execution
never unwinds, preserves normal returns, converts raw unwinds into caught
returns satisfying `postUnw`, and preserves aborts unchanged. -/
theorem producesWithUnwindCatch_sound {Prog Query Ret Mem : Type}
    {produces : Prog → Query → TerminalOutcome Ret Mem → Prop}
    {catchReturn : Mem → Ret} {catchMem : Mem → Mem}
    {prog : Prog} {q : Query}
    {postRet : Ret → Mem → Prop}
    {postUnw : Mem → Prop}
    {postAbt : Mem → Prop}
    (hRawRet : ∀ r m, produces prog q (.returned r m) → postRet r m)
    (hRawUnw : ∀ m, produces prog q (.unwound m) → postUnw m)
    (hRawAbt : ∀ m, produces prog q (.aborted m) → postAbt m) :
    (∀ m, ¬ producesWithUnwindCatch produces catchReturn catchMem prog q
        (.unwound m)) ∧
    (∀ r m, producesWithUnwindCatch produces catchReturn catchMem prog q
        (.returned r m) →
      postRet r m ∨
      ∃ m0, postUnw m0 ∧ r = catchReturn m0 ∧ m = catchMem m0) ∧
    (∀ m, producesWithUnwindCatch produces catchReturn catchMem prog q
        (.aborted m) →
      postAbt m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hProd
    cases hProd with
    | intro raw hBoth =>
      exact withUnwindCatch_never_unwound catchReturn catchMem raw m
        hBoth.2.symm
  · intro r m hProd
    cases hProd with
    | intro raw hBoth =>
      cases raw with
      | returned r0 m0 =>
        have hEq := hBoth.2
        dsimp only [withUnwindCatch] at hEq
        injection hEq with hR hM
        rw [hR, hM]
        exact Or.inl (hRawRet r0 m0 hBoth.1)
      | unwound m0 =>
        have hEq := hBoth.2
        dsimp only [withUnwindCatch] at hEq
        injection hEq with hR hM
        exact Or.inr ⟨m0, hRawUnw m0 hBoth.1, hR, hM⟩
      | aborted _ =>
        have hEq := hBoth.2
        dsimp only [withUnwindCatch] at hEq
        cases hEq
  · intro m hProd
    cases hProd with
    | intro raw hBoth =>
      cases raw with
      | returned _ _ =>
        have hEq := hBoth.2
        dsimp only [withUnwindCatch] at hEq
        cases hEq
      | unwound _ =>
        have hEq := hBoth.2
        dsimp only [withUnwindCatch] at hEq
        cases hEq
      | aborted m0 =>
        have hEq := hBoth.2
        dsimp only [withUnwindCatch] at hEq
        injection hEq with hM
        rw [hM]
        exact hRawAbt m0 hBoth.1

private theorem str_ne_of_byteLen {a b : String}
    (hNe : Nat.beq a.toByteArray.data.toList.length
      b.toByteArray.data.toList.length = false) : a ≠ b := by
  intro hEq
  subst hEq
  have hRefl :
      Nat.beq a.toByteArray.data.toList.length
        a.toByteArray.data.toList.length = true :=
    Anneal.InitLemmas.nat_beq_refl _
  rw [hNe] at hRefl
  cases hRefl

/-- Collision-free string encoding of an `OracleGrade` preserving both the
grade constructor (`.unbridged`, `.forwardSim`, `.biFaultEquiv`) and its
identifier payload (`oracleGradeTag_inj`). -/
@[expose] def oracleGradeTag : OracleGrade → String
  | .unbridged pid    => pairTagStr "unbridged" pid
  | .forwardSim oid   => pairTagStr "forwardSim" oid
  | .biFaultEquiv oid => pairTagStr "biFaultEquiv" oid

/-- `oracleGradeTag` is unconditionally injective across all `OracleGrade`
constructors and identifier payloads. -/
theorem oracleGradeTag_inj {g1 g2 : OracleGrade}
    (h : oracleGradeTag g1 = oracleGradeTag g2) : g1 = g2 := by
  cases g1 with
  | unbridged p1 =>
    cases g2 with
    | unbridged p2 =>
      have ⟨_, hP⟩ := pairTagStr_inj h
      rw [hP]
    | forwardSim _ =>
      have ⟨hK, _⟩ := pairTagStr_inj h
      exact False.elim (str_ne_of_byteLen rfl hK)
    | biFaultEquiv _ =>
      have ⟨hK, _⟩ := pairTagStr_inj h
      exact False.elim (str_ne_of_byteLen rfl hK)
  | forwardSim o1 =>
    cases g2 with
    | unbridged _ =>
      have ⟨hK, _⟩ := pairTagStr_inj h
      exact False.elim (str_ne_of_byteLen rfl hK)
    | forwardSim o2 =>
      have ⟨_, hO⟩ := pairTagStr_inj h
      rw [hO]
    | biFaultEquiv _ =>
      have ⟨hK, _⟩ := pairTagStr_inj h
      exact False.elim (str_ne_of_byteLen rfl hK)
  | biFaultEquiv o1 =>
    cases g2 with
    | unbridged _ =>
      have ⟨hK, _⟩ := pairTagStr_inj h
      exact False.elim (str_ne_of_byteLen rfl hK)
    | forwardSim _ =>
      have ⟨hK, _⟩ := pairTagStr_inj h
      exact False.elim (str_ne_of_byteLen rfl hK)
    | biFaultEquiv o2 =>
      have ⟨_, hO⟩ := pairTagStr_inj h
      rw [hO]

/-- Base convention identifier tag embedded into `unwindCatchConvId`: encodes
the full pair `(base.grade, base.convId)` via `pairTagStr` and
`oracleGradeTag`, preserving the grade constructor, grade identifier, and
`base.convId` with zero collisions across bridged and unbridged bases. -/
@[expose] def unwindCatchBaseTag
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame) : String :=
  pairTagStr (oracleGradeTag base.grade) base.convId

/-- Composite convention identifier for an unwind-catching adapter wrapping
`base`: encodes `(unwindCatchBaseTag base, adapterConvId)` via
`AssuranceConservation.pairTagStr`, which is unconditionally injective on the
entire triple `(base.grade, base.convId, adapterConvId)`
(`unwindCatchConvId_inj`) and non-empty (`unwindCatchConvId_ne_empty`) with
zero character restrictions. Note that on raw `CrossLangLinkedTheorem` paths
the base convention is recorded inside this composite ID rather than as a
separate gap entry; use
`Anneal.Framework.UnwindCatchLink.CrossLangLinkedWithUnwindCatch` (non-DAG) or
`unwindCatchEdgeGaps` with
`Anneal.Framework.UnwindCatchLink.DagEdgeDischargedWithUnwindCatch` (DAG) to
preserve `base.disclosedGaps` as separate structured `DisclosedGap` entries
and enforce base-grade and callee-model licensing. -/
@[expose] def unwindCatchConvId
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String) : String :=
  pairTagStr (unwindCatchBaseTag base) adapterConvId

/-- Unconditional injectivity of `unwindCatchConvId` across the full triple
`(base.grade, base.convId, adapterConvId)` via `pairTagStr_inj` and
`oracleGradeTag_inj`. -/
theorem unwindCatchConvId_inj
    {SigA1 QA1 RA1 MA1 SigB1 QB1 RB1 MB1 Frame1 : Type}
    {SigA2 QA2 RA2 MA2 SigB2 QB2 RB2 MB2 Frame2 : Type}
    {base1 : SimConv SigA1 QA1 RA1 MA1 SigB1 QB1 RB1 MB1 Frame1}
    {base2 : SimConv SigA2 QA2 RA2 MA2 SigB2 QB2 RB2 MB2 Frame2}
    {a1 a2 : String}
    (hEq : unwindCatchConvId base1 a1 = unwindCatchConvId base2 a2) :
    base1.grade = base2.grade ∧ base1.convId = base2.convId ∧ a1 = a2 := by
  have ⟨hBase, hA⟩ := pairTagStr_inj hEq
  have ⟨hGradeTag, hConv⟩ := pairTagStr_inj hBase
  exact ⟨oracleGradeTag_inj hGradeTag, hConv, hA⟩

/-- `unwindCatchConvId` is unconditionally non-empty (`≠ ""`). -/
theorem unwindCatchConvId_ne_empty
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String) :
    unwindCatchConvId base adapterConvId ≠ "" :=
  fun hEq =>
    pairTagStr_ne_emptyStr (unwindCatchBaseTag base) adapterConvId
      (Eq.trans hEq (string_eq_of_byteList_eq rfl))

private theorem natUnaryBytes_length_uc :
    ∀ (n : Nat), (natUnaryBytes n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (natUnaryBytes_length_uc n)

private theorem pairTagStr_byteLen_uc (s1 s2 : String) :
    (pairTagStr s1 s2).toByteArray.data.toList.length =
      s1.toByteArray.data.toList.length +
        (s1.toByteArray.data.toList.length +
          s2.toByteArray.data.toList.length + 1) := by
  rw [pairTagStr_bytes_eq, List.length_append, natUnaryBytes_length_uc]
  change s1.toByteArray.data.toList.length +
      ((s1.toByteArray.data.toList ++ s2.toByteArray.data.toList).length + 1) =
    _
  rw [List.length_append]

/-- Algebraic UTF-8 byte length of `unwindCatchConvId base adapterConvId`
(avoids unfolding nested `pairTagStr` unary frames during kernel reduction). -/
@[expose] def unwindCatchConvIdByteLen
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String) : Nat :=
  let gLen := match base.grade with
    | .unbridged pid    => 9 + (9 + pid.toByteArray.data.toList.length + 1)
    | .forwardSim oid   => 10 + (10 + oid.toByteArray.data.toList.length + 1)
    | .biFaultEquiv oid => 12 + (12 + oid.toByteArray.data.toList.length + 1)
  let bLen := gLen + (gLen + base.convId.toByteArray.data.toList.length + 1)
  bLen + (bLen + adapterConvId.toByteArray.data.toList.length + 1)

theorem unwindCatchConvId_byteLen
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String) :
    (unwindCatchConvId base adapterConvId).toByteArray.data.toList.length =
      unwindCatchConvIdByteLen base adapterConvId := by
  unfold unwindCatchConvId unwindCatchBaseTag unwindCatchConvIdByteLen
  rw [pairTagStr_byteLen_uc, pairTagStr_byteLen_uc]
  cases base.grade with
  | unbridged pid =>
    unfold oracleGradeTag
    rw [pairTagStr_byteLen_uc]
    rfl
  | forwardSim oid =>
    unfold oracleGradeTag
    rw [pairTagStr_byteLen_uc]
    rfl
  | biFaultEquiv oid =>
    unfold oracleGradeTag
    rw [pairTagStr_byteLen_uc]
    rfl

/-- Prove `unwindCatchConvId base adapterConvId ≠ other` via algebraic byte
lengths without unfolding `pairTagStr`. -/
theorem unwindCatchConvId_ne_of_len_ne
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId other : String) {otherLen : Nat}
    (hOther : other.toByteArray.data.toList.length = otherLen)
    (hNe : Nat.beq (unwindCatchConvIdByteLen base adapterConvId) otherLen =
      false) :
    unwindCatchConvId base adapterConvId ≠ other := by
  intro hEq
  have hLen :=
    congrArg (fun s : String => s.toByteArray.data.toList.length) hEq
  rw [unwindCatchConvId_byteLen, hOther] at hLen
  rw [hLen] at hNe
  have hRefl := Anneal.InitLemmas.nat_beq_refl otherLen
  rw [hNe] at hRefl
  cases hRefl

/-- Lift a base `SimConv` through an unwind-catching return adapter named
`adapterConvId`: `relReturn` accepts both normal callee returns (via
`base.relReturn`) and caught callee unwinds encoded via `catchRetRel`
(`Frame → MB → RA → MA → Prop`), while `relUnwind` becomes uninhabited
(`False`) since the wrapped boundary never unwinds into the caller.

Because `catchRetRel` is an arbitrary Pass-1 adapter relation not certified by
a Pass-2 correspondence proof, the lifted convention is unconditionally
downgraded to `.unbridged (unwindCatchConvId base adapterConvId)` so
`SimConv.disclosedGaps` always discloses the adapter and embeds
`unwindCatchBaseTag base` rather than presenting an uncertified wrapper as a
bridged `.forwardSim` or `.biFaultEquiv` certificate.

Caveat on `OracleGrade.licenses`: in `Trusted.Framework`,
`OracleGrade.licenses (.unbridged _) .termination = true`, whereas
`OracleGrade.licenses (.forwardSim _) .termination = false`. Passing a bare
`simConvWithUnwindCatch` over a `.forwardSim` base into raw
`CrossLangLinkedTheorem` would therefore newly license `.termination` that the
base certificate did not license. Always link through
`Anneal.Framework.UnwindCatchLink.CrossLangLinkedWithUnwindCatch` (non-DAG) or
`Anneal.Framework.UnwindCatchLink.DagEdgeDischargedWithUnwindCatch` (DAG),
which enforce both `base.grade` and `MB0.oracleGrade` licensing (and retain
`base.disclosedGaps` as separate entries in DAG edge ledgers via
`unwindCatchEdgeGaps`). -/
@[expose] def simConvWithUnwindCatch
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String)
    (catchRetRel : Frame → MB → RA → MA → Prop) :
    SimConv SigA QA RA MA SigB QB (TerminalOutcome RB MB) MB Frame :=
  { convId    := unwindCatchConvId base adapterConvId
    grade     := .unbridged (unwindCatchConvId base adapterConvId)
    abiCompat := base.abiCompat
    relQuery  := base.relQuery
    relReturn := fun frame outB mb ra ma =>
      match outB with
      | .returned rb mb' => mb' = mb ∧ base.relReturn frame rb mb ra ma
      | .unwound mb'     => mb' = mb ∧ catchRetRel frame mb ra ma
      | .aborted _       => False
    relUnwind := fun _ _ _ => False
    relAbort  := base.relAbort }

/-- `simConvWithUnwindCatch` unconditionally discloses
`.unbridgedSemantics (unwindCatchConvId base adapterConvId)` (always embedding
`unwindCatchBaseTag base`), even when `base.grade` was bridged. -/
theorem simConvWithUnwindCatch_disclosedGaps
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String)
    (catchRetRel : Frame → MB → RA → MA → Prop) :
    (simConvWithUnwindCatch base adapterConvId catchRetRel).disclosedGaps =
      [.unbridgedSemantics (unwindCatchConvId base adapterConvId)] :=
  rfl

/-- Even when `base.grade` is bridged (`.forwardSim` or `.biFaultEquiv`),
`simConvWithUnwindCatch` never retains a bridged grade. -/
theorem simConvWithUnwindCatch_never_bridged
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String)
    (catchRetRel : Frame → MB → RA → MA → Prop)
    (oid : String) :
    (simConvWithUnwindCatch base adapterConvId catchRetRel).grade ≠
      .forwardSim oid ∧
    (simConvWithUnwindCatch base adapterConvId catchRetRel).grade ≠
      .biFaultEquiv oid :=
  ⟨fun h => OracleGrade.noConfusion h, fun h => OracleGrade.noConfusion h⟩

/-- Combined edge-gap ledger for an unwind-catching adapter wrapping `base`:
preserves every gap in `base.disclosedGaps` AND unconditionally appends
`.unbridgedSemantics (unwindCatchConvId base adapterConvId)`. -/
@[expose] def unwindCatchEdgeGaps
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String) : List DisclosedGap :=
  base.disclosedGaps ++
    [.unbridgedSemantics (unwindCatchConvId base adapterConvId)]

private theorem mem_append_left_aux {α : Type} {x : α} {ys : List α} :
    ∀ {xs : List α}, x ∈ xs → x ∈ xs ++ ys
  | [], h => by cases h
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: _, List.Mem.tail _ h => List.Mem.tail _ (mem_append_left_aux h)

private theorem mem_append_right_aux {α : Type} {x : α} {ys : List α}
    (hy : x ∈ ys) : ∀ (xs : List α), x ∈ xs ++ ys
  | [] => hy
  | _ :: tl => List.Mem.tail _ (mem_append_right_aux hy tl)

/-- Every gap disclosed by `base` is preserved in `unwindCatchEdgeGaps`. -/
theorem mem_unwindCatchEdgeGaps_base
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String) {g : DisclosedGap}
    (hBase : g ∈ base.disclosedGaps) :
    g ∈ unwindCatchEdgeGaps base adapterConvId :=
  mem_append_left_aux hBase

/-- The adapter's composite `.unbridgedSemantics` gap is always present in
`unwindCatchEdgeGaps`. -/
theorem mem_unwindCatchEdgeGaps_adapter
    {SigA QA RA MA SigB QB RB MB Frame : Type}
    (base : SimConv SigA QA RA MA SigB QB RB MB Frame)
    (adapterConvId : String) :
    .unbridgedSemantics (unwindCatchConvId base adapterConvId) ∈
      unwindCatchEdgeGaps base adapterConvId :=
  mem_append_right_aux (List.Mem.head _) base.disclosedGaps

/-- Lift a potentially unwinding callee contract (`noUnwind = false`) to a
non-unwinding caught-outcome contract (`noUnwind = true`) over
`TerminalOutcome RB MB`, preserving `terminates`, `noAbort`, `safetyPre`,
`behaviorPre`, and `postAbort`. -/
@[expose] def caughtCalleeContract {QB RB MB : Type}
    (c : FnContract QB RB MB) :
    FnContract QB (TerminalOutcome RB MB) MB :=
  { safetyPre   := c.safetyPre
    behaviorPre := c.behaviorPre
    postReturn  := fun qb outB mb =>
      match outB with
      | .returned rb mb' => mb' = mb ∧ c.postReturn qb rb mb
      | .unwound mb'     =>
          c.effects.noUnwind = false ∧ mb' = mb ∧ c.postUnwind qb mb
      | .aborted _       => False
    postUnwind  := fun _ _ => False
    postAbort   := c.postAbort
    effects     := {
      terminates := c.effects.terminates
      noUnwind   := true
      noAbort    := c.effects.noAbort
    } }

end Anneal.Ffi.UnwindCatch

end
