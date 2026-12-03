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
public import Init.SimpLemmas
public import Init.Data.Nat.Basic
public import Init.Data.Nat.Div.Basic
public import Init.Data.Nat.Bitwise.Basic
public import Init.Data.Int.Basic
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import Anneal.InitLemmas
public import Anneal.NatBitwise
public import Anneal.BitTrieLrat
public import Anneal.BitVec
public import Anneal.BitVecArith

public section

/-!
# `BitVec 64` `srai` LRAT/RUP Certificate Canaries (`SraiCanaries`)

Zero-TCB, Pass-1-pure (`prelude` + locked `Init.*` only, `0` `._unsafe_rec`,
`0` `partial`, `0` `omega`, `0` `bv_decide`, `0` `_sparseCasesOn`, axioms
`⊆ {propext}`) canary suite for `Anneal.BitTrieLrat`:

- Bit-blasts the `BitVec 64` arithmetic right shift / sign-extension
  bit equivalence
  `ashr x 56 = signExtend 64 (setWidth 8 (ushr x 56))` across payload bits
  `0..7` (`x[56..63]`) plus the representative sign-extension bit `8` into
  a 71-clause, 43-variable CNF (well within `maxRecDepth = 512`), replays a
  20-step `RupStep` UNSAT certificate (including `.del` reclamation) through
  `Anneal.BitTrieLrat.checkRupProof` by `rfl`, reduces bits `9..63` to bit
  `8` via direct `getLsbD_ashr`/`getLsbD_signExtend` rewriting outside the
  certificate, and proves the universal `BitVec 64` equality for all
  64 bits with `0` `bv_decide`.
- Negative controls verifying fail-closed rejection of corrupted hint IDs,
  non-unit hints, truncated hint chains, missing empty-clause derivations,
  and non-equivalent logical-vs-arithmetic right shift (`ushr` vs `ashr`).
-/

namespace Anneal.BitTrieLrat.SraiCanaries

open Anneal.BitTrieLrat
open Anneal.InitLemmas

/-! ## `BitVec 64` `srai` LRAT/RUP UNSAT Certificate Canaries -/

/-- Variable IDs for the `BitVec 64` `srai x 56` / sign-extension miter
(`43` variables total, `9` bit lanes: lanes `0..7` for the shifted upper byte
`x[56..63]` and lane `8` for representative sign-extension bit `8`; bits
`9..63` reduce to bit `8` outside the certificate):
- `0..7`: input upper byte `x[56 + k]` (`k = 0..7`, with `k = 7` being `msb x`)
- `8..15`: extracted slice `hi[k] = setWidth 8 (ushr x 56)` (`k = 0..7`)
- `16..24`: `lhs[m]` = bit `m` of `ashr x 56` (`m = 0..8`)
- `25..33`: `rhs[m]` = bit `m` of `signExtend 64 hi` (`m = 0..8`)
- `34..42`: miter mismatch flag `diff[m] -> (lhs[m] XOR rhs[m])`
  (`m = 0..8`). -/
@[expose] def varXHi (k : Nat) : Nat := k
@[expose] def varHi (k : Nat) : Nat := 8 + k
@[expose] def varLhs (m : Nat) : Nat := 16 + m
@[expose] def varRhs (m : Nat) : Nat := 25 + m
@[expose] def varDiff (m : Nat) : Nat := 34 + m

/-- Slice index in `0..7` feeding lane `m ∈ 0..8`: `m` for payload lanes
`0..7`, and sign-bit index `7` for sign-extension lane `8`. -/
@[expose] def srai56LaneSrc (m : Nat) : Nat :=
  match Nat.blt m 8 with
  | true => m
  | false => 7

/-- Block 0 (clause IDs `0..15`): `hi[k] ↔ x[56 + k]` for `k = 0..7`. -/
@[expose] def mkHiClauses (count start : Nat) : List Clause :=
  @Nat.rec (fun _ => Nat → List Clause)
    (fun _ => [])
    (fun _ ih k =>
      [mkLit (varHi k) false, mkLit (varXHi k) true] ::
      [mkLit (varHi k) true, mkLit (varXHi k) false] ::
      ih (k + 1))
    count start

/-- Block 1 (clause IDs `16..33`): `lhs[m] ↔ x[56 + srai56LaneSrc m]` for
`m = 0..8` (`ashr x 56` payload bits `0..7` and sign-extension bit `8`). -/
@[expose] def mkLhsClauses (count start : Nat) : List Clause :=
  @Nat.rec (fun _ => Nat → List Clause)
    (fun _ => [])
    (fun _ ih m =>
      let s := srai56LaneSrc m
      [mkLit (varLhs m) false, mkLit (varXHi s) true] ::
      [mkLit (varLhs m) true, mkLit (varXHi s) false] ::
      ih (m + 1))
    count start

/-- Block 2 (clause IDs `34..51`): `rhs[m] ↔ hi[srai56LaneSrc m]` for `m = 0..8`
(`signExtend 64 hi` payload bits `0..7` and sign-extension bit `8`). -/
@[expose] def mkRhsClauses (count start : Nat) : List Clause :=
  @Nat.rec (fun _ => Nat → List Clause)
    (fun _ => [])
    (fun _ ih m =>
      let s := srai56LaneSrc m
      [mkLit (varRhs m) false, mkLit (varHi s) true] ::
      [mkLit (varRhs m) true, mkLit (varHi s) false] ::
      ih (m + 1))
    count start

/-- Block 3 (clause IDs `52..69`): miter XOR `diff[m] → (lhs[m] ≠ rhs[m])`
for `m = 0..8`. -/
@[expose] def mkMiterXorClauses (count start : Nat) : List Clause :=
  @Nat.rec (fun _ => Nat → List Clause)
    (fun _ => [])
    (fun _ ih m =>
      [mkLit (varDiff m) false, mkLit (varLhs m) true, mkLit (varRhs m) true] ::
      [mkLit (varDiff m) false, mkLit (varLhs m) false, mkLit (varRhs m) false] ::
      ih (m + 1))
    count start

/-- Block 4 (clause ID `70`): miter disjunction `[diff[0], ..., diff[8]]`. -/
@[expose] def mkMiterDisjClause (count start : Nat) : Clause :=
  @Nat.rec (fun _ => Nat → Clause)
    (fun _ => [])
    (fun _ ih m => mkLit (varDiff m) true :: ih (m + 1))
    count start

/-- Complete 71-clause bit-blasted miter CNF encoding the negation of
`∀ x : BitVec 64, ashr x 56 = signExtend 64 (setWidth 8 (ushr x 56))`. -/
@[expose] def srai64Cnf : List Clause :=
  mkHiClauses 8 0 ++
  mkLhsClauses 9 0 ++
  mkRhsClauses 9 0 ++
  mkMiterXorClauses 9 0 ++
  [mkMiterDisjClause 9 0]

/-- Per-lane RUP derivation steps (IDs `71..88`) proving `[¬diff[m]]` for every
lane `m = 0..8` via 2 steps (`[¬diff[m], lhs[m]]` then `[¬diff[m]]`). -/
@[expose] def mkSrai64LaneSteps (count start : Nat) : List RupStep :=
  @Nat.rec (fun _ => Nat → List RupStep)
    (fun _ => [])
    (fun _ ih m =>
      let s := srai56LaneSrc m
      let cidAux := 71 + 2 * m
      let cidUnit := 71 + 2 * m + 1
      .addRup cidAux [mkLit (varDiff m) false, mkLit (varLhs m) true]
        [16 + 2 * m + 1, 2 * s, 34 + 2 * m, 52 + 2 * m] ::
      .addRup cidUnit [mkLit (varDiff m) false]
        [cidAux, 16 + 2 * m, 2 * s + 1, 34 + 2 * m + 1, 52 + 2 * m + 1] ::
      ih (m + 1))
    count start

/-- Clause IDs of the 9 temporary binary clauses `[¬diff[m], lhs[m]]` deleted
before deriving the final empty clause. -/
@[expose] def mkSrai64AuxCids (count start : Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → List Nat)
    (fun _ => [])
    (fun _ ih m => (71 + 2 * m) :: ih (m + 1))
    count start

/-- Hint list for the final empty clause `[]`: all 9 derived units
`[¬diff[0]], ..., [¬diff[8]]` followed by the miter clause `70`. -/
@[expose] def mkSrai64FinalHints (count start : Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → List Nat)
    (fun _ => [70])
    (fun _ ih m => (71 + 2 * m + 1) :: ih (m + 1))
    count start

/-- Complete 20-step LRAT/RUP UNSAT certificate (`18` lane-derivation `.addRup`
steps, `1` `.del` step reclaiming the `9` auxiliary binary clauses, and `1`
final empty-clause `.addRup` step at CID `89`). -/
@[expose] def srai64Steps : List RupStep :=
  mkSrai64LaneSteps 9 0 ++
  [.del (mkSrai64AuxCids 9 0),
   .addRup 89 [] (mkSrai64FinalHints 9 0)]

/-- Positive control 1: replays the `BitVec 64` `srai` LRAT/RUP certificate
through `Anneal.BitTrieLrat.checkRupProof` at trie depth `8` by `rfl`. -/
theorem canary_bv64_srai56_lrat_replay :
    checkRupProof 8 srai64Cnf srai64Steps = .unsatVerified :=
  rfl

/-- Semantic UNSAT theorem for `srai64Cnf` via `checkRupProof_sound`. -/
theorem srai64_unsat : UnsatCnf srai64Cnf :=
  checkRupProof_sound 8 srai64Cnf srai64Steps canary_bv64_srai56_lrat_replay

/-! ### Semantic Bridge from `srai64_unsat` to `BitVec 64` (`0` `bv_decide`) -/

private theorem nat_land_one_eq_mod2 (k : Nat) :
    Nat.land k 1 = Nat.mod k 2 := by
  rw [Anneal.NatBitwise.land_eq_bitwise, Anneal.NatBitwise.unfold_eq]
  cases k with
  | zero =>
    rw [ite_true_of rfl]
    rfl
  | succ k' =>
    have hdiv1 : Nat.div 1 2 = 0 := by decide
    have hmod1 : decide (Nat.mod 1 2 = 1) = true := by decide
    have hbw0 : Nat.bitwise and (Nat.div (k' + 1) 2) 0 = 0 := by
      rw [Anneal.NatBitwise.unfold_eq]
      cases Nat.div (k' + 1) 2 with
      | zero => rfl
      | succ _ =>
        rw [ite_false_of (fun h => nomatch h), ite_true_of rfl]
        rfl
    rw [ite_false_of (fun h => nomatch h),
      ite_false_of (by decide : ¬ (1 = 0))]
    dsimp only
    rw [hdiv1, hbw0, hmod1]
    have hLt : Nat.mod (k' + 1) 2 < 2 := Nat.mod_lt _ (by decide)
    cases hM : Nat.mod (k' + 1) 2 with
    | zero => rfl
    | succ m =>
      rw [hM] at hLt
      cases m with
      | zero => rfl
      | succ m2 =>
        exact False.elim (Nat.not_lt_zero m2
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hLt)))

private theorem evalLit_mkLit_true (σ : Valuation) (v : Nat) :
    evalLit σ (mkLit v true) = σ v := by
  dsimp only [evalLit, mkLit, litVar, litPos]
  have hDiv : Nat.div (2 * v) 2 = v :=
    nat_mul_div_cancel_left v (by decide : 0 < 2)
  have hAnd : Nat.land (2 * v) 1 = 0 := by
    rw [nat_land_one_eq_mod2]
    exact nat_mul_mod_right 2 v
  rw [hDiv, hAnd]
  cases σ v with
  | true => rfl
  | false => rfl

private theorem evalLit_mkLit_false (σ : Valuation) (v : Nat) :
    evalLit σ (mkLit v false) = boolNot (σ v) := by
  dsimp only [evalLit, mkLit, litVar, litPos]
  have hDiv : Nat.div (2 * v + 1) 2 = v := by
    rw [Nat.add_comm (2 * v) 1,
      nat_add_mul_div_left 1 v (by decide : 0 < 2)]
    exact Nat.zero_add v
  have hAnd : Nat.land (2 * v + 1) 1 = 1 := by
    rw [nat_land_one_eq_mod2, Nat.add_comm (2 * v) 1,
      nat_add_mul_mod_self_left]
  rw [hDiv, hAnd]
  cases σ v with
  | true => rfl
  | false => rfl

private theorem evalCnf_append (σ : Valuation) (c1 c2 : List Clause) :
    evalCnf σ (c1 ++ c2) = boolAnd (evalCnf σ c1) (evalCnf σ c2) := by
  induction c1 with
  | nil => rfl
  | cons cls rest ih =>
    change evalCnf σ (cls :: (rest ++ c2)) = _
    rw [evalCnf_cons, evalCnf_cons, ih]
    cases evalClause σ cls with
    | true => rfl
    | false => rfl

private theorem evalEquivClauses_true (σ : Valuation) {a b : Nat}
    (hEq : σ a = σ b) :
    evalClause σ [mkLit a false, mkLit b true] = true ∧
    evalClause σ [mkLit a true, mkLit b false] = true := by
  rw [evalClause_cons, evalClause_cons, evalClause_cons, evalClause_cons]
  rw [evalLit_mkLit_false, evalLit_mkLit_true, evalLit_mkLit_true,
    evalLit_mkLit_false, hEq]
  cases σ b with
  | true => exact ⟨rfl, rfl⟩
  | false => exact ⟨rfl, rfl⟩

@[expose] def boolXor : Bool → Bool → Bool
  | true, true => false
  | true, false => true
  | false, true => true
  | false, false => false

private theorem evalMiterXorClauses_true (σ : Valuation) {d l r : Nat}
    (hD : σ d = boolXor (σ l) (σ r)) :
    evalClause σ [mkLit d false, mkLit l true, mkLit r true] = true ∧
    evalClause σ [mkLit d false, mkLit l false, mkLit r false] = true := by
  rw [evalClause_cons, evalClause_cons, evalClause_cons,
    evalClause_cons, evalClause_cons, evalClause_cons]
  rw [evalLit_mkLit_false, evalLit_mkLit_true, evalLit_mkLit_true,
    evalLit_mkLit_false, evalLit_mkLit_false, hD]
  cases σ l with
  | true =>
    cases σ r with
    | true => exact ⟨rfl, rfl⟩
    | false => exact ⟨rfl, rfl⟩
  | false =>
    cases σ r with
    | true => exact ⟨rfl, rfl⟩
    | false => exact ⟨rfl, rfl⟩

private theorem evalCnf_mkHiClauses (σ : Valuation)
    (hProp : ∀ k, k < 8 → σ (varHi k) = σ (varXHi k)) :
    ∀ count start, start + count ≤ 8 →
      evalCnf σ (mkHiClauses count start) = true
  | 0, _, _ => rfl
  | count + 1, start, hBound => by
    have hLt : start < 8 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ count)) hBound
    have hNext : (start + 1) + count ≤ 8 := by
      rw [Nat.add_right_comm start 1 count, Nat.add_assoc start count 1]
      exact hBound
    have hPair := evalEquivClauses_true σ (hProp start hLt)
    have hTail := evalCnf_mkHiClauses σ hProp count (start + 1) hNext
    change boolAnd
      (evalClause σ [mkLit (varHi start) false, mkLit (varXHi start) true])
      (boolAnd
        (evalClause σ [mkLit (varHi start) true, mkLit (varXHi start) false])
        (evalCnf σ (mkHiClauses count (start + 1)))) = true
    rw [hPair.1, hPair.2, hTail]
    rfl

private theorem evalCnf_mkLhsClauses (σ : Valuation)
    (hProp : ∀ m, m < 9 → σ (varLhs m) = σ (varXHi (srai56LaneSrc m))) :
    ∀ count start, start + count ≤ 9 →
      evalCnf σ (mkLhsClauses count start) = true
  | 0, _, _ => rfl
  | count + 1, start, hBound => by
    have hLt : start < 9 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ count)) hBound
    have hNext : (start + 1) + count ≤ 9 := by
      rw [Nat.add_right_comm start 1 count, Nat.add_assoc start count 1]
      exact hBound
    have hPair := evalEquivClauses_true σ (hProp start hLt)
    have hTail := evalCnf_mkLhsClauses σ hProp count (start + 1) hNext
    change boolAnd
      (evalClause σ [mkLit (varLhs start) false, mkLit (varXHi (srai56LaneSrc start)) true])
      (boolAnd
        (evalClause σ [mkLit (varLhs start) true, mkLit (varXHi (srai56LaneSrc start)) false])
        (evalCnf σ (mkLhsClauses count (start + 1)))) = true
    rw [hPair.1, hPair.2, hTail]
    rfl

private theorem evalCnf_mkRhsClauses (σ : Valuation)
    (hProp : ∀ m, m < 9 → σ (varRhs m) = σ (varHi (srai56LaneSrc m))) :
    ∀ count start, start + count ≤ 9 →
      evalCnf σ (mkRhsClauses count start) = true
  | 0, _, _ => rfl
  | count + 1, start, hBound => by
    have hLt : start < 9 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ count)) hBound
    have hNext : (start + 1) + count ≤ 9 := by
      rw [Nat.add_right_comm start 1 count, Nat.add_assoc start count 1]
      exact hBound
    have hPair := evalEquivClauses_true σ (hProp start hLt)
    have hTail := evalCnf_mkRhsClauses σ hProp count (start + 1) hNext
    change boolAnd
      (evalClause σ [mkLit (varRhs start) false, mkLit (varHi (srai56LaneSrc start)) true])
      (boolAnd
        (evalClause σ [mkLit (varRhs start) true, mkLit (varHi (srai56LaneSrc start)) false])
        (evalCnf σ (mkRhsClauses count (start + 1)))) = true
    rw [hPair.1, hPair.2, hTail]
    rfl

private theorem evalCnf_mkMiterXorClauses (σ : Valuation)
    (hProp : ∀ m, m < 9 → σ (varDiff m) = boolXor (σ (varLhs m)) (σ (varRhs m))) :
    ∀ count start, start + count ≤ 9 →
      evalCnf σ (mkMiterXorClauses count start) = true
  | 0, _, _ => rfl
  | count + 1, start, hBound => by
    have hLt : start < 9 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ count)) hBound
    have hNext : (start + 1) + count ≤ 9 := by
      rw [Nat.add_right_comm start 1 count, Nat.add_assoc start count 1]
      exact hBound
    have hPair := evalMiterXorClauses_true σ (hProp start hLt)
    have hTail := evalCnf_mkMiterXorClauses σ hProp count (start + 1) hNext
    change boolAnd
      (evalClause σ [mkLit (varDiff start) false, mkLit (varLhs start) true, mkLit (varRhs start) true])
      (boolAnd
        (evalClause σ [mkLit (varDiff start) false, mkLit (varLhs start) false, mkLit (varRhs start) false])
        (evalCnf σ (mkMiterXorClauses count (start + 1)))) = true
    rw [hPair.1, hPair.2, hTail]
    rfl

private theorem evalClause_mkMiterDisj_of_true (σ : Valuation) {m : Nat}
    (hTrue : σ (varDiff m) = true) :
    ∀ count start, start ≤ m → m < start + count →
      evalClause σ (mkMiterDisjClause count start) = true
  | 0, start, hGe, hLt => by
    rw [Nat.add_zero] at hLt
    exact False.elim (Nat.not_lt_of_ge hGe hLt)
  | count + 1, start, hGe, hLt => by
    change boolOr (evalLit σ (mkLit (varDiff start) true))
      (evalClause σ (mkMiterDisjClause count (start + 1))) = true
    cases Nat.lt_or_ge start m with
    | inl hStrict =>
      have hNextLt : m < (start + 1) + count := by
        rw [Nat.add_right_comm start 1 count, Nat.add_assoc start count 1]
        exact hLt
      have hTail :=
        evalClause_mkMiterDisj_of_true σ hTrue count (start + 1) hStrict hNextLt
      rw [hTail]
      cases evalLit σ (mkLit (varDiff start) true) with
      | true => rfl
      | false => rfl
    | inr hLe =>
      have hEq : start = m := Nat.le_antisymm hGe hLe
      rw [hEq, evalLit_mkLit_true, hTrue]
      rfl

/-- Valuation populating all 43 wires of `srai64Cnf` from an arbitrary
`x : BitVec 64`. -/
@[expose] def srai64Val (x : BitVec 64) (v : Nat) : Bool :=
  let hi := Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56)
  let lhs := Anneal.BitVecArith.ashr x 56
  let rhs := Anneal.BitVecArith.signExtend 64 hi
  match Nat.blt v 8 with
  | true => Anneal.BitVec.getLsbD x (56 + v)
  | false =>
    match Nat.blt v 16 with
    | true => Anneal.BitVec.getLsbD hi (v - 8)
    | false =>
      match Nat.blt v 25 with
      | true => Anneal.BitVec.getLsbD lhs (v - 16)
      | false =>
        match Nat.blt v 34 with
        | true => Anneal.BitVec.getLsbD rhs (v - 25)
        | false =>
          boolXor (Anneal.BitVec.getLsbD lhs (v - 34))
            (Anneal.BitVec.getLsbD rhs (v - 34))

private theorem srai64Val_varXHi (x : BitVec 64) {k : Nat} (hk : k < 8) :
    srai64Val x (varXHi k) = Anneal.BitVec.getLsbD x (56 + k) := by
  dsimp only [srai64Val, varXHi]
  rw [(nat_blt_iff k 8).mpr hk]

private theorem srai64Val_varHi (x : BitVec 64) {k : Nat} (hk : k < 8) :
    srai64Val x (varHi k) =
      Anneal.BitVec.getLsbD (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56)) k := by
  dsimp only [srai64Val, varHi]
  have hNot8 : Nat.blt (8 + k) 8 = false :=
    (nat_blt_false_iff (8 + k) 8).mpr (Nat.le_add_right 8 k)
  have hLt16 : Nat.blt (8 + k) 16 = true :=
    (nat_blt_iff (8 + k) 16).mpr (Nat.add_lt_add_left hk 8)
  rw [hNot8, hLt16, nat_add_sub_cancel_left]

private theorem srai64Val_varLhs (x : BitVec 64) {m : Nat} (hm : m < 9) :
    srai64Val x (varLhs m) =
      Anneal.BitVec.getLsbD (Anneal.BitVecArith.ashr x 56) m := by
  dsimp only [srai64Val, varLhs]
  have hNot8 : Nat.blt (16 + m) 8 = false :=
    (nat_blt_false_iff (16 + m) 8).mpr
      (Nat.le_trans (by decide : 8 ≤ 16) (Nat.le_add_right 16 m))
  have hNot16 : Nat.blt (16 + m) 16 = false :=
    (nat_blt_false_iff (16 + m) 16).mpr (Nat.le_add_right 16 m)
  have hLt25 : Nat.blt (16 + m) 25 = true :=
    (nat_blt_iff (16 + m) 25).mpr (Nat.add_lt_add_left hm 16)
  rw [hNot8, hNot16, hLt25, nat_add_sub_cancel_left]

private theorem srai64Val_varRhs (x : BitVec 64) {m : Nat} (hm : m < 9) :
    srai64Val x (varRhs m) =
      Anneal.BitVec.getLsbD
        (Anneal.BitVecArith.signExtend 64
          (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56))) m := by
  dsimp only [srai64Val, varRhs]
  have hNot8 : Nat.blt (25 + m) 8 = false :=
    (nat_blt_false_iff (25 + m) 8).mpr
      (Nat.le_trans (by decide : 8 ≤ 25) (Nat.le_add_right 25 m))
  have hNot16 : Nat.blt (25 + m) 16 = false :=
    (nat_blt_false_iff (25 + m) 16).mpr
      (Nat.le_trans (by decide : 16 ≤ 25) (Nat.le_add_right 25 m))
  have hNot25 : Nat.blt (25 + m) 25 = false :=
    (nat_blt_false_iff (25 + m) 25).mpr (Nat.le_add_right 25 m)
  have hLt34 : Nat.blt (25 + m) 34 = true :=
    (nat_blt_iff (25 + m) 34).mpr (Nat.add_lt_add_left hm 25)
  rw [hNot8, hNot16, hNot25, hLt34, nat_add_sub_cancel_left]

private theorem srai64Val_varDiff (x : BitVec 64) (m : Nat) :
    srai64Val x (varDiff m) =
      boolXor
        (Anneal.BitVec.getLsbD (Anneal.BitVecArith.ashr x 56) m)
        (Anneal.BitVec.getLsbD
          (Anneal.BitVecArith.signExtend 64
            (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56))) m) := by
  dsimp only [srai64Val, varDiff]
  have hNot8 : Nat.blt (34 + m) 8 = false :=
    (nat_blt_false_iff (34 + m) 8).mpr
      (Nat.le_trans (by decide : 8 ≤ 34) (Nat.le_add_right 34 m))
  have hNot16 : Nat.blt (34 + m) 16 = false :=
    (nat_blt_false_iff (34 + m) 16).mpr
      (Nat.le_trans (by decide : 16 ≤ 34) (Nat.le_add_right 34 m))
  have hNot25 : Nat.blt (34 + m) 25 = false :=
    (nat_blt_false_iff (34 + m) 25).mpr
      (Nat.le_trans (by decide : 25 ≤ 34) (Nat.le_add_right 34 m))
  have hNot34 : Nat.blt (34 + m) 34 = false :=
    (nat_blt_false_iff (34 + m) 34).mpr (Nat.le_add_right 34 m)
  rw [hNot8, hNot16, hNot25, hNot34, nat_add_sub_cancel_left]

private theorem srai64_lane_eq (x : BitVec 64) {m : Nat} (hm : m < 9) :
    Anneal.BitVec.getLsbD (Anneal.BitVecArith.ashr x 56) m =
      Anneal.BitVec.getLsbD
        (Anneal.BitVecArith.signExtend 64
          (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56))) m := by
  cases hEq :
      boolXor
        (Anneal.BitVec.getLsbD (Anneal.BitVecArith.ashr x 56) m)
        (Anneal.BitVec.getLsbD
          (Anneal.BitVecArith.signExtend 64
            (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56))) m) with
  | false =>
    cases hL : Anneal.BitVec.getLsbD (Anneal.BitVecArith.ashr x 56) m with
    | true =>
      cases hR : Anneal.BitVec.getLsbD
          (Anneal.BitVecArith.signExtend 64
            (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56))) m with
      | true => rfl
      | false => rw [hL, hR] at hEq; exact Bool.noConfusion hEq
    | false =>
      cases hR : Anneal.BitVec.getLsbD
          (Anneal.BitVecArith.signExtend 64
            (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56))) m with
      | true => rw [hL, hR] at hEq; exact Bool.noConfusion hEq
      | false => rfl
  | true =>
    apply False.elim
    have hUnsat := srai64_unsat (srai64Val x)
    have hB0 : evalCnf (srai64Val x) (mkHiClauses 8 0) = true := by
      apply evalCnf_mkHiClauses (srai64Val x) _ 8 0 (by decide)
      intro k hk
      rw [srai64Val_varHi x hk, srai64Val_varXHi x hk,
        Anneal.BitVec.getLsbD_setWidth, decide_eq_true hk, Bool.true_and,
        Anneal.BitVec.getLsbD_ushr, Nat.add_comm k 56]
    have hB1 : evalCnf (srai64Val x) (mkLhsClauses 9 0) = true := by
      apply evalCnf_mkLhsClauses (srai64Val x) _ 9 0 (by decide)
      intro j hj
      have hj64 : j < 64 := Nat.lt_trans hj (by decide : 9 < 64)
      rw [srai64Val_varLhs x hj, Anneal.BitVecArith.getLsbD_ashr,
        decide_eq_true hj64, Bool.true_and]
      dsimp only [srai56LaneSrc]
      cases hJ8 : Nat.blt j 8 with
      | true =>
        have hj8 : j < 8 := (nat_blt_iff j 8).mp hJ8
        have hjAdd : j + 56 < 64 := Nat.add_lt_add_right hj8 56
        rw [ite_true_of hjAdd, srai64Val_varXHi x hj8, Nat.add_comm j 56]
      | false =>
        have hjGe : 8 ≤ j := (nat_blt_false_iff j 8).mp hJ8
        have hNotLt : ¬ (j + 56 < 64) :=
          Nat.not_lt_of_ge (Nat.add_le_add_right hjGe 56)
        rw [ite_false_of hNotLt, Anneal.BitVecArith.msb_of_pos (by decide : 0 < 64),
          srai64Val_varXHi x (by decide : 7 < 8)]
    have hB2 : evalCnf (srai64Val x) (mkRhsClauses 9 0) = true := by
      apply evalCnf_mkRhsClauses (srai64Val x) _ 9 0 (by decide)
      intro j hj
      have hj64 : j < 64 := Nat.lt_trans hj (by decide : 9 < 64)
      rw [srai64Val_varRhs x hj, Anneal.BitVecArith.getLsbD_signExtend,
        decide_eq_true hj64, Bool.true_and]
      dsimp only [srai56LaneSrc]
      cases hJ8 : Nat.blt j 8 with
      | true =>
        have hj8 : j < 8 := (nat_blt_iff j 8).mp hJ8
        rw [ite_true_of hj8, srai64Val_varHi x hj8]
      | false =>
        have hjGe : 8 ≤ j := (nat_blt_false_iff j 8).mp hJ8
        rw [ite_false_of (Nat.not_lt_of_ge hjGe),
          Anneal.BitVecArith.msb_of_pos (by decide : 0 < 8),
          srai64Val_varHi x (by decide : 7 < 8)]
    have hB3 : evalCnf (srai64Val x) (mkMiterXorClauses 9 0) = true := by
      apply evalCnf_mkMiterXorClauses (srai64Val x) _ 9 0 (by decide)
      intro j hj
      rw [srai64Val_varDiff x j, srai64Val_varLhs x hj, srai64Val_varRhs x hj]
    have hB4 : evalCnf (srai64Val x) [mkMiterDisjClause 9 0] = true := by
      rw [evalCnf_cons]
      have hDiffTrue : srai64Val x (varDiff m) = true := by
        rw [srai64Val_varDiff x m]
        exact hEq
      have hDisj :=
        evalClause_mkMiterDisj_of_true (srai64Val x) hDiffTrue 9 0
          (Nat.zero_le m) hm
      rw [hDisj]
      rfl
    have hAllTrue : evalCnf (srai64Val x) srai64Cnf = true := by
      dsimp only [srai64Cnf]
      rw [evalCnf_append, evalCnf_append, evalCnf_append, evalCnf_append,
        hB0, hB1, hB2, hB3, hB4]
      rfl
    rw [hAllTrue] at hUnsat
    exact Bool.noConfusion hUnsat

/-- Positive control 2: end-to-end universal `BitVec 64` `srai` equivalence
proved directly from the `Anneal.BitTrieLrat` LRAT/RUP UNSAT certificate
`srai64_unsat` (`0` `bv_decide`, `0` `omega`, `[propext]` only):
arithmetic right shift by `56` equals sign-extending the upper 8-bit slice
across all 64 bits. -/
theorem canary_bv64_srai56_eq_signExtend_hi8 (x : BitVec 64) :
    Anneal.BitVecArith.ashr x 56 =
      Anneal.BitVecArith.signExtend 64
        (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56)) := by
  apply Anneal.BitVec.eq_of_getLsbD_eq
  intro i hi
  cases Nat.lt_or_ge i 8 with
  | inl hi8 =>
    exact srai64_lane_eq x (Nat.lt_trans hi8 (by decide : 8 < 9))
  | inr hiGe8 =>
    have hLhsEq :
        Anneal.BitVec.getLsbD (Anneal.BitVecArith.ashr x 56) i =
          Anneal.BitVec.getLsbD (Anneal.BitVecArith.ashr x 56) 8 := by
      have hNotLt : ¬ (i + 56 < 64) :=
        Nat.not_lt_of_ge (Nat.add_le_add_right hiGe8 56)
      rw [Anneal.BitVecArith.getLsbD_ashr, decide_eq_true hi, Bool.true_and,
        ite_false_of hNotLt,
        Anneal.BitVecArith.getLsbD_ashr, decide_eq_true (by decide : 8 < 64),
        Bool.true_and, ite_false_of (by decide : ¬ (8 + 56 < 64))]
    have hRhsEq :
        Anneal.BitVec.getLsbD
          (Anneal.BitVecArith.signExtend 64
            (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56))) i =
          Anneal.BitVec.getLsbD
            (Anneal.BitVecArith.signExtend 64
              (Anneal.BitVec.setWidth 8 (Anneal.BitVec.ushr x 56))) 8 := by
      rw [Anneal.BitVecArith.getLsbD_signExtend, decide_eq_true hi,
        Bool.true_and, ite_false_of (Nat.not_lt_of_ge hiGe8),
        Anneal.BitVecArith.getLsbD_signExtend,
        decide_eq_true (by decide : 8 < 64), Bool.true_and,
        ite_false_of (by decide : ¬ (8 < 8))]
    rw [hLhsEq, hRhsEq]
    exact srai64_lane_eq x (by decide : 8 < 9)

/-! ### Corrupted-Hint & Non-Equivalent Shift Negative Controls -/

/-- Corrupted-hint certificate 1: step 0 (CID `71`) replaces valid hint `0`
with nonexistent clause ID `200`. -/
@[expose] def srai64StepsBadHintId : List RupStep :=
  .addRup 71 [mkLit (varDiff 0) false, mkLit (varLhs 0) true]
    [17, 200, 34, 52] ::
  (match srai64Steps with | [] => [] | _ :: rest => rest)

/-- Corrupted-hint certificate 2: step 0 cites the 9-literal non-unit miter
disjunction clause `70`. -/
@[expose] def srai64StepsNonUnitHint : List RupStep :=
  .addRup 71 [mkLit (varDiff 0) false, mkLit (varLhs 0) true] [70] ::
  (match srai64Steps with | [] => [] | _ :: rest => rest)

/-- Corrupted-hint certificate 3: step 0 drops the final conflicting hint `52`,
stopping before conflict. -/
@[expose] def srai64StepsTruncatedHints : List RupStep :=
  .addRup 71 [mkLit (varDiff 0) false, mkLit (varLhs 0) true]
    [17, 0, 34] ::
  (match srai64Steps with | [] => [] | _ :: rest => rest)

/-- Corrupted certificate 4: omits the final empty-clause derivation step. -/
@[expose] def srai64StepsMissingEmpty : List RupStep :=
  mkSrai64LaneSteps 9 0 ++ [.del (mkSrai64AuxCids 9 0)]

/-- Negative controls verifying fail-closed LRAT rejection on all four
corrupted-hint / malformed-proof mutations (`rfl`). -/
theorem canary_bv64_srai56_corrupted_hints_rejected :
    checkRupProof 8 srai64Cnf srai64StepsBadHintId = .errBadHint 71 200 ∧
    checkRupProof 8 srai64Cnf srai64StepsNonUnitHint = .errBadHint 71 70 ∧
    checkRupProof 8 srai64Cnf srai64StepsTruncatedHints = .errNoConflict 71 ∧
    checkRupProof 8 srai64Cnf srai64StepsMissingEmpty = .errFinalNotEmpty :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Non-equivalent logical right shift RHS (`ushr x 56`): forces the
sign-extension lane (`m = 8`) to `false` instead of replicating `hi[7]`. -/
@[expose] def mkUshrRhsClauses (count start : Nat) : List Clause :=
  @Nat.rec (fun _ => Nat → List Clause)
    (fun _ => [])
    (fun _ ih m =>
      match Nat.blt m 8 with
      | true =>
        [mkLit (varRhs m) false, mkLit (varHi m) true] ::
        [mkLit (varRhs m) true, mkLit (varHi m) false] ::
        ih (m + 1)
      -- Duplicate `[¬rhs[m]]` padding keeps the 2-clauses-per-lane ID layout
      -- (IDs 50/51) aligned with `mkRhsClauses` so `srai64Steps` hits
      -- `.errBadHint 88 69` cleanly.
      | false =>
        [mkLit (varRhs m) false] ::
        [mkLit (varRhs m) false] ::
        ih (m + 1))
    count start

@[expose] def sraiVsUshr64Cnf : List Clause :=
  mkHiClauses 8 0 ++
  mkLhsClauses 9 0 ++
  mkUshrRhsClauses 9 0 ++
  mkMiterXorClauses 9 0 ++
  [mkMiterDisjClause 9 0]

/-- Non-equivalent shift negative control: replaying `srai64Steps` against the
false `ashr x 56 = ushr x 56` miter fails closed at sign-extension lane `8`
(CID `88`, hint `69`, where `lhs[8] = true` and `rhs[8] = false` satisfy the
XOR miter clause rather than contradicting it, by `rfl`), AND `x = 1 <<< 63`
(`INT64_MIN`) witnesses `ashr x 56 ≠ ushr x 56`. -/
theorem canary_bv64_srai56_vs_ushr56_rejected :
    checkRupProof 8 sraiVsUshr64Cnf srai64Steps = .errBadHint 88 69 ∧
    Anneal.BitVecArith.ashr (BitVec.ofNat 64 (Nat.shiftLeft 1 63)) 56 ≠
      Anneal.BitVec.ushr (BitVec.ofNat 64 (Nat.shiftLeft 1 63)) 56 := by
  refine ⟨rfl, ?_⟩
  intro hEq
  have hBit := congrArg (fun v => Anneal.BitVec.getLsbD v 63) hEq
  exact Bool.noConfusion hBit

end Anneal.BitTrieLrat.SraiCanaries

end
