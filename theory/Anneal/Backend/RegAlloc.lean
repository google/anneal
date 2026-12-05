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
public import Init.Data.Nat.Basic
public import Init.Data.List.Basic
public import Anneal.Hybrid
public import Anneal.Backend.PassRefines
public import Anneal.Backend.RegAlloc.LaneView
public import Anneal.Backend.RegAlloc.Checker
public import Anneal.Backend.RegAlloc.CalleeSave

public section

/-!
# Checked Register Allocation (`Anneal.Backend.RegAlloc`)

0-TCB Pass-1 theory umbrella for translation validation of register allocation:

- `Anneal.Backend.RegAlloc.LaneView`: width-tagged GPR `LaneView`
  (`w8`/`w16`/`w32`/`w64`), SIMD `(SubRegSlice × WriteMode)` lane framing
  (`legacySsePreserveUpper` vs. `vex128ZeroUpper`), and `killAllocFamily`.
- `Anneal.Backend.RegAlloc.Checker`: repaired linear forward symbolic checker
  (`checkRegAlloc`, `checkRegAlloc_sound`) fixing untracked-source moves,
  reused-input late-operand skipping, split `Early`/`Late` def/use and
  duplicate-`Def` aliasing, and `Top` entry-state forgery, plus sparse CFG and
  linear trace checkers (`checkRegAllocCompact`, `checkCompactTrace`).
- `Anneal.Backend.RegAlloc.CalleeSave`: `calleeSaveToken` entry seeding,
  caller-saved call clobbers, shrink-wrap save/restore moves, and multi-block
  return preservation (`callee_saved_preserved_of_checkRegAlloc`).
- `regAllocGate`: `Anneal.Hybrid.CertifiedGate` packaging `checkRegAlloc` for
  composition with other checked backend passes via
  `Anneal.Backend.PassRefines`.
-/

namespace Anneal.Backend.RegAlloc

open Anneal.Hybrid Anneal.Backend

/-- Total witness size of a block-entry certificate, counting each outer block
entry as well as every symbolic binding so empty-list padding cannot bypass
`maxBindings`. -/
@[expose] noncomputable def blockInWitnessSize (blockIn : List SymState) : Nat :=
  List.foldr (fun st acc => 1 + st.length + acc) 0 blockIn

/-- Packages `checkRegAlloc` as an `Anneal.Hybrid.CertifiedGate` bounded by
`maxBindings`, certifying forward behavioral refinement (`Refines`) for every
accepted multi-block allocation. -/
@[expose] noncomputable def regAllocGate (sem : MultiOpSemantics) (clobberVal : PReg → Nat)
    (abi : AbiConfig) (maxBindings : VFunc → Nat) :
    CertifiedGate VFunc AllocFunc (List SymState) (fun _ => True)
      (fun vf af =>
        ∃ blockIn,
          checkRegAlloc abi vf af blockIn = true ∧
          Refines (anVRegMachine sem vf) (anAllocMachine sem clobberVal abi af)
            (AllocRel vf.numLocals blockIn)) where
  maxWitness := maxBindings
  wSize := blockInWitnessSize
  check := fun vf af blockIn => checkRegAlloc abi vf af blockIn
  sound := fun vf af blockIn _ _ hChk =>
    ⟨blockIn, hChk, checkRegAlloc_sound sem clobberVal abi vf af blockIn hChk⟩

/-- Composes `regAllocGate` with an untrusted register-allocator producer as a
`PassRefines` pass. -/
theorem regAllocGate_passRefines {E : Type} (sem : MultiOpSemantics)
    (clobberVal : PReg → Nat) (abi : AbiConfig) (maxBindings : VFunc → Nat)
    (prod : VFunc → RawOutcome E AllocFunc (List SymState)) :
    PassRefines (fun _ => True)
      (fun vf af =>
        ∃ blockIn,
          checkRegAlloc abi vf af blockIn = true ∧
          Refines (anVRegMachine sem vf) (anAllocMachine sem clobberVal abi af)
            (AllocRel vf.numLocals blockIn))
      (fun vf => evalGate (regAllocGate sem clobberVal abi maxBindings) vf (prod vf)) :=
  evalGate_passRefines (regAllocGate sem clobberVal abi maxBindings) prod

end Anneal.Backend.RegAlloc
