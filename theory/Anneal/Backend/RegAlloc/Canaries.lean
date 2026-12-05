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
public import Init.Data.BitVec.BasicAux
public import Init.Data.List.Basic
public import Init.Data.Option.Basic
public import Anneal.Backend.RegAlloc

public section

/-!
# Register-Allocation Checker Mutant Kills and Positive Controls (`Anneal.Backend.RegAlloc.Canaries`)

Exercises `Anneal.Backend.RegAlloc` against `7` planted register-allocation
checker mutants spanning all `5` gap classes, plus classic negative adequacy
controls and `3` positive controls (Ion-style CFG splitting + scratch-resolved
cycle + `Reuse` two-address op, legacy SSE upper-lane preservation + `zext` +
compact trace, and shrink-wrapped callee-saved fast/slow paths):

1. **Gap Class 1 (Mutant 1):** Untracked `EditMove` clobbers live `dst` before
   use (`mutant1_untracked_move_clobbers_dst_rejected`).
2. **Gap Class 2 (Mutant 2):** Instruction with `OperandConstraint.reuse 0`
   paired with an invalid `Late` `Use` or invalid `Late` `Def` `FixedReg`
   constraint (`mutant2_reused_input_late_checks_rejected`).
3. **Gap Class 3 (Mutants 3 & 4):**
   - `Early` `Def` aliasing an `Early` `Use` or clobbering a `Late` `Use`
     (`mutant3_early_def_clobbers_use_rejected`);
   - Duplicate `Def` assigning two distinct outputs to the same physical
     register (`mutant4_duplicate_def_same_alloc_rejected`).
4. **Gap Class 4 (Mutant 5):** Entry-block `Top` back-edge forgery claiming an
   unseeded `VReg` is live at function entry, plus CFG join mismatch without
   edge move (`mutant5_entry_top_backedge_forgery_rejected`).
5. **Gap Class 5 (Mutants 6 & 7):**
   - Sub-register `w8`/`w32` partial write clobbering live `w64` in the same
     `PReg` family (`killAllocFamily`) and VEX-128 `vex128ZeroUpper` reload
     clobbering co-allocated `ymmHi`
     (`mutant6_subreg_and_vex128_clobber_rejected`);
   - Missing callee-save restoration in straight-line code and on an asymmetric
     shrink-wrapped branch (`mutant7_missing_callee_save_restore_rejected`).
6. **Positive Controls (`pos1`..`pos3`):**
   - Ion-style multi-block CFG with scratch-broken cycle, valid `Reuse(0)` +
     checked `Late` operands, call clobbers, and edge-move join reconciliation;
   - Legacy SSE (`legacySsePreserveUpper`) preserving co-allocated `ymmHi`,
     explicit GPR `zext` (`w8` -> `w64`), and linear compact trace checking;
   - Shrink-wrapped diamond CFG (zero save/restore on fast path, spill/reload
     around call on slow path) with `callee_saved_preserved_of_checkRegAlloc`.
-/

namespace Anneal.Backend.RegAlloc.Canaries

open Anneal.Backend.RegAlloc

/-- Convenience register abbreviations for test fixtures. -/
@[expose] def r0 : PReg := ⟨0⟩
@[expose] def r1 : PReg := ⟨1⟩
@[expose] def r2 : PReg := ⟨2⟩
@[expose] def r3 : PReg := ⟨3⟩

/-- Sample deterministic `MultiOpSemantics` for call and multi-operand fixture
ops:
- `call`: returns `tag + arg`;
- `early`: returns `[in0 + 1]`;
- `late`: returns `[in0 + late0, in0 + 2]`. -/
@[expose] def sampleMultiSem : MultiOpSemantics where
  evalCall := fun tag arg => tag + arg
  evalEarly := fun _ ins =>
    match ins with
    | [] => [0]
    | x :: _ => [x + 1]
  evalLate := fun _ earlyIns lateIns =>
    let a := match earlyIns with | [] => 0 | x :: _ => x
    let b := match lateIns with | [] => 0 | y :: _ => y
    [a + b, a + 2]

/-! ## 1. Gap Class 1 — Mutant 1: Untracked `EditMove` Kills Destination -/

/-- Source: `v0 := 42; ret v0`. -/
@[expose] def mutant1VFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{ insts := [VInst.const .w64 0 42], term := .ret 0 }]

/-- Mutant 1: defines `v0` in `r0`, then overwrites `r0` from untracked
`spill 0` before returning `r0`. An unchecked missing-`else` move transfer
leaves
`(r0, v0)` stale and falsely accepts; `checkRegAlloc` kills `r0` and rejects. -/
@[expose] def mutant1BadAlloc : AllocFunc where
  numPRegs := 2
  numSpills := 1
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [{ edits := [], op := MInstOp.const .w64 (.preg r0) 42 }]
    term := .ret [{ into := .preg r0, from_ := .spill 0, width := .w64 }] (.preg r0)
  }]

/-- Mutant 1b: untrusted allocator allocates a nonexistent physical register
(`PReg.mk 20`) and inflates `AllocFunc.numPRegs := 32` past `emptyAbi.numPRegs`
(`16`). `checkRegAlloc` enforces `af.numPRegs ≤ abi.numPRegs` and rejects. -/
@[expose] def mutant1bInflatedPRegsAlloc : AllocFunc where
  numPRegs := 32
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [{ edits := [], op := MInstOp.const .w64 (.preg ⟨20⟩) 42 }]
    term := .ret [] (.preg ⟨20⟩)
  }]

/-- **Mutant 1 Kill (Gap Class 1):** Untracked-source `EditMove` clobbering live
`dst` is rejected by `checkRegAlloc` (`= false`), inflated `AllocFunc.numPRegs`
exceeding `abi.numPRegs` is rejected (`= false`), and concrete execution
diverges (`0xDEAD ≠ 42`). Also verifies `stepSimdMove` evicts `dst` when `src`
is untracked. -/
theorem mutant1_untracked_move_clobbers_dst_rejected :
    checkRegAlloc emptyAbi mutant1VFunc mutant1BadAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant1VFunc mutant1bInflatedPRegsAlloc [[]] = false ∧
    stepVFunc sampleMultiSem mutant1VFunc
      { block := 0, vregs := fun _ => 0, locals := fun _ => 0 } = .terminal 42 ∧
    stepAllocFunc sampleMultiSem (fun _ => 0) emptyAbi mutant1BadAlloc
      { block := 0, pregs := fun _ => 0, spills := fun _ => 0xDEAD, locals := fun _ => 0 } =
      .terminal 0xDEAD ∧
    lookupSimdSym
      (stepSimdMove [(.reg r0 .full64, 0)] (.spill 0 .full64) (.reg r0 .full64) .preserveUpper)
      (.reg r0 .full64) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 2. Gap Class 2 — Mutant 2: No `has_reused_input` Early-Return -/

/-- Source: `v0 := 10; v1 := 20; (v2, v3) := multiOp(early: [v0], lateUse: [v1]); ret v2`. -/
@[expose] def mutant2VFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      VInst.const .w64 0 10,
      VInst.const .w64 1 20,
      VInst.multiOp 1
        [{ width := .w64, vreg := 0, constraint := .reg }]
        []
        [{ width := .w64, vreg := 1, constraint := .reg }]
        [{ width := .w64, vreg := 2, constraint := .reuse 0 },
         { width := .w64, vreg := 3, constraint := .fixedReg r2 }]
    ]
    term := .ret 2
  }]

/-- Mutant 2a: `mLD[0]` has `OperandConstraint.reuse 0`, while the `Late` `Use`
reads `r1` after `clobbers := [r1]` destroyed `v1` in `r1`. Skipping `After`
checks on `has_reused_input` falsely accepts this; `checkRegAlloc` rejects. -/
@[expose] def mutant2aBadLateUseAlloc : AllocFunc where
  numPRegs := 4
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [], op := MInstOp.const .w64 (.preg r1) 20 },
      { edits := [],
        op := MInstOp.multiOp 1
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          []
          [{ width := .w64, alloc := .preg r1, constraint := .reg }]
          [{ width := .w64, alloc := .preg r0, constraint := .reuse 0 },
           { width := .w64, alloc := .preg r2, constraint := .fixedReg r2 }]
          [r1] }
    ]
    term := .ret [] (.preg r0)
  }]

/-- Mutant 2b: `mLD[0]` has `OperandConstraint.reuse 0`, while `mLD[1]` violates
`.fixedReg r2` by using `r3`. Skipping `After` checks on `has_reused_input`
falsely accepts this; `checkRegAlloc` rejects. -/
@[expose] def mutant2bBadLateConstraintAlloc : AllocFunc where
  numPRegs := 4
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [], op := MInstOp.const .w64 (.preg r1) 20 },
      { edits := [],
        op := MInstOp.multiOp 1
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          []
          [{ width := .w64, alloc := .preg r1, constraint := .reg }]
          [{ width := .w64, alloc := .preg r0, constraint := .reuse 0 },
           { width := .w64, alloc := .preg r3, constraint := .fixedReg r2 }]
          [] }
    ]
    term := .ret [] (.preg r0)
  }]

/-- Mutant 2c: untrusted allocator attempts to bypass `VOperand.constraint`
(`.fixedReg r2`) by replacing it with `.any` on `r3`. -/
@[expose] def mutant2cConstraintBypassAlloc : AllocFunc where
  numPRegs := 4
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [], op := MInstOp.const .w64 (.preg r1) 20 },
      { edits := [],
        op := MInstOp.multiOp 1
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          []
          [{ width := .w64, alloc := .preg r1, constraint := .reg }]
          [{ width := .w64, alloc := .preg r0, constraint := .reuse 0 },
           { width := .w64, alloc := .preg r3, constraint := .any }]
          [] }
    ]
    term := .ret [] (.preg r0)
  }]

/-- Source requiring clobber `[r1]` on `multiOp`. -/
@[expose] def mutant2dClobberVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      VInst.const .w64 0 10,
      VInst.const .w64 1 20,
      VInst.multiOp 1
        [{ width := .w64, vreg := 0, constraint := .reg }]
        []
        []
        [{ width := .w64, vreg := 2, constraint := .reg }]
        [r1]
    ]
    term := .ret 1
  }]

/-- Mutant 2d: untrusted allocator omits required `VInst` clobber `[r1]`. -/
@[expose] def mutant2dClobberBypassAlloc : AllocFunc where
  numPRegs := 4
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [], op := MInstOp.const .w64 (.preg r1) 20 },
      { edits := [],
        op := MInstOp.multiOp 1
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          []
          []
          [{ width := .w64, alloc := .preg r2, constraint := .reg }]
          [] }
    ]
    term := .ret [] (.preg r1)
  }]

/-- **Mutant 2 Kill (Gap Class 2 + Untrusted Bypass Defense):** Neither an
invalid `Late` `Use`, a violated `Late` `Def` `FixedReg` constraint, an
untrusted `.any` constraint downgrade, nor an omitted `VInst` clobber is
accepted. -/
theorem mutant2_reused_input_late_checks_rejected :
    checkRegAlloc emptyAbi mutant2VFunc mutant2aBadLateUseAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant2VFunc mutant2bBadLateConstraintAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant2VFunc mutant2cConstraintBypassAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant2dClobberVFunc mutant2dClobberBypassAlloc [[]] = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 3. Gap Class 3 — Mutants 3 & 4: Split `Early`/`Late` & Duplicate `Def` -/

/-- Source with an `Early` `Def` (`v2`) alongside `Early` `Use` (`v0`) and
`Late` `Use` (`v1`), returning `v3`. -/
@[expose] def mutant3VFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      VInst.const .w64 0 10,
      VInst.const .w64 1 20,
      VInst.multiOp 2
        [{ width := .w64, vreg := 0, constraint := .reg }]
        [{ width := .w64, vreg := 2, constraint := .reg }]
        [{ width := .w64, vreg := 1, constraint := .reg }]
        [{ width := .w64, vreg := 3, constraint := .reg }]
    ]
    term := .ret 3
  }]

/-- Mutant 3a: `Early` `Def` (`v2`) aliases `Early` `Use` (`v0`) at `r0`. -/
@[expose] def mutant3aEarlyDefAliasesEarlyUse : AllocFunc where
  numPRegs := 4
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [], op := MInstOp.const .w64 (.preg r1) 20 },
      { edits := [],
        op := MInstOp.multiOp 2
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          [{ width := .w64, alloc := .preg r1, constraint := .reg }]
          [{ width := .w64, alloc := .preg r2, constraint := .reg }]
          [] }
    ]
    term := .ret [] (.preg r2)
  }]

/-- Mutant 3b: `Early` `Def` (`v2`) aliases `Late` `Use` (`v1`) at `r1`,
clobbering `v1` before the `Late` `Use` phase reads `r1`. -/
@[expose] def mutant3bEarlyDefClobbersLateUse : AllocFunc where
  numPRegs := 4
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [], op := MInstOp.const .w64 (.preg r1) 20 },
      { edits := [],
        op := MInstOp.multiOp 2
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          [{ width := .w64, alloc := .preg r1, constraint := .reg }]
          [{ width := .w64, alloc := .preg r1, constraint := .reg }]
          [{ width := .w64, alloc := .preg r2, constraint := .reg }]
          [] }
    ]
    term := .ret [] (.preg r2)
  }]

/-- **Mutant 3 Kill (Gap Class 3a):** `Early` `Def` aliasing an `Early` `Use`
or clobbering a `Late` `Use` is rejected (`= false`). -/
theorem mutant3_early_def_clobbers_use_rejected :
    checkRegAlloc emptyAbi mutant3VFunc mutant3aEarlyDefAliasesEarlyUse [[]] = false ∧
    checkRegAlloc emptyAbi mutant3VFunc mutant3bEarlyDefClobbersLateUse [[]] = false :=
  ⟨rfl, rfl⟩

/-- Source for Mutant 4a: returns `v3` (the LAST of two `Late` `Def`s
`[v2, v3]`) so sequential `updateDef` leaves `(r0, v3)` valid at `checkTerm`,
isolating rejection strictly to within-`Late`-`Def` `noDupAllocs`. -/
@[expose] def mutant4aVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      VInst.const .w64 0 10,
      VInst.const .w64 1 20,
      VInst.multiOp 1
        [{ width := .w64, vreg := 0, constraint := .reg }]
        []
        [{ width := .w64, vreg := 1, constraint := .reg }]
        [{ width := .w64, vreg := 2, constraint := .reg },
         { width := .w64, vreg := 3, constraint := .reg }]
    ]
    term := .ret 3
  }]

/-- Mutant 4a: two distinct `Late` `Def`s (`v2`, `v3`) both assigned to `r0`. -/
@[expose] def mutant4aDupLateDefs : AllocFunc where
  numPRegs := 4
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [], op := MInstOp.const .w64 (.preg r1) 20 },
      { edits := [],
        op := MInstOp.multiOp 1
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          []
          [{ width := .w64, alloc := .preg r1, constraint := .reg }]
          [{ width := .w64, alloc := .preg r0, constraint := .reg },
           { width := .w64, alloc := .preg r0, constraint := .reg }]
          [] }
    ]
    term := .ret [] (.preg r0)
  }]

/-- Mutant 4b: an `Early` `Def` (`v2`) and a `Late` `Def` (`v3`) both assigned
to `r2`. -/
@[expose] def mutant4bEarlyAndLateDupDef : AllocFunc where
  numPRegs := 4
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [], op := MInstOp.const .w64 (.preg r1) 20 },
      { edits := [],
        op := MInstOp.multiOp 2
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          [{ width := .w64, alloc := .preg r2, constraint := .reg }]
          [{ width := .w64, alloc := .preg r1, constraint := .reg }]
          [{ width := .w64, alloc := .preg r2, constraint := .reg }]
          [] }
    ]
    term := .ret [] (.preg r2)
  }]

/-- Source for Mutant 4c: two `Early` `Def`s `[v2, v3]` where only the LAST
early def `v3` is used by `Late` `Use` and returned, isolating rejection
strictly to within-`Early`-`Def` `noDupAllocs`. -/
@[expose] def mutant4cVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      VInst.const .w64 0 10,
      VInst.multiOp 3
        [{ width := .w64, vreg := 0, constraint := .reg }]
        [{ width := .w64, vreg := 2, constraint := .reg },
         { width := .w64, vreg := 3, constraint := .reg }]
        [{ width := .w64, vreg := 3, constraint := .reg }]
        [{ width := .w64, vreg := 4, constraint := .reg }]
    ]
    term := .ret 4
  }]

/-- Mutant 4c: two distinct `Early` `Def`s (`v2`, `v3`) both assigned to `r2`.
 -/
@[expose] def mutant4cDupEarlyDefs : AllocFunc where
  numPRegs := 4
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [],
        op := MInstOp.multiOp 3
          [{ width := .w64, alloc := .preg r0, constraint := .reg }]
          [{ width := .w64, alloc := .preg r2, constraint := .reg },
           { width := .w64, alloc := .preg r2, constraint := .reg }]
          [{ width := .w64, alloc := .preg r2, constraint := .reg }]
          [{ width := .w64, alloc := .preg r1, constraint := .reg }]
          [] }
    ]
    term := .ret [] (.preg r1)
  }]

/-- **Mutant 4 Kill (Gap Class 3b):** Duplicate `Def` allocations (within `Late`
`Def`s, across `Early`/`Late` `Def`s, and within `Early` `Def`s) are rejected
exclusively due to `noDupAllocs` (`= false`). -/
theorem mutant4_duplicate_def_same_alloc_rejected :
    checkRegAlloc emptyAbi mutant4aVFunc mutant4aDupLateDefs [[]] = false ∧
    checkRegAlloc emptyAbi mutant3VFunc mutant4bEarlyAndLateDupDef [[]] = false ∧
    checkRegAlloc emptyAbi mutant4cVFunc mutant4cDupEarlyDefs [[]] = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## 4. Gap Class 4 — Mutant 5: Exact Entry Bindings Instead of `Top` -/

/-- 2-block loop whose entry block branches on unseeded `v0`, while Block 1
defines `v0 := 7` and loops back to Block 0. Under a `Top`-initialized entry
lattice, `Top ⊓ {r0 ↦ v0} = {r0 ↦ v0}` falsely validates the entry use! -/
@[expose] def mutant5LoopVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [
    { insts := [], term := .condBr 0 2 1 },
    { insts := [VInst.const .w64 0 7], term := .br 0 },
    { insts := [], term := .ret 0 }
  ]

@[expose] def mutant5LoopAlloc : AllocFunc where
  numPRegs := 2
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [
    { insts := [], term := .condBr [] (.preg r0) [] 2 [] 1 },
    { insts := [{ edits := [], op := MInstOp.const .w64 (.preg r0) 7 }],
      term := .br [] 0 },
    { insts := [], term := .ret [] (.preg r0) }
  ]

/-- Forged certificate claiming `(r0, .w64, 0)` holds at entry Block 0 despite
`emptyAbi.entryBindings = []`. -/
@[expose] def mutant5ForgedBlockIn : List SymState :=
  [ [{ alloc := .preg r0, width := .w64, vreg := 0 }]
  , []
  , [{ alloc := .preg r0, width := .w64, vreg := 0 }] ]

/-- Diamond CFG for join-mismatch check. -/
@[expose] def mutant5bJoinVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [
    { insts := [VInst.const .w64 0 1], term := .condBr 0 1 2 },
    { insts := [VInst.const .w64 1 100], term := .br 3 },
    { insts := [VInst.const .w64 1 200], term := .br 3 },
    { insts := [], term := .ret 1 }
  ]

/-- Block 1 puts `v1` in `r0` while Block 2 puts `v1` in `r1` with no edge move.
 -/
@[expose] def mutant5bBadJoinAlloc : AllocFunc where
  numPRegs := 2
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [
    { insts := [{ edits := [], op := MInstOp.const .w64 (.preg r0) 1 }],
      term := .condBr [] (.preg r0) [] 1 [] 2 },
    { insts := [{ edits := [], op := MInstOp.const .w64 (.preg r0) 100 }],
      term := .br [] 3 },
    { insts := [{ edits := [], op := MInstOp.const .w64 (.preg r1) 200 }],
      term := .br [] 3 },
    { insts := [], term := .ret [] (.preg r0) }
  ]

@[expose] def mutant5bJoinBlockIn : List SymState :=
  [[], [], [], [{ alloc := .preg r0, width := .w64, vreg := 1 }]]

/-- **Mutant 5 Kill (Gap Class 4):** Forging an unseeded binding at `entry` via
a loop back-edge (`Top` attack) is rejected (`= false`), and a CFG join
mismatch without an edge move is rejected (`= false`). -/
theorem mutant5_entry_top_backedge_forgery_rejected :
    checkRegAlloc emptyAbi mutant5LoopVFunc mutant5LoopAlloc mutant5ForgedBlockIn = false ∧
    checkRegAlloc emptyAbi mutant5bJoinVFunc mutant5bBadJoinAlloc mutant5bJoinBlockIn = false :=
  ⟨rfl, rfl⟩

/-! ## 5. Gap Class 5 — Mutants 6 & 7: Sub-Register / SIMD `WriteMode` & Callee-Save -/

/-- Source: `v0 := 0x010000000000002A (w64); v1 := 0xFF (w8); ret v0`. -/
@[expose] def mutant6aSubRegW8VFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [VInst.const .w64 0 0x010000000000002A, VInst.const .w8 1 0xFF]
    term := .ret 0
  }]

/-- Mutant 6a: writes `v1` to `al` (`r0` at `.w8`) while `v0` is live in `rax`
(`r0` at `.w64`), then attempts to return `v0` from `r0`. `killAllocFamily`
kills the `.w64` binding and rejects! -/
@[expose] def mutant6aSubRegW8BadAlloc : AllocFunc where
  numPRegs := 2
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 0x010000000000002A },
      { edits := [], op := MInstOp.const .w8 (.preg r0) 0xFF }
    ]
    term := .ret [] (.preg r0)
  }]

/-- Source: `v0 := 0x010000000000002A (w64); v1 := 0x2A (w32); ret v0`. -/
@[expose] def mutant6bSubRegW32VFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [VInst.const .w64 0 0x010000000000002A, VInst.const .w32 1 0x2A]
    term := .ret 0
  }]

/-- Mutant 6b: writes `v1` to `eax` (`r0` at `.w32`), zeroing `[63:32]` of live
`v0` in `rax` (`r0` at `.w64`). -/
@[expose] def mutant6bSubRegW32BadAlloc : AllocFunc where
  numPRegs := 2
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 0x010000000000002A },
      { edits := [], op := MInstOp.const .w32 (.preg r0) 0x2A }
    ]
    term := .ret [] (.preg r0)
  }]

/-- **Mutant 6 Kill (Gap Class 5a):**
1. Partial `w8` (`al`) write kills live `w64` (`rax`) in the same `PReg` family
   (`checkRegAlloc = false`);
2. Zero-extending `w32` (`eax`) write kills live `w64` (`rax`) in the same
   `PReg` family (`checkRegAlloc = false`);
3. VEX-128 (`vex128ZeroUpper`) reload into `xmm0` clobbering co-allocated live
   `ymm0` is rejected (`checkWriteSafe = false`) and concretely zeroes `ymmHi`.
 -/
theorem mutant6_subreg_and_vex128_clobber_rejected :
    let ymmHi0 := PhysLoc.reg r0 .ymmHi128
    let xmm0 := PhysLoc.reg r0 vex128ZeroUpper.1
    let spillXmm := PhysLoc.spill 0 .xmm128
    let hiSeed : BitVec 128 := BitVec.ofNat 128 0xCAFEBABEDEADBEEF
    let stSimd : SimdAllocState :=
      { regs := fun _ => { b0 := BitVec.ofNat 8 1, ymmHi := hiSeed }
      , stack := fun _ => { b0 := BitVec.ofNat 8 9 } }
    checkRegAlloc emptyAbi mutant6aSubRegW8VFunc mutant6aSubRegW8BadAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant6bSubRegW32VFunc mutant6bSubRegW32BadAlloc [[]] = false ∧
    checkWriteSafe [(ymmHi0, 1), (spillXmm, 2)] xmm0 vex128ZeroUpper.2 = false ∧
    ((execSimdMove stSimd spillXmm xmm0 vex128ZeroUpper.2).regs r0).ymmHi =
      BitVec.ofNat 128 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Source for callee-save straight-line check:
`v0 := 50; v1 := call(v0)->100; v2 := v0 + v1; ret v2`. -/
@[expose] def mutant7aCalleeSaveVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      VInst.const .w64 0 50,
      VInst.call 1 0 100,
      VInst.binop .add .w64 2 0 1
    ]
    term := .ret 2
  }]

/-- Mutant 7a: overwrites callee-saved `r3` without saving/restoring `r3`. -/
@[expose] def mutant7aNoRestoreAlloc : AllocFunc where
  numPRegs := 4
  numSpills := 1
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r3) 50 },
      { edits := [], op := MInstOp.call (.preg r0) (.preg r3) 100 [r0, r1] },
      { edits := [], op := MInstOp.binop .add .w64 (.preg r0) (.preg r3) (.preg r0) }
    ]
    term := .ret [] (.preg r0)
  }]

/-- Diamond CFG for shrink-wrap callee-save check: entry arg `v0` selects fast
path (Block 1, untouched `r3`) or slow path (Block 2, uses `r3` across call). -/
@[expose] def shrinkWrapVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [
    { insts := [], term := .condBr 0 2 1 },
    { insts := [VInst.const .w64 1 11], term := .ret 1 },
    { insts := [
        VInst.const .w64 2 50,
        VInst.call 3 2 100,
        VInst.binop .add .w64 4 2 3
      ],
      term := .ret 4 }
  ]

@[expose] noncomputable def shrinkWrapAbi : AbiConfig :=
  calleeSaveAbi [{ alloc := .preg r0, width := .w64, vreg := 0 }] [r3] [r0, r1]

@[expose] def shrinkWrapBlockIn : List SymState :=
  [ [{ alloc := .preg r0, width := .w64, vreg := 0 },
     { alloc := .preg r3, width := .w64, vreg := calleeSaveToken r3 }]
  , [{ alloc := .preg r3, width := .w64, vreg := calleeSaveToken r3 }]
  , [{ alloc := .preg r3, width := .w64, vreg := calleeSaveToken r3 }] ]

/-- Mutant 7b: shrink-wrapped slow path spills `r3` into `spill 0` and uses `r3`
across `call`, but FORGETS the epilogue `shrinkWrapRestoreMove r3 0` before
`ret`. -/
@[expose] def mutant7bMissingShrinkWrapRestore : AllocFunc where
  numPRegs := 4
  numSpills := 1
  numLocals := 0
  entry := 0
  blocks := [
    { insts := [], term := .condBr [] (.preg r0) [] 2 [] 1 },
    { insts := [{ edits := [], op := MInstOp.const .w64 (.preg r0) 11 }],
      term := .ret [] (.preg r0) },
    { insts := [
        { edits := [shrinkWrapSaveMove r3 0],
          op := MInstOp.const .w64 (.preg r3) 50 },
        { edits := [],
          op := MInstOp.call (.preg r0) (.preg r3) 100 [r0, r1] },
        { edits := [],
          op := MInstOp.binop .add .w64 (.preg r0) (.preg r3) (.preg r0) }
      ],
      term := .ret [] (.preg r0) }
  ]

/-- Mutant 7c: untrusted allocator omits ABI `callerSaved` (`[r0, r1]`) on
`MInstOp.call` to keep a live value across a call in caller-saved `r1`. -/
@[expose] def mutant7cCallerSavedBypass : AllocFunc where
  numPRegs := 4
  numSpills := 1
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r1) 50 },
      { edits := [], op := MInstOp.call (.preg r0) (.preg r1) 100 [] },
      { edits := [], op := MInstOp.binop .add .w64 (.preg r0) (.preg r1) (.preg r0) }
    ]
    term := .ret [] (.preg r0)
  }]

/-- **Mutant 7 Kill (Gap Class 5b + Caller-Saved ABI Enforcement):** Missing
callee-save restoration (straight-line and shrink-wrapped) and untrusted
omission of `abi.callerSaved` on `.call` are all rejected (`= false`). -/
theorem mutant7_missing_callee_save_restore_rejected :
    checkRegAlloc (calleeSaveAbi [] [r3] [r0, r1]) mutant7aCalleeSaveVFunc
      mutant7aNoRestoreAlloc [initialCalleeSaveState [r3]] = false ∧
    checkRegAlloc shrinkWrapAbi shrinkWrapVFunc mutant7bMissingShrinkWrapRestore
      shrinkWrapBlockIn = false ∧
    checkRegAlloc (calleeSaveAbi [] [r3] [r0, r1]) mutant7aCalleeSaveVFunc
      mutant7cCallerSavedBypass [initialCalleeSaveState [r3]] = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## 6. Additional Classic Negative Controls -/

/-- Source for cyclic parallel-move test:
`v0 := 10; v1 := 20; v2 := v0 - v1; ret v2`. -/
@[expose] def cyclicMoveVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      VInst.const .w64 0 10,
      VInst.const .w64 1 20,
      VInst.binop .sub .w64 2 0 1
    ]
    term := .ret 2
  }]

/-- Buggy sequential swap `r0 := r1; r1 := r0` without a scratch register. -/
@[expose] def cyclicMoveBadAlloc : AllocFunc where
  numPRegs := 3
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
      { edits := [], op := MInstOp.const .w64 (.preg r1) 20 },
      { edits := [
          { into := .preg r0, from_ := .preg r1, width := .w64 },
          { into := .preg r1, from_ := .preg r0, width := .w64 }
        ],
        op := MInstOp.binop .sub .w64 (.preg r0) (.preg r1) (.preg r0) }
    ]
    term := .ret [] (.preg r0)
  }]

/-- Illegal stack-to-stack `EditMove` (`spill 1 := spill 0`). -/
@[expose] def stackToStackBadAlloc : AllocFunc where
  numPRegs := 2
  numSpills := 2
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w64 (.spill 0) 42 }
    ]
    term := .ret
      [{ into := .spill 1, from_ := .spill 0, width := .w64 },
       { into := .preg r0, from_ := .spill 1, width := .w64 }]
      (.preg r0)
  }]

/-- Reading `rax` (`.w64`) directly after writing only `al` (`.w8`) without
`zext`. -/
@[expose] def subregNoZextVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{ insts := [VInst.const .w8 0 0x2A], term := .ret 0 }]

@[expose] def subregNoZextBadAlloc : AllocFunc where
  numPRegs := 2
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [{ edits := [], op := MInstOp.const .w8 (.preg r0) 0x2A }]
    term := .ret [] (.preg r0)
  }]

/-- Bonus negative controls: scratchless cyclic move, stack-to-stack edit move,
and unextended `w8 -> w64` read are all rejected (`= false`). -/
theorem bonus_negative_controls_rejected :
    checkRegAlloc emptyAbi cyclicMoveVFunc cyclicMoveBadAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant1VFunc stackToStackBadAlloc [[]] = false ∧
    checkRegAlloc emptyAbi subregNoZextVFunc subregNoZextBadAlloc [[]] = false :=
  ⟨rfl, rfl, rfl⟩

/-! ## 7. Positive Controls: Ion-Style CFG, Legacy SSE + `zext` + Trace, Shrink-Wrap -/

/-- **Positive Control 1 (Ion-Style Multi-Block CFG):**
Diamond CFG exercising:
- scratch-broken 2-cycle parallel swap (`r0 ↔ r1` via `r2`);
- valid two-address `Reuse(0)` `multiOp` with checked `Late` `Use` and second
  `FixedReg r2` `Late` `Def` (and clobber `r3`);
- spill/reload across a call clobbering `[r0, r1]`;
- CFG join reconciled by an outgoing edge move (`r0 := r1`);
- compact sparse certificate (`checkRegAllocCompact`). -/
@[expose] def pos1IonVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [
    -- Block 0: define cond, v1, v2; branch to 1 or 2
    { insts := [
        VInst.const .w64 0 1,
        VInst.const .w64 1 10,
        VInst.const .w64 2 20
      ],
      term := .condBr 0 1 2 },
    -- Block 1: scratch swap + Reuse(0) multiOp + spill across call -> br 3
    { insts := [
        VInst.multiOp 1
          [{ width := .w64, vreg := 1, constraint := .reg }]
          []
          [{ width := .w64, vreg := 2, constraint := .reg }]
          [{ width := .w64, vreg := 3, constraint := .reuse 0 },
           { width := .w64, vreg := 4, constraint := .fixedReg r2 }]
          [r3],
        VInst.call 5 3 100,
        VInst.binop .add .w64 6 3 5
      ],
      term := .br 3 },
    -- Block 2: alternate path placing v6 in r1 -> edge move into r0 -> br 3
    { insts := [VInst.binop .add .w64 6 1 2],
      term := .br 3 },
    -- Block 3: join returning v6
    { insts := [], term := .ret 6 }
  ]

@[expose] def pos1IonAlloc : AllocFunc where
  numPRegs := 4
  numSpills := 1
  numLocals := 0
  entry := 0
  blocks := [
    { insts := [
        { edits := [], op := MInstOp.const .w64 (.preg r2) 1 },
        { edits := [], op := MInstOp.const .w64 (.preg r0) 10 },
        { edits := [], op := MInstOp.const .w64 (.preg r1) 20 }
      ],
      term := .condBr [] (.preg r2) [] 1 [] 2 },
    { insts := [
        -- Single 2-cycle swap (r0 <-> r1 using scratch r2), leaving r0=v2,
        -- r1=v1, followed by Reuse(0) multiOp with Early Use r1, Late Use r0,
        -- and FixedReg r2 Late Def.
        { edits := [
            { into := .preg r2, from_ := .preg r0, width := .w64 },
            { into := .preg r0, from_ := .preg r1, width := .w64 },
            { into := .preg r1, from_ := .preg r2, width := .w64 }
          ],
          op := MInstOp.multiOp 1
            [{ width := .w64, alloc := .preg r1, constraint := .reg }]
            []
            [{ width := .w64, alloc := .preg r0, constraint := .reg }]
            [{ width := .w64, alloc := .preg r1, constraint := .reuse 0 },
             { width := .w64, alloc := .preg r2, constraint := .fixedReg r2 }]
            [r3] },
        -- Spill v3 (in r1) before call clobbering [r0, r1]
        { edits := [{ into := .spill 0, from_ := .preg r1, width := .w64 }],
          op := MInstOp.call (.preg r0) (.preg r1) 100 [r0, r1] },
        -- Reload v3 from spill 0 into r1, add v3 + v5 into r0
        { edits := [{ into := .preg r1, from_ := .spill 0, width := .w64 }],
          op := MInstOp.binop .add .w64 (.preg r0) (.preg r1) (.preg r0) }
      ],
      term := .br [] 3 },
    { insts := [
        { edits := [], op := MInstOp.binop .add .w64 (.preg r1) (.preg r0) (.preg r1) }
      ],
      -- Edge move reconciles Block 2's r1 into Join Block 3's r0
      term := .br [{ into := .preg r0, from_ := .preg r1, width := .w64 }] 3 },
    { insts := [], term := .ret [] (.preg r0) }
  ]

@[expose] def pos1IonSparseCert : SparseBlockCert :=
  [ (1, [{ alloc := .preg r0, width := .w64, vreg := 1 },
         { alloc := .preg r1, width := .w64, vreg := 2 }])
  , (2, [{ alloc := .preg r0, width := .w64, vreg := 1 },
         { alloc := .preg r1, width := .w64, vreg := 2 }])
  , (3, [{ alloc := .preg r0, width := .w64, vreg := 6 }]) ]

/-- **Positive Control 1 Accepted:** Ion-style CFG passes both `checkRegAlloc`
and compact sparse `checkRegAllocCompact` (`= true`). -/
theorem pos1_ion_cfg_split_reuse_scratch_accepted :
    checkRegAllocCompact emptyAbi pos1IonVFunc pos1IonAlloc pos1IonSparseCert = true ∧
    checkRegAlloc emptyAbi pos1IonVFunc pos1IonAlloc
      (materializeSparseCert pos1IonVFunc.blocks.length pos1IonSparseCert) = true :=
  ⟨rfl, rfl⟩

/-- **Positive Control 2 (Legacy SSE + Explicit GPR `zext` + Compact Trace):**
 -/
@[expose] def pos2ZextVFunc : VFunc where
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [VInst.const .w8 0 0x2A, VInst.zext .w64 .w8 1 0]
    term := .ret 1
  }]

@[expose] def pos2ZextAlloc : AllocFunc where
  numPRegs := 2
  numSpills := 0
  numLocals := 0
  entry := 0
  blocks := [{
    insts := [
      { edits := [], op := MInstOp.const .w8 (.preg r0) 0x2A },
      { edits := [], op := MInstOp.zext .w64 .w8 (.preg r0) (.preg r0) }
    ]
    term := .ret [] (.preg r0)
  }]

@[expose] def pos2CompactTrace : List TraceEvent :=
  [ .defClobber (.preg r0) .w64 0 99 []
  , .move { into := .spill 0, from_ := .preg r0, width := .w64 }
  , .defClobber (.preg r1) .w64 1 7 [r0]
  , .move { into := .preg r0, from_ := .spill 0, width := .w64 }
  , .assertHold (.preg r0) .w64 0
  , .assertHold (.preg r1) .w64 1 ]

/-- **Positive Control 2 Accepted:**
1. Legacy SSE 128-bit reload (`legacySsePreserveUpper`) passes `checkWriteSafe`
   and preserves `ymmHi` concretely;
2. Explicit `w8 -> w64` `zext` promotion passes `checkRegAlloc`;
3. Compact linear trace with spill, call clobber, reload, and `.assertHold`
   succeeds (`isSome = true`). -/
theorem pos2_legacy_sse_and_subreg_zext_accepted :
    let ymmHi0 := PhysLoc.reg r0 .ymmHi128
    let xmm0 := PhysLoc.reg r0 legacySsePreserveUpper.1
    let spillXmm := PhysLoc.spill 0 .xmm128
    let hiSeed : BitVec 128 := BitVec.ofNat 128 0xCAFEBABEDEADBEEF
    let stSimd : SimdAllocState :=
      { regs := fun _ => { b0 := BitVec.ofNat 8 1, ymmHi := hiSeed }
      , stack := fun _ => { b0 := BitVec.ofNat 8 9 } }
    checkWriteSafe [(ymmHi0, 1), (spillXmm, 2)] xmm0 legacySsePreserveUpper.2 = true ∧
    ((execSimdMove stSimd spillXmm xmm0 legacySsePreserveUpper.2).regs r0).ymmHi = hiSeed ∧
    checkRegAlloc emptyAbi pos2ZextVFunc pos2ZextAlloc [[]] = true ∧
    (checkCompactTrace 2 1 [] pos2CompactTrace).isSome = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Positive Control 3 (Shrink-Wrapped Callee-Saved Fast/Slow Paths):**
Fast path (Block 1) touches only caller-saved `r0` (0 callee-save moves);
slow path (Block 2) saves `r3` via `shrinkWrapSaveMove r3 0`, uses `r3` across
a call clobbering `[r0, r1]`, and restores `r3` via `shrinkWrapRestoreMove r3 0`
before returning. -/
@[expose] def pos3ShrinkWrapAlloc : AllocFunc where
  numPRegs := 4
  numSpills := 1
  numLocals := 0
  entry := 0
  blocks := [
    { insts := [], term := .condBr [] (.preg r0) [] 2 [] 1 },
    { insts := [{ edits := [], op := MInstOp.const .w64 (.preg r0) 11 }],
      term := .ret [] (.preg r0) },
    { insts := [
        { edits := [shrinkWrapSaveMove r3 0],
          op := MInstOp.const .w64 (.preg r3) 50 },
        { edits := [],
          op := MInstOp.call (.preg r0) (.preg r3) 100 [r0, r1] },
        { edits := [],
          op := MInstOp.binop .add .w64 (.preg r0) (.preg r3) (.preg r0) }
      ],
      term := .ret [shrinkWrapRestoreMove r3 0] (.preg r0) }
  ]

/-- **Positive Control 3 Accepted:** Shrink-wrapped diamond CFG passes
`checkRegAlloc` and `vfuncPreservesTokens`. -/
theorem pos3_shrink_wrap_fast_slow_path_accepted :
    checkRegAlloc shrinkWrapAbi shrinkWrapVFunc pos3ShrinkWrapAlloc shrinkWrapBlockIn = true ∧
    vfuncPreservesTokens [r3] shrinkWrapVFunc = true :=
  ⟨rfl, rfl⟩

/-- End-to-end instantiation of `callee_saved_preserved_of_checkRegAlloc` on the
shrink-wrapped fast/slow CFG, proving callee-saved `r3` is preserved on every
terminating path (zero-cost fast path and spill/call/restore slow path). -/
theorem pos3_shrink_wrap_callee_saved_preserved
    (clobberVal : PReg → Nat) (fuel : Nat) (vs0 : VState) (as0 : AllocState)
    (vo : VRetObs)
    (hVBlk : vs0.block = 0) (hABlk : as0.block = 0)
    (hArg : readAllocWidth as0.pregs as0.spills (.preg r0) .w64 =
      truncateWidth .w64 (vs0.vregs 0))
    (hTok : vs0.vregs (calleeSaveToken r3) = as0.pregs r3)
    (hTerm : evalSteps (anVRegMachineFull sampleMultiSem shrinkWrapVFunc) fuel vs0 =
      .terminal vo) :
    ∃ ao : AllocRetObs,
      evalSteps (anAllocMachineFull sampleMultiSem clobberVal shrinkWrapAbi
        pos3ShrinkWrapAlloc) fuel as0 = .terminal ao ∧
      ao.retVal = vo.retVal ∧
      readSubReg64 (ao.pregs r3) .w64 = readSubReg64 (as0.pregs r3) .w64 := by
  have hRes :=
    callee_saved_preserved_of_checkRegAlloc sampleMultiSem clobberVal
      [{ alloc := .preg r0, width := .w64, vreg := 0 }] [r3] [r0, r1]
      shrinkWrapVFunc pos3ShrinkWrapAlloc shrinkWrapBlockIn
      pos3_shrink_wrap_fast_slow_path_accepted.1
      pos3_shrink_wrap_fast_slow_path_accepted.2
      fuel vs0 as0 vo hVBlk hABlk
      (fun _ hLt => nomatch hLt)
      (fun b hMem => by
        cases hMem with
        | head => exact hArg
        | tail _ hNil => nomatch hNil)
      (fun r hrIn => by
        cases hrIn with
        | head => exact hTok
        | tail _ hNil => nomatch hNil)
      hTerm
  have ⟨ao, hATerm, hRet, hPres⟩ := hRes
  exact ⟨ao, hATerm, hRet, hPres r3 (List.Mem.head [])⟩

/-- **Gate Acceptance and Witness-Padding Rejection (`regAllocGate`):**
Verifies `Anneal.Hybrid.evalGate (regAllocGate ...)` accepts `pos2ZextAlloc`
within the witness cap and rejects empty-list padding `[[], [], [], []]` with
`HybridErr.witnessOversized` when `blockInWitnessSize` exceeds `maxBindings`. -/
theorem regAllocGate_accepts_and_rejects_empty_padding :
    let g := regAllocGate sampleMultiSem (fun _ => 0) emptyAbi (fun _ => 2)
    (match Anneal.Hybrid.evalGate (E := Unit) g pos2ZextVFunc
        (Anneal.Hybrid.RawOutcome.candidate pos2ZextAlloc [[]]) with
      | .ok af => Nat.beq af.numPRegs 2
      | .error _ => false) = true ∧
    (match Anneal.Hybrid.evalGate (E := Unit) g pos2ZextVFunc
        (Anneal.Hybrid.RawOutcome.candidate pos2ZextAlloc [[], [], [], []]) with
      | .error (.witnessOversized _ _) => true
      | .error .producerTrapped => false
      | .error (.producerFailed _) => false
      | .error .rejectedByChecker => false
      | .ok _ => false) = true :=
  ⟨rfl, rfl⟩

/-- Summary theorem aggregating all `7/7` planted mutant kills (`5` gap
classes), untrusted constraint/clobber/caller-saved bypass rejections, and
`3/3` positive controls (Ion, SSE/`zext`/trace, shrink-wrap). -/
theorem all_seven_mutants_killed_and_controls_pass :
    checkRegAlloc emptyAbi mutant1VFunc mutant1BadAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant1VFunc mutant1bInflatedPRegsAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant2VFunc mutant2aBadLateUseAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant2VFunc mutant2bBadLateConstraintAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant2VFunc mutant2cConstraintBypassAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant2dClobberVFunc mutant2dClobberBypassAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant3VFunc mutant3aEarlyDefAliasesEarlyUse [[]] = false ∧
    checkRegAlloc emptyAbi mutant3VFunc mutant3bEarlyDefClobbersLateUse [[]] = false ∧
    checkRegAlloc emptyAbi mutant4aVFunc mutant4aDupLateDefs [[]] = false ∧
    checkRegAlloc emptyAbi mutant3VFunc mutant4bEarlyAndLateDupDef [[]] = false ∧
    checkRegAlloc emptyAbi mutant4cVFunc mutant4cDupEarlyDefs [[]] = false ∧
    checkRegAlloc emptyAbi mutant5LoopVFunc mutant5LoopAlloc mutant5ForgedBlockIn = false ∧
    checkRegAlloc emptyAbi mutant6aSubRegW8VFunc mutant6aSubRegW8BadAlloc [[]] = false ∧
    checkRegAlloc emptyAbi mutant6bSubRegW32VFunc mutant6bSubRegW32BadAlloc [[]] = false ∧
    checkWriteSafe [(.reg r0 .ymmHi128, 1), (.spill 0 .xmm128, 2)]
      (.reg r0 vex128ZeroUpper.1) vex128ZeroUpper.2 = false ∧
    checkWriteSafe [(.reg r0 .ymmHi128, 1), (.spill 0 .xmm128, 2)]
      (.reg r0 legacySsePreserveUpper.1) legacySsePreserveUpper.2 = true ∧
    checkRegAlloc (calleeSaveAbi [] [r3] [r0, r1]) mutant7aCalleeSaveVFunc
      mutant7aNoRestoreAlloc [initialCalleeSaveState [r3]] = false ∧
    checkRegAlloc shrinkWrapAbi shrinkWrapVFunc mutant7bMissingShrinkWrapRestore
      shrinkWrapBlockIn = false ∧
    checkRegAlloc (calleeSaveAbi [] [r3] [r0, r1]) mutant7aCalleeSaveVFunc
      mutant7cCallerSavedBypass [initialCalleeSaveState [r3]] = false ∧
    checkRegAllocCompact emptyAbi pos1IonVFunc pos1IonAlloc pos1IonSparseCert = true ∧
    checkRegAlloc emptyAbi pos2ZextVFunc pos2ZextAlloc [[]] = true ∧
    checkRegAlloc shrinkWrapAbi shrinkWrapVFunc pos3ShrinkWrapAlloc shrinkWrapBlockIn = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Anneal.Backend.RegAlloc.Canaries
