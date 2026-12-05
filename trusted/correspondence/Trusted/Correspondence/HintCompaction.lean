-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

-- anneal-trust-tier: candidate:mir_semantics
prelude
import Init.NotationExtra
import Init.Data.BitVec.BasicAux
import Trusted.MirAst
import Trusted.MirModel
import Trusted.MirSemantics

namespace Trusted.Correspondence

open Trusted.MirAst Trusted.MirSemantics

/-!
# Hint-Marker Elision and `local_tys` Compaction (`Trusted.Correspondence.HintCompaction`)

Trusted specification of the narrow capture-side exception to direct 1:1 local
preservation (`trusted/rustc-capture/src/extract.rs`, `--hint-mode compact`):

1. **Exact 3-statement unit-marker triple:** When a hint-marker macro expands to
   bare `()` or `{ () }`, `rustc`'s `Runtime(PostCleanup)` MIR emits an isolated
   3-statement triple on a fresh unit-typed temporary `_k` (`k > argumentCount`,
   `locals[k] = .unit`):
   - `StorageLive(_k)`
   - `_k = ()` (`Rvalue.aggregateTuple []`, semantically identical under
     `evalStatementV2` to `Rvalue.use (.constant ⟨.unit, .zeroSized⟩)`)
   - `StorageDead(_k)`
2. **Local-table compaction and renumbering:** Deleting the isolated triple(s),
   removing `_k` from `Body.locals`, and decrementing every remaining local
   index `i > k` by `1` (`remapLocalId k i`) restores a hint-free `Body` while
   leaving `Program.mirProfileVersion` unchanged in the Lean model.
3. **Top-level claim (`HintMarkerCompactionClaim`):** States:
   - the exact 3-step no-op and unit-constant equivalence of the `rustc`
     `AggregateTuple []` marker triple under `evalStatementV2`, plus whole-
     program Profile v2 normalization (`normalizeTupleMarkersProg`);
   - full multi-body Profile v1 operational equivalence (`WellFormed`,
     `Behavior`, `Diverges`, and `ReachesResult` for all faults) between `p`
     and `compactProgUnitLocal p bIdx k` (and iterated compaction over any
     sequence of isolated unit-marker locals) for bodies already in
     unit-constant form (`bodyHasNoTupleMarkerTriple body k = true`);
   - full multi-body Profile v2 operational equivalence (`WellFormedV2`,
     `BehaviorV2`, `DivergesV2`, and `ReachesResultV2` for all faults) between
     `p` and `compactProgUnitLocal p bIdx k` (and iterated compaction over any
     sequence of isolated unit-marker locals), composing directly with the
     Profile v2 tuple-marker normalization clause; and
   - non-vacuity canaries for both Profile v1 (a concrete 2-block
     `goto -> return` scalar body) and Profile v2 (a concrete 3-block
     `&[u8]` + `&mut u32` loop body statically admitted by
     `BodyStaticAdmittedV2`), each witnessing compaction to its exact
     hint-free baseline.

**Profile-version preservation:** When `trusted/rustc-capture` elides only
`ConstLit::ZeroSized` unit-constant marker triples (e.g. `{{}}`), the
pre-compaction body already satisfies `bodyHasNoTupleMarkerTriple = true`, so
Profile v1 bodies remain at `mirProfileVersion = 1` (discharged by Clauses 3–4
under `eval`) and Profile v2 bodies remain at `mirProfileVersion = 2`
(discharged by Clauses 3v2–4v2 under `evalV2`). When capture elides any
`Rvalue.aggregateTuple []` marker triple (e.g. bare `()`), the pre-compaction
program is in Profile v2, so `trusted/rustc-capture` preserves
`mirProfileVersion >= 2` (`ir::Program::preserve_profile_v2`), discharging
end-to-end equivalence strictly within `evalV2` via Clauses 1–2 composed with
Clauses 3v2–4v2 with no cross-profile assumption.
-/

/-! ## Pure Structural Helpers for Local Removal and Renumbering -/

/-- Delete the element at index `k` from `xs` (leaving `xs` unchanged if
`k ≥ xs.length`). -/
noncomputable def removeAt {α : Type} : Nat → List α → List α
  | _, [] => []
  | 0, _ :: rest => rest
  | n + 1, x :: rest => x :: removeAt n rest

/-- Replace element `idx` in `xs` with `v` (leaving `xs` unchanged if
`idx ≥ xs.length`). -/
noncomputable def replaceAt {α : Type} : Nat → α → List α → List α
  | _, _, [] => []
  | 0, v, _ :: rest => v :: rest
  | n + 1, v, x :: rest => x :: replaceAt n v rest

/-- Renumber a local index after removing local `k`: indices `< k` stay
unchanged, and indices `> k` shift down by `1`. -/
noncomputable def remapLocalId (k : LocalId) (id : LocalId) : LocalId :=
  if Nat.blt id k then id else id - 1

/-- Renumber local indices inside a `ProjectionElem`. -/
noncomputable def remapProjElem (k : LocalId) : ProjectionElem → ProjectionElem
  | .index localId => .index (remapLocalId k localId)
  | e => e

/-- Renumber local indices inside a `Place`. -/
noncomputable def remapPlace (k : LocalId) (p : Place) : Place :=
  { localId := remapLocalId k p.localId
    projection := p.projection.map (remapProjElem k) }

/-- Renumber local indices inside an `Operand`. -/
noncomputable def remapOperand (k : LocalId) : Operand → Operand
  | .copy p => .copy (remapPlace k p)
  | .move p => .move (remapPlace k p)
  | .constant c => .constant c

/-- Renumber local indices inside an `Option Operand`. -/
noncomputable def remapOptOperand (k : LocalId) :
    Option Operand → Option Operand
  | none => none
  | some op => some (remapOperand k op)

/-- Renumber local indices inside an `Rvalue`. -/
noncomputable def remapRvalue (k : LocalId) : Rvalue → Rvalue
  | .use op => .use (remapOperand k op)
  | .binaryOp op lhs rhs =>
    .binaryOp op (remapOperand k lhs) (remapOperand k rhs)
  | .unaryOp op opnd => .unaryOp op (remapOperand k opnd)
  | .cast kind opnd ty => .cast kind (remapOperand k opnd) ty
  | .discriminant place => .discriminant (remapPlace k place)
  | .useRetag op => .useRetag (remapOperand k op)
  | .ref m place => .ref m (remapPlace k place)
  | .addressOf m place => .addressOf m (remapPlace k place)
  | .fakeAddressOf place => .fakeAddressOf (remapPlace k place)
  | .aggregateTuple fields => .aggregateTuple (fields.map (remapOperand k))
  | .aggregateArray elemTy elems =>
    .aggregateArray elemTy (elems.map (remapOperand k))
  | .repeat_ op elemTy count => .repeat_ (remapOperand k op) elemTy count
  | .aggregateRangeTo elemTy endOp =>
    .aggregateRangeTo elemTy (remapOperand k endOp)
  | .aggregateRangeFrom elemTy startOp =>
    .aggregateRangeFrom elemTy (remapOperand k startOp)
  | .aggregateRange elemTy startOp endOp =>
    .aggregateRange elemTy (remapOperand k startOp) (remapOperand k endOp)
  | .aggregateOption vi innerTy payload =>
    .aggregateOption vi innerTy (remapOptOperand k payload)
  | .aggregateStruct structTy fields =>
    .aggregateStruct structTy (fields.map (remapOperand k))
  | .aggregateAdtEnum enumTy vi fields =>
    .aggregateAdtEnum enumTy vi (fields.map (remapOperand k))
  | .aggregateOrdering tagBits => .aggregateOrdering tagBits
  | .unsupported => .unsupported

/-- Renumber local indices inside a `StatementKind`. -/
noncomputable def remapStmt (k : LocalId) : StatementKind → StatementKind
  | .assign dst rv => .assign (remapPlace k dst) (remapRvalue k rv)
  | .storageLive id => .storageLive (remapLocalId k id)
  | .storageDead id => .storageDead (remapLocalId k id)
  | .nop => .nop
  | .placeMention place => .placeMention (remapPlace k place)
  | .unsupported => .unsupported

/-- Renumber local indices inside a `TerminatorKind`. -/
noncomputable def remapTerminator (k : LocalId) :
    TerminatorKind → TerminatorKind
  | .goto tgt => .goto tgt
  | .switchInt discr targets => .switchInt (remapOperand k discr) targets
  | .return_ => .return_
  | .unreachable => .unreachable
  | .unwindResume => .unwindResume
  | .assert cond expected msg tgt unwind =>
    .assert (remapOperand k cond) expected msg tgt unwind
  | .call callee args dst tgt unwind =>
    .call callee (args.map (remapOperand k)) (remapPlace k dst) tgt unwind
  | .coreCall op args dst tgt unwind =>
    .coreCall op (args.map (remapOperand k)) (remapPlace k dst) tgt unwind
  | .sysrootCall op args dst tgt unwind =>
    .sysrootCall op (args.map (remapOperand k)) (remapPlace k dst) tgt unwind
  | .callNe eqCallee args dst tgt unwind =>
    .callNe eqCallee (args.map (remapOperand k)) (remapPlace k dst) tgt unwind
  | .callVia via callee args dst tgt unwind =>
    .callVia via callee (args.map (remapOperand k)) (remapPlace k dst)
      tgt unwind
  | .drop place tgt unwind => .drop (remapPlace k place) tgt unwind
  | .unsupported => .unsupported

/-! ## Marker Triple Recognition, Elision, and Isolation Predicate -/

/-- Whether `stmt` mentions `lid` in any place, operand, rvalue, or storage
marker. -/
noncomputable def stmtMentionsLocal (lid : LocalId) : StatementKind → Bool
  | .assign dst rv =>
    placeMentionsLocalV2 lid dst || rvalueMentionsLocalV2 lid rv
  | .storageLive id | .storageDead id => Nat.beq id lid
  | .placeMention place => placeMentionsLocalV2 lid place
  | .nop | .unsupported => false

/-- Whether `(s0, s1, s2)` is the exact `rustc` empty-tuple marker triple
`(StorageLive(k), _k = (), StorageDead(k))`. -/
noncomputable def isUnitTupleMarkerTriple (k : LocalId)
    (s0 s1 s2 : StatementKind) : Bool :=
  match s0, s1, s2 with
  | .storageLive k0, .assign dst (.aggregateTuple []), .storageDead k2 =>
    Nat.beq k0 k && Nat.beq dst.localId k && dst.projection.isEmpty &&
      Nat.beq k2 k
  | _, _, _ => false

/-- Whether `(s0, s1, s2)` is the semantically equivalent Profile v1 unit-const
marker triple `(StorageLive(k), _k = const (), StorageDead(k))`. -/
noncomputable def isUnitConstMarkerTriple (k : LocalId)
    (s0 s1 s2 : StatementKind) : Bool :=
  match s0, s1, s2 with
  | .storageLive k0,
    .assign dst (.use (.constant ⟨.unit, .zeroSized⟩)),
    .storageDead k2 =>
    Nat.beq k0 k && Nat.beq dst.localId k && dst.projection.isEmpty &&
      Nat.beq k2 k
  | _, _, _ => false

/-- Whether `(s0, s1, s2)` is either form of the isolated unit-marker triple
for local `k`. -/
noncomputable def isUnitMarkerTriple (k : LocalId)
    (s0 s1 s2 : StatementKind) : Bool :=
  isUnitTupleMarkerTriple k s0 s1 s2 || isUnitConstMarkerTriple k s0 s1 s2

/-- Delete every contiguous 3-statement unit-marker triple for `k` from a basic
block's statement list. -/
noncomputable def elideUnitMarkerTriples (k : LocalId) :
    List StatementKind → List StatementKind
  | s0 :: s1 :: s2 :: rest =>
    if isUnitMarkerTriple k s0 s1 s2 then
      elideUnitMarkerTriples k rest
    else
      s0 :: elideUnitMarkerTriples k (s1 :: s2 :: rest)
  | stmts => stmts

/-- Whether `stmts` contains no `isUnitTupleMarkerTriple k` (every elided
triple of `k`, if any, is already in unit-constant form). -/
noncomputable def stmtsHaveNoTupleMarkerTriple (k : LocalId) :
    List StatementKind → Bool
  | s0 :: s1 :: s2 :: rest =>
    if isUnitTupleMarkerTriple k s0 s1 s2 then
      false
    else if isUnitConstMarkerTriple k s0 s1 s2 then
      stmtsHaveNoTupleMarkerTriple k rest
    else
      stmtsHaveNoTupleMarkerTriple k (s1 :: s2 :: rest)
  | _ => true

/-- Replace every exact `rustc` empty-tuple marker triple
`(StorageLive(k), _k = (), StorageDead(k))` with the semantically identical
unit-constant triple `(StorageLive(k), _k = const (), StorageDead(k))`,
leaving statement indices, block lengths, and all other statements
unchanged. -/
noncomputable def normalizeTupleMarkersStmts (k : LocalId) :
    List StatementKind → List StatementKind
  | s0 :: s1 :: s2 :: rest =>
    if isUnitTupleMarkerTriple k s0 s1 s2 then
      s0 :: .assign ⟨k, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)) :: s2 ::
        normalizeTupleMarkersStmts k rest
    else if isUnitConstMarkerTriple k s0 s1 s2 then
      s0 :: s1 :: s2 :: normalizeTupleMarkersStmts k rest
    else
      s0 :: normalizeTupleMarkersStmts k (s1 :: s2 :: rest)
  | stmts => stmts

/-- Normalize all `AggregateTuple []` marker triples for `k` in `body` to
unit-constant form without changing `body.locals`, block counts, or statement
indices. -/
noncomputable def normalizeTupleMarkersBody (body : Body) (k : LocalId) :
    Body :=
  { body with
    basicBlocks := body.basicBlocks.map (fun bb =>
      { bb with statements := normalizeTupleMarkersStmts k bb.statements }) }

/-- Replace body `bIdx` in `p.bodies` with
`normalizeTupleMarkersBody body k`. -/
noncomputable def normalizeTupleMarkersProg (p : Program) (bIdx : DefId)
    (k : LocalId) : Program :=
  match MirSemantics.getElem? p.bodies bIdx with
  | none => p
  | some body =>
    { p with
      bodies := replaceAt bIdx (normalizeTupleMarkersBody body k) p.bodies }

/-- Whether `body` has no `AggregateTuple []` marker triples for `k` (all
marker triples of `k` are in unit-constant form, bridged from `rustc`'s
`AggregateTuple []` by Clauses 1–2 of `HintMarkerCompactionClaim`). -/
noncomputable def bodyHasNoTupleMarkerTriple (body : Body) (k : LocalId) :
    Bool :=
  body.basicBlocks.all (fun bb =>
    stmtsHaveNoTupleMarkerTriple k bb.statements)

/-- Elide all isolated unit-marker triples for `k` in `body`, delete `_k` from
`body.locals`, and renumber all subsequent local indices down by `1`. -/
noncomputable def compactBodyUnitLocal (body : Body) (k : LocalId) : Body :=
  { body with
    locals := removeAt k body.locals
    basicBlocks := body.basicBlocks.map (fun bb =>
      { bb with
        statements := (elideUnitMarkerTriples k bb.statements).map (remapStmt k)
        terminator := remapTerminator k bb.terminator }) }

/-- Replace body `bIdx` in `p.bodies` with `compactBodyUnitLocal body k`. -/
noncomputable def compactProgUnitLocal (p : Program) (bIdx : DefId)
    (k : LocalId) : Program :=
  match MirSemantics.getElem? p.bodies bIdx with
  | none => p
  | some body =>
    { p with bodies := replaceAt bIdx (compactBodyUnitLocal body k) p.bodies }

/-- Iterated compaction of a sequence of unit-marker locals on body `bIdx`
(matching simultaneous removal when applied in descending local-index
order). -/
noncomputable def compactProgUnitLocals (p : Program) (bIdx : DefId) :
    List LocalId → Program
  | [] => p
  | k :: rest => compactProgUnitLocals (compactProgUnitLocal p bIdx k) bIdx rest

/-- Static isolation precondition checked by `anneal-rustc-capture` before
eliding and compacting local `k`:
1. `k > body.argumentCount` (`_0` return place and `_1.._argumentCount`
   parameters are never removed);
2. `body.locals[k] = some .unit`; and
3. outside exact 3-statement unit-marker triples for `k`, local `k` is never
   mentioned in any remaining statement or terminator of `body`. -/
noncomputable def isIsolatedUnitMarkerLocal (body : Body) (k : LocalId) :
    Bool :=
  Nat.blt body.argumentCount k &&
    (match MirSemantics.getElem? body.locals k with
     | some .unit => true
     | _ => false) &&
    body.basicBlocks.all (fun bb =>
      (elideUnitMarkerTriples k bb.statements).all
        (fun s => !stmtMentionsLocal k s) &&
      !terminatorMentionsLocalV2 k bb.terminator)

/-- Sequential isolation precondition for iterated compaction over a list of
locals `ks` on body `bIdx` in `p`. -/
noncomputable def allIsolatedUnitMarkerLocals (p : Program) (bIdx : DefId) :
    List LocalId → Prop
  | [] => True
  | k :: rest =>
    (∃ body, MirSemantics.getElem? p.bodies bIdx = some body ∧
      isIsolatedUnitMarkerLocal body k = true ∧
      bodyHasNoTupleMarkerTriple body k = true) ∧
    allIsolatedUnitMarkerLocals (compactProgUnitLocal p bIdx k) bIdx rest

/-! ## Non-Vacuity Canary Fixture -/

/-- Concrete 2-block scalar body with a hint-marker triple on unit local `_2`
and a subsequent live local `_3 : u32` whose index compacts from `3` to `2`. -/
noncomputable def hintMarkerCanaryBody : Body where
  identity := "canary::hint_marker_compact"
  argumentCount := 1
  locals := [.int .i32 false, .int .i32 false, .unit, .int .i32 false]
  basicBlocks := [
    { statements := [
        .storageLive 3,
        .storageLive 2,
        .assign ⟨2, []⟩ (.aggregateTuple []),
        .storageDead 2,
        .assign ⟨3, []⟩ (.use (.copy ⟨1, []⟩))
      ]
      terminator := .goto 1
      cleanup := false },
    { statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨3, []⟩)),
        .storageDead 3
      ]
      terminator := .return_
      cleanup := false }
  ]

/-- Unit-constant counterpart of `hintMarkerCanaryBody`, directly witnessing
both `isIsolatedUnitMarkerLocal = true` and `bodyHasNoTupleMarkerTriple = true`
for Clauses 3 and 4 of `HintMarkerCompactionClaim`. -/
noncomputable def hintMarkerUnitConstCanaryBody : Body where
  identity := "canary::hint_marker_compact"
  argumentCount := 1
  locals := [.int .i32 false, .int .i32 false, .unit, .int .i32 false]
  basicBlocks := [
    { statements := [
        .storageLive 3,
        .storageLive 2,
        .assign ⟨2, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)),
        .storageDead 2,
        .assign ⟨3, []⟩ (.use (.copy ⟨1, []⟩))
      ]
      terminator := .goto 1
      cleanup := false },
    { statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨3, []⟩)),
        .storageDead 3
      ]
      terminator := .return_
      cleanup := false }
  ]

/-- Expected hint-free baseline body after compacting `_2` out of
`hintMarkerCanaryBody` (renumbering `_3 -> _2`). -/
noncomputable def hintMarkerCanaryBaselineBody : Body where
  identity := "canary::hint_marker_compact"
  argumentCount := 1
  locals := [.int .i32 false, .int .i32 false, .int .i32 false]
  basicBlocks := [
    { statements := [
        .storageLive 2,
        .assign ⟨2, []⟩ (.use (.copy ⟨1, []⟩))
      ]
      terminator := .goto 1
      cleanup := false },
    { statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨2, []⟩)),
        .storageDead 2
      ]
      terminator := .return_
      cleanup := false }
  ]

/-- Concrete Profile v2 loop body exercising `&[u8]` and `&mut u32` arguments
with an isolated unit-marker triple on `_3` (`AggregateTuple []`) and a
subsequent live local `_4 : u32` whose index compacts from `4` to `3`. -/
noncomputable def hintMarkerV2CanaryBody : Body where
  identity := "canary::hint_marker_v2_compact"
  argumentCount := 2
  locals := [
    .int .i32 false,
    .ref .shared (.slice (.int .i8 false)),
    .ref .mut (.int .i32 false),
    .unit,
    .int .i32 false
  ]
  basicBlocks := [
    { statements := [
        .storageLive 4,
        .assign ⟨4, []⟩ (.use (.copy ⟨2, [.deref]⟩))
      ]
      terminator := .goto 1
      cleanup := false },
    { statements := [
        .storageLive 3,
        .assign ⟨3, []⟩ (.aggregateTuple []),
        .storageDead 3,
        .assign ⟨2, [.deref]⟩ (.use (.copy ⟨4, []⟩))
      ]
      terminator := .switchInt (.copy ⟨4, []⟩) ⟨[(0, 2)], 1⟩
      cleanup := false },
    { statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨4, []⟩)),
        .storageDead 4
      ]
      terminator := .return_
      cleanup := false }
  ]

/-- Unit-constant counterpart of `hintMarkerV2CanaryBody`, witnessing both
`isIsolatedUnitMarkerLocal = true` and `bodyHasNoTupleMarkerTriple = true`
for Profile v2 compaction (Clauses 3v2 and 4v2). -/
noncomputable def hintMarkerV2UnitConstCanaryBody : Body where
  identity := "canary::hint_marker_v2_compact"
  argumentCount := 2
  locals := [
    .int .i32 false,
    .ref .shared (.slice (.int .i8 false)),
    .ref .mut (.int .i32 false),
    .unit,
    .int .i32 false
  ]
  basicBlocks := [
    { statements := [
        .storageLive 4,
        .assign ⟨4, []⟩ (.use (.copy ⟨2, [.deref]⟩))
      ]
      terminator := .goto 1
      cleanup := false },
    { statements := [
        .storageLive 3,
        .assign ⟨3, []⟩ (.use (.constant ⟨.unit, .zeroSized⟩)),
        .storageDead 3,
        .assign ⟨2, [.deref]⟩ (.use (.copy ⟨4, []⟩))
      ]
      terminator := .switchInt (.copy ⟨4, []⟩) ⟨[(0, 2)], 1⟩
      cleanup := false },
    { statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨4, []⟩)),
        .storageDead 4
      ]
      terminator := .return_
      cleanup := false }
  ]

/-- Expected hint-free Profile v2 baseline body after compacting `_3` out of
`hintMarkerV2CanaryBody` (renumbering `_4 -> _3`). -/
noncomputable def hintMarkerV2CanaryBaselineBody : Body where
  identity := "canary::hint_marker_v2_compact"
  argumentCount := 2
  locals := [
    .int .i32 false,
    .ref .shared (.slice (.int .i8 false)),
    .ref .mut (.int .i32 false),
    .int .i32 false
  ]
  basicBlocks := [
    { statements := [
        .storageLive 3,
        .assign ⟨3, []⟩ (.use (.copy ⟨2, [.deref]⟩))
      ]
      terminator := .goto 1
      cleanup := false },
    { statements := [
        .assign ⟨2, [.deref]⟩ (.use (.copy ⟨3, []⟩))
      ]
      terminator := .switchInt (.copy ⟨3, []⟩) ⟨[(0, 2)], 1⟩
      cleanup := false },
    { statements := [
        .assign ⟨0, []⟩ (.use (.copy ⟨3, []⟩)),
        .storageDead 3
      ]
      terminator := .return_
      cleanup := false }
  ]

/-- Profile v2 canary `Program` wrapping `hintMarkerV2CanaryBody`, witnessing
`BodyStaticAdmittedV2` non-vacuity alongside compaction. -/
noncomputable def hintMarkerV2CanaryProg : Program where
  bodies := [hintMarkerV2CanaryBody]
  entryDefId := 0
  pointerWidthBits := 64
  mirProfileVersion := 2
  scope := .unit

end Trusted.Correspondence
