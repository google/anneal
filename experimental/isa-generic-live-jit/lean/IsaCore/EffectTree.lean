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
public import Experimental.IsaGenericLiveJit.IsaCore.Outcome

@[expose] public section
namespace Experimental.IsaGenericLiveJit.IsaCore

/-- Effect requests emitted by a single instruction (weak-memory / MMIO / OS
seam). -/
inductive EffectReq where
  | readMem (addr : UInt64) (width : Nat) (ord : MemOrd)
  | writeMem (addr : UInt64) (width : Nat) (val : UInt64) (ord : MemOrd)
  | lrRead (addr : UInt64) (width : Nat) (ord : MemOrd)
  | scWrite (addr : UInt64) (width : Nat) (val : UInt64) (ord : MemOrd)
  | barrier (ord : MemOrd)
  | tlbOp (asid : UInt16) (vaddr : UInt64)
  | cacheOp (addr : UInt64)
  | xret (privLevel : Nat)
  | mmioRead (addr : UInt64) (width : Nat)
  deriving DecidableEq

/-- Reducible response type indexed by `EffectReq` so numeric ops reduce
directly. -/
abbrev EffectResp : EffectReq → Type
  | .readMem _ _ _ => UInt64
  | .writeMem _ _ _ _ => Unit
  | .lrRead _ _ _ => UInt64
  | .scWrite _ _ _ _ => Bool
  | .barrier _ => Unit
  | .tlbOp _ _ => Unit
  | .cacheOp _ => Unit
  | .xret _ => Unit
  | .mmioRead _ _ => UInt64

/-- Strictly positive, finite-depth instruction effect tree
(`0` `._unsafe_rec`). -/
inductive EffectTree (α : Type) where
  | pure (a : α)
  | call (req : EffectReq) (k : EffectResp req → EffectTree α)

/-- Sequential / oracle state handler folding `EffectTree` into a flat step
and trace. -/
structure MemHandler (Mem : Type) where
  handle : Mem → (req : EffectReq) → EffectResp req × Mem

/-- Pair a request and its observed response into an axiomatic `AccessEvent`. -/
def recordEvent (req : EffectReq) (resp : EffectResp req) : AccessEvent :=
  match req, resp with
  | .readMem a w o, v => .readMem a w v o
  | .writeMem a w v o, () => .writeMem a w v o
  | .lrRead a w o, v => .lrRead a w v o
  | .scWrite a w v o, ok => .scWrite a w v ok o
  | .barrier o, () => .barrier o
  | .tlbOp asid va, () => .tlbOp asid va
  | .cacheOp a, () => .cacheOp a
  | .xret p, () => .xret p
  | .mmioRead a w, v => .mmioRead a w v

/-- Structural interpreter from `EffectTree` to flat
`(result, nextMem, List AccessEvent)`
via `@EffectTree.rec` (`0` `._unsafe_rec`). -/
noncomputable def runEffectTree {Mem α : Type} (H : MemHandler Mem) (m : Mem) (t : EffectTree α) :
    α × Mem × List AccessEvent :=
  @EffectTree.rec α (fun _ => Mem → α × Mem × List AccessEvent)
    (fun a m' => (a, m', []))
    (fun req _ ih m' =>
      let p := H.handle m' req
      let ev := recordEvent req p.1
      let r := ih p.1 p.2
      (r.1, r.2.1, ev :: r.2.2))
    t m

/-- Pure register/ALU instructions (zero memory effects) reduce
definitionally. -/
theorem runEffectTree_pure {Mem α : Type} (H : MemHandler Mem) (m : Mem) (a : α) :
    runEffectTree H m (.pure a) = (a, m, []) := rfl

/-- Weak-memory trace membership: an event list `tr` is admitted by `t` iff some
response sequence realizes it. -/
inductive AdmitsTrace {α : Type} : EffectTree α → List AccessEvent → α → Prop where
  | pure (a : α) : AdmitsTrace (.pure a) [] a
  | call (req : EffectReq) (k : EffectResp req → EffectTree α)
      (resp : EffectResp req) (rest : List AccessEvent) (a : α) :
      AdmitsTrace (k resp) rest a →
      AdmitsTrace (.call req k) (recordEvent req resp :: rest) a

/-- Any sequential `MemHandler` execution is sound w.r.t. the general
`EffectTree` trace semantics. -/
theorem runEffectTree_admitsTrace {Mem α : Type} (H : MemHandler Mem) :
    ∀ (t : EffectTree α) (m : Mem),
      AdmitsTrace t (runEffectTree H m t).2.2 (runEffectTree H m t).1
  | .pure a, _ => .pure a
  | .call req k, m =>
    AdmitsTrace.call req k (H.handle m req).1
      (runEffectTree H (H.handle m req).2 (k (H.handle m req).1)).2.2
      (runEffectTree H (H.handle m req).2 (k (H.handle m req).1)).1
      (runEffectTree_admitsTrace H (k (H.handle m req).1) (H.handle m req).2)

end Experimental.IsaGenericLiveJit.IsaCore
