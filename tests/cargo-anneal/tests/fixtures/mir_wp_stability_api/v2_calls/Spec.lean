-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- `Wrap(pub u32)`: 4 bytes, alignment `2^2`, single `u32` field at offset
0. -/
def wrapTy : MirTy := .struct_ ⟨2072207497, 4, 2, [0]⟩ [.int .i32 false]

/-- `<Wrap as Clone>::clone(&self)` returns a copy of `Wrap(self.0)` with
caller memory preserved. -/
def wrapCloneSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr self] =>
        ∃ (aid : AllocId) (x : Val),
          self.allocId = some aid ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i32 false)
            ⟨aid, self.offsetBytes.toNat⟩ = .ok (some x) ∧
          BehaviorV2 (entryProgForBody p 0) q
            (TerminalOut.returned ⟨.tuple [x], q.callerMem⟩)
      | _ => False

/-- `<Wrap as PartialEq>::eq(a, b)` compares `(*a).0` and `(*b).0`. -/
def wrapEqSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr pa, .ptr pb] =>
        ∃ (aidA aidB : AllocId) (sa sb : ScalarVal),
          pa.allocId = some aidA ∧
          pb.allocId = some aidB ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i32 false)
            ⟨aidA, pa.offsetBytes.toNat⟩ = .ok (some (.scalar sa)) ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i32 false)
            ⟨aidB, pb.offsetBytes.toNat⟩ = .ok (some (.scalar sb)) ∧
          BehaviorV2 (entryProgForBody p 1) q
            (TerminalOut.returned
              ⟨.bool (Nat.beq sa.bits.toNat sb.bits.toNat), q.callerMem⟩)
      | _ => False

/-- `eq_ref(a: &Wrap, b: &Wrap)` calls `<Wrap as PartialEq>::eq` via
`CallVia.refPartialEq false`. -/
def eqRefSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 2 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr pa, .ptr pb] =>
        ∃ (aidA aidB : AllocId) (sa sb : ScalarVal),
          pa.allocId = some aidA ∧
          pb.allocId = some aidB ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i32 false)
            ⟨aidA, pa.offsetBytes.toNat⟩ = .ok (some (.scalar sa)) ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i32 false)
            ⟨aidB, pb.offsetBytes.toNat⟩ = .ok (some (.scalar sb)) ∧
          BehaviorV2 (entryProgForBody p 2) q
            (TerminalOut.returned
              ⟨.bool (Nat.beq sa.bits.toNat sb.bits.toNat), q.callerMem⟩)
      | _ => False

/-- `ne_val(a: Wrap, b: Wrap)` dispatches `callNe` to `<Wrap as PartialEq>::eq`
and negates its boolean result. -/
def neValSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 3 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.tuple [.scalar sa], .tuple [.scalar sb]] =>
        BehaviorV2 (entryProgForBody p 3) q
          (TerminalOut.returned
            ⟨.bool (!Nat.beq sa.bits.toNat sb.bits.toNat), q.callerMem⟩)
      | _ => False

/-- `eq_direct(a: &Wrap, b: &Wrap)` performs a direct intra-crate `.call` to
`<Wrap as PartialEq>::eq`. -/
def eqDirectSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 4 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr pa, .ptr pb] =>
        ∃ (aidA aidB : AllocId) (sa sb : ScalarVal),
          pa.allocId = some aidA ∧
          pb.allocId = some aidB ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i32 false)
            ⟨aidA, pa.offsetBytes.toNat⟩ = .ok (some (.scalar sa)) ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i32 false)
            ⟨aidB, pb.offsetBytes.toNat⟩ = .ok (some (.scalar sb)) ∧
          BehaviorV2 (entryProgForBody p 4) q
            (TerminalOut.returned
              ⟨.bool (Nat.beq sa.bits.toNat sb.bits.toNat), q.callerMem⟩)
      | _ => False

/-- `dup_box(b: &Box<Wrap>)` clones a boxed `Wrap` via `CallVia.boxClone`,
allocating a fresh 4-byte heap buffer with zeroed provenance carrying the same
little-endian value bytes. -/
def dupBoxSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 5 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr b] =>
        ∃ (src : PtrVal) (srcId bId : AllocId) (srcAlloc : Allocation)
          (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
          readBoxFromRef (entryMemoryWithCaller q.callerMem) false wrapTy b =
            .ok ⟨wrapTy, src, none⟩ ∧
          src.allocId = some srcId ∧
          findAllocation srcId q.callerMem.allocations = some srcAlloc ∧
          srcAlloc.bytes =
            [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] ∧
          (∀ a : Allocation, a ∈ q.callerMem.allocations → a.allocId < bId) ∧
          BehaviorV2 (entryProgForBody p 5) q
            (TerminalOut.returned
              ⟨.boxPtr ⟨some bId, UInt64.ofNat 0, .isize⟩ none,
                ⟨q.callerMem.allocations ++
                  [⟨bId, 2, .mut,
                    [.init x0 none, .init x1 none, .init x2 none,
                      .init x3 none], true⟩]⟩⟩)
      | _ => False

def checkedSumInBounds (q : Query) : Prop :=
  match q.args with
  | [.scalar a, .scalar b] => a.bits.toNat + b.bits.toNat < Nat.pow 2 64
  | _ => False

def checkedSumPostReturn (q : Query) (out : Out) : Prop :=
  match q.args with
  | [.scalar a, .scalar b] =>
    match out.ret with
    | .scalar r =>
      r.width = .i64 ∧
      r.signed = false ∧
      r.bits.toNat = a.bits.toNat + b.bits.toNat ∧
      out.callerMem = q.callerMem
    | _ => False
  | _ => False

def checkedSumAllowAbort : SafeContractV2 := {
  behaviorPre := fun _ => True
  effects := { allowAbort := true }
  postReturn := checkedSumPostReturn
  postAbort := fun q cm =>
    match q.args with
    | [.scalar a, .scalar b] =>
      Nat.pow 2 64 ≤ a.bits.toNat + b.bits.toNat ∧ cm = q.callerMem
    | _ => False
}

def checkedSumNoAbort : SafeContractV2 := {
  behaviorPre := checkedSumInBounds
  effects := EffectMaskV2.noAbort
  postReturn := checkedSumPostReturn
}

def checkedSumSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 6 with
  | none => False
  | some body6 =>
    BodySatisfiesSafeContractV2 p 6 body6 checkedSumAllowAbort ∧
    BodySatisfiesSafeContractV2 p 6 body6 checkedSumNoAbort

def property (p : Program) : Prop :=
  wrapCloneSpec p ∧ wrapEqSpec p ∧ eqRefSpec p ∧ neValSpec p ∧
  eqDirectSpec p ∧ dupBoxSpec p ∧ checkedSumSpec p

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec

end
