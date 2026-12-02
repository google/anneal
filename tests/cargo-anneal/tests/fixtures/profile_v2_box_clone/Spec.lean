-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirSemantics

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- `W(pub u32)`, whose `rustc` layout is 4 bytes with alignment `2^2` and its
only field at offset 0. -/
def wTy : MirTy := .struct_ ⟨974879746, 4, 2, [0]⟩ [.int .i32 false]

/-- The hand-written `<W as Clone>::clone(&self)` (`W(self.0)`) never faults
and returns a `W` holding the `u32` read from `self.0`, leaving caller memory
unchanged. -/
def wClonePost (p : Program) : Prop :=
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

/-- `dup(b: &Box<W>)` (`b.clone()`) reads the `Box<W>` behind `b`, whose
4-byte heap buffer holds the bytes `x0`, ..., `x3`, and returns a box whose
fresh 4-byte heap buffer, appended to the caller's memory, holds the same
bytes without provenance: `<Box<W> as Clone>::clone` calls the hand-written
`<W as Clone>::clone`, which copies the `u32` by value. -/
def dupPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr b] =>
        ∃ (src : PtrVal) (srcId bId : AllocId) (srcAlloc : Allocation)
          (x0 x1 x2 x3 : UInt8) (p0 p1 p2 p3 : Option AllocId),
          readBoxFromRef (entryMemoryWithCaller q.callerMem) false wTy b =
            .ok ⟨wTy, src, none⟩ ∧
          src.allocId = some srcId ∧
          findAllocation srcId q.callerMem.allocations = some srcAlloc ∧
          srcAlloc.bytes =
            [.init x0 p0, .init x1 p1, .init x2 p2, .init x3 p3] ∧
          (∀ a : Allocation, a ∈ q.callerMem.allocations → a.allocId < bId) ∧
          BehaviorV2 (entryProgForBody p 1) q
            (TerminalOut.returned
              ⟨.boxPtr ⟨some bId, 0, .isize⟩ none,
                ⟨q.callerMem.allocations ++
                  [ ⟨bId, 2, .mut,
                      [ .init x0 none, .init x1 none, .init x2 none
                      , .init x3 none ], true⟩ ]⟩⟩)
      | _ => False

/-- Bodies, in capture order: `<W as Clone>::clone` and `dup`. -/
def property (p : Program) : Prop := wClonePost p ∧ dupPost p

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
