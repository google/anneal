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

/-- `struct Insn { code: u8, regs: u8, off: i16, imm: i32 }`, 8 bytes with
alignment 4 (`isMemoryCopyReprTyV2 = true`). -/
def insnTy : MirTy :=
  .struct_ ⟨733050928, 8, 2, [6, 7, 4, 0]⟩
    [ .int .i8 false,
      .int .i8 false,
      .int .i16 true,
      .int .i32 true ]

/-- `load_imm(code, idx)` copies `code[idx]` (a `BackendRepr::Memory` struct
behind a slice reference at a runtime index) and returns its `imm` field when
`idx < code.len()`, or `0` otherwise, leaving caller memory unchanged. -/
def loadImmPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.slicePtr ptr len, .scalar idx] =>
        if idx.bits.toNat < len.toNat then
          ∃ (aid : AllocId) (c r o imm : Val),
            ptr.allocId = some aid ∧
            loadIndirectV2 (entryMemoryWithCaller q.callerMem) insnTy
              ⟨aid, ptr.offsetBytes.toNat + idx.bits.toNat * 8⟩ =
              .ok (some (.tuple [c, r, o, imm])) ∧
            WellFormedV2 (entryProgForBody p 0) q ∧
            BehaviorV2 (entryProgForBody p 0) q
              (TerminalOut.returned ⟨imm, q.callerMem⟩)
        else
          WellFormedV2 (entryProgForBody p 0) q ∧
          BehaviorV2 (entryProgForBody p 0) q
            (TerminalOut.returned
              ⟨.scalar ⟨.i32, true, BitVec.ofNat 128 0⟩, q.callerMem⟩)
      | _ => False

/-- `<Insn as Clone>::clone(&self)` copies `*self` and returns it with caller
memory unchanged. -/
def clonePost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr pv] =>
        ∃ (aid : AllocId) (v : Val),
          pv.allocId = some aid ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) insnTy
            ⟨aid, pv.offsetBytes.toNat⟩ = .ok (some v) ∧
          WellFormedV2 (entryProgForBody p 1) q ∧
          BehaviorV2 (entryProgForBody p 1) q
            (TerminalOut.returned ⟨v, q.callerMem⟩)
      | _ => False

def property (p : Program) : Prop :=
  loadImmPost p ∧ clonePost p

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec
