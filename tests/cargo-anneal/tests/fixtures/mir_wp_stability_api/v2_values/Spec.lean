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

def optionBonus (v : Val) : Nat :=
  match v with
  | .optionVal (some (.scalar sv)) => sv.bits.toNat
  | _ => 0

def tagBonus (v : Val) : Nat :=
  match v with
  | .adtVal 1 (.tuple [.scalar sv]) => sv.bits.toNat
  | _ => 0

/-- `eval_packet` sums either `*r` (when `flag` is `true`) or `n` with the
decoded payloads of `opt` and `tag`, wrapping at `u32`. -/
def evalPacketSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.scalar sn, .bool flag, .ptr pr, optV, tagV] =>
        ∃ (aid : AllocId) (sr : ScalarVal),
          pr.allocId = some aid ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.int .i32 false)
            ⟨aid, pr.offsetBytes.toNat⟩ = .ok (some (.scalar sr)) ∧
          let base := if flag then sr.bits.toNat else sn.bits.toNat
          let total := Nat.mod (base + optionBonus optV + tagBonus tagV)
            (Nat.pow 2 32)
          BehaviorV2 (entryProgForBody p 0) q
            (TerminalOut.returned
              ⟨.scalar ⟨.i32, false, BitVec.ofNat 128 total⟩, q.callerMem⟩)
      | _ => False

/-- `pass_vec_and_box(v, b)` returns `(v, b)` without mutating caller memory.
-/
def passVecAndBoxSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 1 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [v, b] =>
        BehaviorV2 (entryProgForBody p 1) q
          (TerminalOut.returned ⟨.tuple [v, b], q.callerMem⟩)
      | _ => False

/-- `new_empty_vec()` returns an empty aligned `Vec<u8>` with unchanged caller
memory. -/
def newEmptyVecSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 2 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      BehaviorV2 (entryProgForBody p 2) q
        (TerminalOut.returned
          ⟨.vec (danglingAligned 0) (UInt64.ofNat 0) (UInt64.ofNat 0),
            q.callerMem⟩)

/-- `slice_len(s)` returns `s.len()` with unchanged caller memory. -/
def sliceLenSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 3 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.slicePtr _ len] =>
        BehaviorV2 (entryProgForBody p 3) q
          (TerminalOut.returned
            ⟨.scalar ⟨.isize, false,
              truncateBits .isize (BitVec.ofNat 128 len.toNat)⟩,
              q.callerMem⟩)
      | _ => False

/-- `pass_raw_ptr(p)` returns `p` unchanged with unchanged caller memory. -/
def passRawPtrSpec (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 4 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr pv] =>
        BehaviorV2 (entryProgForBody p 4) q
          (TerminalOut.returned ⟨.ptr pv, q.callerMem⟩)
      | _ => False

def property (p : Program) : Prop :=
  evalPacketSpec p ∧ passVecAndBoxSpec p ∧ newEmptyVecSpec p ∧
  sliceLenSpec p ∧ passRawPtrSpec p

def specs : SpecsV2 := ⟨fun _ _ => True, property⟩

end Spec

end
