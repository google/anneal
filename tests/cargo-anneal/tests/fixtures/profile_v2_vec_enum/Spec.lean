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

/-- `enum E { A(u32), B(u16) }`, whose `rustc` layout is 8 bytes with
alignment 4 and a direct 2-byte tag at offset 0. `A`'s `u32` sits at offset 4,
leaving bytes 2..4 as padding, and `B`'s `u16` at offset 2, leaving bytes 4..8
as padding. -/
def eTy : MirTy :=
  .adtEnum
    { id := 1008302603, size := 8, alignLog2 := 2, discrWidth := .isize,
      discrSigned := true, discriminants := [0, 1], tagOffset := 0,
      tagWidth := .i16, tagSigned := false, tagValidStart := 0,
      tagValidEnd := 1, encoding := .direct }
    [ .struct_ ⟨378963642, 8, 2, [4]⟩ [.int .i32 false],
      .struct_ ⟨3368532347, 8, 2, [2]⟩ [.int .i16 false] ]

/-- The `usize` value `n`. -/
noncomputable def usizeVal (n : Nat) : Val :=
  .scalar ⟨.isize, false, truncateBits .isize (BitVec.ofNat 128 n)⟩

/-- `count(v)` (`let s: &[E] = v; s.len()`) never faults and returns the
length of the `Vec<E>` behind `v`, leaving caller memory unchanged. Its
`Vec::deref` checks that the buffer's `len` elements are valid `E`s, which
holds even when their padding bytes are uninitialized. -/
def countPost (p : Program) : Prop :=
  match Trusted.MirSemantics.getElem? p.bodies 0 with
  | none => False
  | some body =>
    ∀ (q : Query),
      ValidEntryArgsV2 body q →
      match q.args with
      | [.ptr v] =>
        ∃ (aid : AllocId) (data : PtrVal) (cap len : UInt64),
          v.allocId = some aid ∧
          loadIndirectV2 (entryMemoryWithCaller q.callerMem) (.vec eTy)
            ⟨aid, v.offsetBytes.toNat⟩ = .ok (some (.vec data cap len)) ∧
          WellFormedV2 (entryProgForBody p 0) q ∧
          BehaviorV2 (entryProgForBody p 0) q
            (TerminalOut.returned ⟨usizeVal len.toNat, q.callerMem⟩)
      | _ => False

def specs : SpecsV2 := ⟨fun _ _ => True, countPost⟩

end Spec
